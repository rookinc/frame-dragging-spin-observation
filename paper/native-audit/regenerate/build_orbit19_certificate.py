"""Extract candidate exact data; the separate verifier supplies the proof checks."""
from pathlib import Path
import hashlib
import json
import numpy as np

ROOT = Path(__file__).resolve().parent
SOURCES = {
    'native_g60_harmonic_1_form_basis_004.npz': ('artifacts/npy/native_g60_harmonic_1_form_basis_004.npz','c3346c0b7506934672f0df2bc77dfcd937c67e39'),
    'native_g60_six_flux_channel_resolution_014.npz': ('artifacts/npy/native_g60_six_flux_channel_resolution_014.npz','c80e767bf5be2954f80d800eb7f25c2870dc75e7'),
    'native_g60_signed_cochain_actions_005.npz': ('artifacts/npy/native_g60_signed_cochain_actions_005.npz','ca29c34aaa6001c72f53d75c782698575591a7c0'),
    'native_g60_unique_four_flux_response_016.npz': ('artifacts/npy/native_g60_unique_four_flux_response_016.npz','ed99aceac669f5107f3fb60ab9a67d227a40b8fb'),
    'native_g60_B1_vertex_edge_004.csv': ('data/imported/project45/native_g60_B1_vertex_edge_004.csv','8cd6b7417977c9130e7ccfb43c35a0ee2536a377'),
    'native_g60_B2_edge_face_004.csv': ('data/imported/project45/native_g60_B2_edge_face_004.csv','09b57a72ca992c50aea52dc0033f45dc2fa01b0a'),
}

def csv_matrix(name):
    return np.loadtxt(ROOT/name, delimiter=',', skiprows=1, usecols=range(1,121 if 'B1_' in name else 21), dtype=np.int64)

def main():
    source_records = []
    for local,(remote,expected) in SOURCES.items():
        b=(ROOT/local).read_bytes()
        actual=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        if actual != expected:
            raise RuntimeError('Git blob mismatch: '+local)
        source_records.append(dict(path=remote, size_bytes=len(b), git_blob_sha1=actual, sha256=hashlib.sha256(b).hexdigest()))
    r=np.load(ROOT/'native_g60_six_flux_channel_resolution_014.npz')
    h=np.load(ROOT/'native_g60_harmonic_1_form_basis_004.npz')['H']
    acts=np.load(ROOT/'native_g60_signed_cochain_actions_005.npz')
    a=h@r['six_a_basis_harmonic_coordinates']
    b=h@r['six_b_basis_harmonic_coordinates']
    c=r['coexact_basis_edges']@r['target_sector_0_basis']
    projectors={}
    residuals={}
    for name,basis,den in [('PA',a,160),('PB',b,60),('PCedge',c,60)]:
        floating=basis@basis.T
        numerator=np.rint(den*floating).astype(np.int64)
        residuals[name]=float(np.max(np.abs(numerator/den-floating)))
        projectors[name]=dict(denominator=den,numerator=numerator.tolist())
    et,es,ft=acts['edge_target'],acts['edge_sign'],acts['face_target']
    orbit=sorted({(int(ft[g,0]),int(et[g,0]),int(et[g,8]),int(et[g,10]),int(es[g,0]*es[g,8]*es[g,10])) for g in range(480)})
    tags=np.array(orbit,dtype=np.int64)
    D=np.einsum('ri,rj,rk,r->ijk',c[tags[:,1]],a[tags[:,2]],b[tags[:,3]],tags[:,4]).reshape(4,36)
    t16=np.load(ROOT/'native_g60_unique_four_flux_response_016.npz')
    t=r['target_sector_0_basis'].T@t16['unique_four_channel']
    coefficient=float(np.vdot(t,D).real)
    certificate={
        'certificate_id':'native_orbit19_four_flux_scaling_001',
        'source_repository':'rookinc/native-g60-hodge-mechanics',
        'source_commit':'36d83d8a3a6a74a46a9f9a4bbd5c17d204d1e0c1',
        'source_parent_commit':'4769486d7785c21530716d89e253f966f1dc5ab9',
        'source_files':source_records,
        'conventions':{
            'coordinates':'native oriented-edge coordinates, Euclidean metric; the target is the coexact EDGE four-sector, not the face response',
            'signed_edge_action':'R_g e_j = edge_sign[g,j] e_edge_target[g,j]',
            'tag_order':['face_tag','output_edge','first_input_edge','second_input_edge','sign'],
            'orbit_seed':[0,0,8,10],
            'orbit_sign':'s_e s_p s_q; the face is an unsigned tag, not a face cochain output',
            'multiplicity':'sum each unique signed tagged tuple once; retain multiplicity when different face tags collapse to the same edge triple',
            'kernel':'K[e,p,q] is the signed sum after forgetting the face tag',
            'projected_map':'D = PCedge K (PA tensor PB)',
            'norm':'ambient Euclidean Hilbert-Schmidt norm, equivalently orthonormal coordinates on the 6 x 6 source and 4 target',
        },
        'rational_reconstruction':{
            'status':'candidate extraction from archived floating projectors; exact identities are independently checked by verify_orbit19_certificate.py',
            'max_absolute_disagreements':residuals,
        },
        'projectors':projectors,
        'B1':csv_matrix('native_g60_B1_vertex_edge_004.csv').tolist(),
        'B2':csv_matrix('native_g60_B2_edge_face_004.csv').tolist(),
        'actions':{k:acts[k].astype(np.int64).tolist() for k in ['edge_target','edge_sign','face_target','face_sign']},
        'signed_orbit':orbit,
        'numerical_crosscheck_only':{
            'archive_unit_channel_frobenius_norm':float(np.linalg.norm(t)),
            'projected_orbit_norm_squared':float(np.vdot(D,D).real),
            'coefficient_against_archived_unit_channel':coefficient,
            'maximum_proportionality_residual':float(np.max(np.abs(D-coefficient*t))),
            'sign_status':'negative in the archived positive-largest-entry convention; the exact magnitude proof does not certify a canonical sign',
        },
    }
    out=ROOT/'orbit19_exact_certificate.json'
    out.write_text(json.dumps(certificate,separators=(',',':'))+'\n')
    print(out)

if __name__=='__main__':
    main()
