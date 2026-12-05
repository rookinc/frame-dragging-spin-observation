"""Exact integer verifier. Requires Python 3 and NumPy; no source NPZ needed.

All proof gates use integer arithmetic and Fractions. Floating source comparisons
are provenance metadata, not proof premises. The input certificate contains the
signed group action, incidence matrices, projector numerators, and signed orbit.
"""
from pathlib import Path
from fractions import Fraction
from collections import deque
import hashlib
import json
import sys
import numpy as np

ROOT=Path(__file__).resolve().parent

def main():
    path=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'orbit19_exact_certificate.json'
    data=json.loads(path.read_text())
    checks={}
    def check(name,value):
        checks[name]=bool(value)
        if not checks[name]:
            raise AssertionError(name)
    def iarr(x):
        return np.asarray(x,dtype=np.int64)
    ps={k:(iarr(v['numerator']),int(v['denominator'])) for k,v in data['projectors'].items()}
    B1,B2=iarr(data['B1']),iarr(data['B2'])
    check('incidence_shapes',B1.shape==(60,120) and B2.shape==(120,20))
    check('chain_complex',np.all(B1@B2==0))
    for name,rank in [('PA',6),('PB',6),('PCedge',4)]:
        n,d=ps[name]
        no=n.astype(object)
        check(name+'_symmetric',np.array_equal(n,n.T))
        check(name+'_idempotent',np.array_equal(no@no,d*no))
        check(name+'_rank',int(np.trace(n))==rank*d)
    pa,da=ps['PA']; pb,db=ps['PB']; pc,dc=ps['PCedge']
    check('source_sectors_orthogonal',np.all(pa.astype(object)@pb.astype(object)==0))
    check('PA_harmonic',np.all(B1@pa==0) and np.all(B2.T@pa==0))
    check('PB_harmonic',np.all(B1@pb==0) and np.all(B2.T@pb==0))
    check('PCedge_coexact_lambda10',np.array_equal((B2@B2.T)@pc,10*pc))
    ac=data['actions']; et=iarr(ac['edge_target']); es=iarr(ac['edge_sign']); ft=iarr(ac['face_target']); fs=iarr(ac['face_sign'])
    check('action_shapes',et.shape==es.shape==(480,120) and ft.shape==fs.shape==(480,20))
    check('action_permutations',np.all(np.sort(et,axis=1)==np.arange(120)) and np.all(np.sort(ft,axis=1)==np.arange(20)))
    check('action_signs',np.all(es**2==1) and np.all(fs**2==1))
    def key(e,s,f,z):
        return (e.astype(np.int16).tobytes()+s.astype(np.int8).tobytes()+f.astype(np.int16).tobytes()+z.astype(np.int8).tobytes())
    lookup={key(et[i],es[i],ft[i],fs[i]):i for i in range(480)}
    check('480_distinct_actions',len(lookup)==480)
    identity=lookup.get(key(np.arange(120),np.ones(120),np.arange(20),np.ones(20)))
    check('identity_present',identity is not None)
    def compose(g,h):
        return lookup.get(key(et[g,et[h]],es[h]*es[g,et[h]],ft[g,ft[h]],fs[h]*fs[g,ft[h]]))
    generators=[]; reached={identity}
    while len(reached)<480:
        generators.append(min(set(range(480))-reached))
        reached={identity}; queue=deque([identity])
        while queue:
            h=queue.popleft()
            for g in generators:
                k=compose(g,h)
                check('generated_products_present',k is not None)
                if k not in reached:
                    reached.add(k); queue.append(k)
    check('finite_group_generated',len(reached)==480)
    chars={name:[] for name in ps}
    for g in range(480):
        for name,(p,d) in ps.items():
            check(name+'_invariant_all480',np.array_equal(p[np.ix_(et[g],et[g])],es[g,:,None]*es[g,None,:]*p))
            chars[name].append(Fraction(int(np.sum(p[np.arange(120),et[g]]*es[g])),d))
        moved=np.empty_like(B2); moved[et[g]]=es[g,:,None]*B2
        check('signed_B2_equivariance_all480',np.array_equal(moved,B2[:,ft[g]]*fs[g,None,:]))
    char_norms={name:sum(v*v for v in chi)/480 for name,chi in chars.items()}
    for name,value in char_norms.items():
        check(name+'_irreducible_character',value==1)
    hom=sum(a*b*c for a,b,c in zip(chars['PA'],chars['PB'],chars['PCedge']))/480
    check('cross_to_four_Hom_dimension_one',hom==1)
    seed=tuple(data['conventions']['orbit_seed'])
    f,e,p,q=seed
    orbit=sorted({(int(ft[g,f]),int(et[g,e]),int(et[g,p]),int(et[g,q]),int(es[g,e]*es[g,p]*es[g,q])) for g in range(480)})
    check('stored_orbit_matches_group_seed',orbit==[tuple(row) for row in data['signed_orbit']])
    signs={}
    for tag in orbit:
        signs.setdefault(tag[:4],set()).add(tag[4])
    check('no_opposite_sign_same_tag',all(len(s)==1 for s in signs.values()))
    orbitset=set(orbit)
    for g in range(480):
        moved={(int(ft[g,f]),int(et[g,e]),int(et[g,p]),int(et[g,q]),int(s*es[g,e]*es[g,p]*es[g,q])) for f,e,p,q,s in orbit}
        check('signed_orbit_equivariant_all480',moved==orbitset)
    tags=iarr(orbit); ee,pp,qq,ss=tags[:,1],tags[:,2],tags[:,3],tags[:,4]
    ff=tags[:,0]
    check('orbit_records_are_face_local_distinct_inputs',np.all(B2[ee,ff]!=0) and np.all(B2[pp,ff]!=0) and np.all(B2[qq,ff]!=0) and np.all(pp!=qq))
    weights=ss[:,None]*ss[None,:]*pa[np.ix_(pp,pp)]*pb[np.ix_(qq,qq)]
    bound=len(orbit)**2*int(np.max(np.abs(pa)))*int(np.max(np.abs(pb)))
    check('integer_accumulator_safe',bound<2**63)
    H=np.zeros((120,120),dtype=np.int64)
    np.add.at(H,(ee[:,None],ee[None,:]),weights)
    P=pc.astype(object); HH=H.astype(object)
    norm2=Fraction(int(np.trace(P@HH)),dc*da*db)
    check('projected_kernel_norm_squared_three_quarters',norm2==Fraction(3,4))
    check('DDstar_equals_three_sixteenths_PCedge',np.array_equal(16*(P@HH@P),3*dc*da*db*P))
    receipt={
        'certificate_id':data['certificate_id'],
        'certificate_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
        'audit_pass':all(checks.values()),'checks':checks,
        'source_repository':data['source_repository'],'source_commit':data['source_commit'],
        'source_files':data['source_files'],
        'group_order':480,'group_generator_indices':generators,
        'projector_denominators':{k:d for k,(n,d) in ps.items()},
        'projector_ranks':{'PA':6,'PB':6,'PCedge':4},
        'character_norms':{k:str(v) for k,v in char_norms.items()},
        'Hom_dimension':str(hom),'signed_orbit_size':len(orbit),
        'unsigned_tag_count':len(signs),'seed_stabilizer_size':480//len(orbit),
        'projected_kernel_frobenius_norm_squared':str(norm2),
        'norm_contraction_numerator':int(np.trace(P@HH)),
        'norm_contraction_denominator':dc*da*db,
        'DDstar_scalar_on_PCedge':'3/16',
        'nonzero_singular_values':'sqrt(3)/4, multiplicity 4',
        'minimum_norm_inverse_gain':'4/sqrt(3)',
        'coefficient_magnitude_relative_to_unit_Frobenius_intertwiner':'sqrt(3)/2',
        'exact_sign_claim':False,
        'numerical_crosscheck_only':data['numerical_crosscheck_only'],
        'boundary':'Exact certificate for the explicitly specified signed orbit and coexact edge sectors. No physical units, Lorentz identification, or preferred canonical intertwiner sign is derived.'
    }
    output=path.with_name('orbit19_exact_receipt.json')
    output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k not in ['source_files','checks','numerical_crosscheck_only']},indent=2))
    print('check_count:',len(checks))
    print(output)

if __name__=='__main__':
    main()
