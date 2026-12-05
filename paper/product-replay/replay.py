#!/usr/bin/env python3
"""Replay the A10 product-code contract with exact integer arithmetic and attested actors.
Usage: python3 replay.py [--check]    Requires Python 3.9+ and NumPy.
"""
import argparse, hashlib, json, math
from fractions import Fraction
from itertools import product
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parent
IN=ROOT/'inputs'
HASH={'cache.json':'9fb96894e7eee3c9184e44cf212d1d62a9870c74348eec41e3b20000d4a2ff37',
      'signed-actions.npz':'dc7eafc829d31d64182cca9c209e0929dbb20e8f65ee64d1595a237eaf3cd402',
      'orbit19.json':'f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92',
      'audit173.json':'75532593e3d8cf29cd464f88245c0df72298d2c5411b5f2cc199a0e946e63be0'}
def check(cond,msg):
    if not cond: raise ValueError(msg)
def read(s): return json.loads((IN/s).read_text())
def serial(v,d):
    g=math.gcd(d,*map(int,v))
    return dict(numerator=[int(x)//g for x in v],denominator=d//g)
def eq(x,y):return np.array_equal(x,y)
def digest_rows(cols):
    return [tuple(tuple(map(int,v)) for v in a) for a in zip(*cols)]

def audit():
    for name,sha in HASH.items(): check(hashlib.sha256((IN/name).read_bytes()).hexdigest()==sha,name)
    a=read('audit173.json')
    check(a['depends_on']['native_automorphism_cache']['sha256']==HASH['cache.json'],'cache provenance')
    mark=a['native_expansion']['stage_16']['generators']
    r,s=mark['r_index'],mark['s_index']
    h=a['H16_reconstruction']['r_squared_index']
    check((r,s,h)==(3,325,2),'history actors')
    mr=a['constructive_marked_isomorphisms']['rows'][0]
    check((mr['R'],mr['S'])==([2,0,3,1],[0,2,1,3]),'local marking')
    ref=read('cache.json')['measurements']['automorphism_rows']
    vh={w['automorphism_index']:tuple(w['permutation']) for w in ref}
    data=read('orbit19.json')
    with np.load(IN/'signed-actions.npz',allow_pickle=False) as b:
        cols=['edge_target','edge_sign','face_target','face_sign']
        vt=b['vertex_target']; signed=digest_rows([b[k] for k in cols])
    cert=digest_rows([data['actions'][k] for k in cols])
    check(len(set(vh.values()))==len(vh)==480 and set(vh)==set(range(480)),'complete cache')
    vi={tuple(w):i for i,w in enumerate(vt)}
    ci={w:i for i,w in enumerate(cert)}
    check(len(vi)==480 and set(vi)==set(vh.values()),'full vertex bijection')
    check(len(ci)==480 and set(signed)==set(cert),'full signed action bijection')
    ix={k:ci[signed[vi[v]]] for k,v in vh.items()}
    check(len(set(ix.values()))==480,'index alignment')
    # Check incidence against source vertices as well; B1 is vertex x edge.
    B=np.asarray(data['B1'],dtype=np.int64)
    et=np.asarray(data['actions']['edge_target'],dtype=np.int64)
    es=np.asarray(data['actions']['edge_sign'],dtype=np.int64)
    for k,v in vh.items():
        c=ix[k]
        check(eq(B[np.ix_(v,et[c])],B*es[c]),'vertex/edge incidence')
    def act(k,x):
        c=ix[k]; y=np.empty_like(x); y[et[c]]=es[c]*x; return y
    ident=tuple(range(60))
    check(vh[0]==ident,'index zero identity')
    def comp(a,b):return tuple(a[i] for i in b)
    check(comp(vh[r],vh[r])==vh[h] and comp(vh[h],vh[h])==ident and vh[h]!=ident,'history order')
    check(comp(vh[s],vh[s])==ident and comp(comp(comp(vh[s],vh[r]),vh[s]),vh[r])==ident,'reflection')
    ps={k:(np.array(v['numerator'],dtype=object),v['denominator']) for k,v in data['projectors'].items()}
    (pa,da),(pb,db),(pc,dc)=[ps[k] for k in ['PA','PB','PCedge']]
    check((da,db,dc)==(160,60,60),'base denominators')
    for m in (pa,pb,pc):
        check(all(eq(act(326,m[:,j]),m[:,j]) for j in range(120)),'literal deck fixes source and target sectors')
    seed=data['conventions']['orbit_seed'];check(seed==[0,0,8,10],'seed')
    face,out,p,q=seed
    orb=data['signed_orbit'];ft=data['actions']['face_target']
    regenerated=sorted(set((ft[g][face],int(et[g,out]),int(et[g,p]),int(et[g,q]),int(es[g,out]*es[g,p]*es[g,q])) for g in range(480)))
    check(regenerated==list(map(tuple,orb)) and len(orb)==480,'signed orbit from actual seed')
    ua=pa[:,p]; vb=pb[:,q]
    def flux(x,y):
        t=np.zeros(len(ua),dtype=object)
        for _,edge,m,n,sgn in orb: t[edge]+=sgn*x[m]*y[n]
        return pc@t
    f0=flux(ua,vb)
    check(f0[0]==900 and Fraction(int(f0[0]),da*db*dc)==Fraction(1,640),'seed scalar')
    def part(x,alpha,sigma): return x+alpha*act(h,x)+sigma*act(s,x)+alpha*sigma*act(h,act(s,x))
    records=[]
    for g,(alpha,sigma) in product(range(480),product((1,-1),repeat=2)):
        u=part(act(g,ua),alpha,sigma)
        v=part(act(g,vb),-alpha,sigma)
        f=flux(u,v)
        records.append(dict(g=g,alpha=alpha,sigma=sigma,nonzero=bool(any(f))))
        if any(f): break
    else: raise ValueError('no witness')
    check(eq(act(h,u),alpha*u) and eq(act(s,u),sigma*u) and eq(act(h,v),-alpha*v) and eq(act(s,v),sigma*v),'joint sectors')
    check(eq(pa@u,da*u) and eq(pb@v,db*v) and eq(pc@f,dc*f),'harmonic projector images')
    check(eq(act(h,f),-f) and eq(act(s,f),f),'target conditions')
    df=16*da*db*dc
    uf,vf,ff=[],[],[]
    for k in range(4):
        uf.append(u.copy());vf.append(v.copy());ff.append(f.copy())
        check(eq(flux(u,v),f),'rotation covariance on actual products')
        u,v,f=act(r,u),act(r,v),act(r,f)
    tensors=[np.outer(z,w) for z,w in zip(uf,vf)]
    check(len({tuple(t.flat) for t in tensors})==4,'four product words')
    check(len({tuple(f) for f in ff})==4,'four distinct responses')
    for k in range(4):
        # Reflection acts by k -> -k on the four words.
        check(eq(np.outer(act(s,uf[k]),act(s,vf[k])),tensors[-k%4]) and eq(act(s,ff[k]),ff[-k%4]),'reflection covariance')
        check(eq(np.outer(act(r,uf[k]),act(r,vf[k])),tensors[(k+1)%4]) and eq(act(r,ff[k]),ff[(k+1)%4]),'rotation covariance')
    n=int(ff[0]@ff[0]);check(ff[1]@ff[0]==0 and ff[1]@ff[1]==n and n!=0,'scaled orthonormal pair')
    dec=[]
    for k,f in enumerate(ff):
        z0,z1=Fraction(int(ff[0]@f),n),Fraction(int(ff[1]@f),n)
        x,t=z1*z1,(1-z0-z1)/2
        check((x,t)==(k%2,k//2),'decoded address')
        dec.append({'address':[int(x),int(t)],'reference_pair':[int(z0),int(z1)],'output':serial(f,df)})
    # Independent, pre-specified retrospective test of the stricter literal-factor contract:
    # inspect the other sectors at identity only, regardless of the tensor search outcome.
    # Record every sector so ordinal claims do not require guessing an unpublished iteration order.
    census=[]
    for a1,ss in product((1,-1),repeat=2):
        uu=part(ua,a1,ss);vv=part(vb,-a1,ss); yy=flux(uu,vv)
        fixed=eq(act(s,uu),uu) and eq(act(s,vv),vv)
        row=dict(alpha=a1,sigma=ss,flux_nonzero=bool(any(yy)),both_factors_fixed=bool(fixed),
                 squared_flux_norm=str(Fraction(int(yy@yy),df*df)))
        if any(yy) and fixed:
            row.update(u=serial(uu,4*da),v=serial(vv,4*db),f=serial(yy,df))
            yy0=yy.copy(); yy1=act(r,yy);den=int(yy@yy)
            check(eq(act(h,yy),-yy) and eq(act(s,yy),yy) and int(yy1@yy)==0 and int(yy1@yy1)==den,'literal plane')
            row['Rf']=serial(yy1,df); row['decoded']=[]; literal_code=[]
            for j in range(4):
                check(eq(flux(uu,vv),yy),'literal product covariance')
                l0,l1=Fraction(int(yy@yy0),den),Fraction(int(yy@yy1),den)
                xx,tt=l1*l1,(1-l0-l1)/2
                check((xx,tt)==(j%2,j//2),'literal code decoder')
                row['decoded'].append([int(xx),int(tt)])
                literal_code.append((uu.copy(),vv.copy(),yy.copy()))
                uu,vv,yy=act(r,uu),act(r,vv),act(r,yy)
            for j,(uj,vj,fj) in enumerate(literal_code):
                ur,vr,fr=literal_code[-j%4]
                check(eq(act(s,uj),ur) and eq(act(s,vj),vr) and eq(act(s,fj),fr),'literal factor reflection')
            nr=[[Fraction(int((w+y)@(w+y)),den) for _,_,y in literal_code] for w in (yy0,yy1)]
            check(nr==[[4,2,0,2],[2,4,2,0]],'literal code reference table')
            row['native_relative_intensities']=[[int(z) for z in a] for a in nr]
        census.append(row)
    literal=census[2]
    tensor=serial(ff[0],df)
    check(all(2*x*tensor['denominator']==3*y*literal['f']['denominator']
              for x,y in zip(literal['f']['numerator'],tensor['numerator'])),
          'common oriented output line across two successful preparations')
    # Real orthogonal plane identifies unit rays of the cyclic sector with four actual
    # vectors. The scalar phase used here is a coordinate on that plane.
    unit_ref=[[Fraction(int((v+u)@(v+u)),n) for u in ff] for v in ff[:2]]
    check(unit_ref==[[4,2,0,2],[2,4,2,0]],'native unit-reference identity')
    # The two extensions agree for any real scalar arms. With imposed complex
    # propagation multiplier i, the line gives e + R^2 e, while the
    # complexification has separate real e and imaginary R e components.
    qline=Fraction(int((ff[0]+ff[2])@(ff[0]+ff[2])),n)
    qplane=Fraction(int(ff[0]@ff[0] + ff[1]@ff[1]),n)
    check((qline,qplane)==(0,2),'two optical extensions')
    return dict(external_quadrature_intensity={'R_as_i':int(qline),'orthonormal_complexification':int(qplane)},input_sha256=HASH,integer_arithmetic='Python arbitrary-precision on all tensor/flux accumulators',
        audit173_status=a['status'],alignment={'cache_to_npz_vertices_and_full_signed_actions':480,
        'cache_to_npz_to_orbit19_selected':[[k,vi[vh[k]],ix[k]] for k in [0,r,s,h,326]]},
        literal_to_tensor_flux_ratio='3/2',literal_deck_326_identity_on_ABC=True,raw_seed_edge0_numerator=int(f0[0]),seed_edge0='1/640',order='cache g ascending; alpha=+1,-1; sigma=+1,-1 (inner loop)',
        identity_literal_contract=census,native_relative_intensities=[[int(z) for z in a] for a in unit_ref],candidates=records,selected=records[-1],u_star=serial(uf[0],4*da),v_star=serial(vf[0],4*db),
        squared_flux_norm=str(Fraction(n,df*df)),decoded=dec,exact_generator_address_checks=8,
        physical_scale=None,autonomous_preparation=None)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--check',action='store_true')
    args=p.parse_args();result=audit();raw=json.dumps(result,indent=2)+'\n';path=ROOT/'witness.json'
    if args.check: check(path.read_text()==raw,'stored witness mismatch')
    else:path.write_text(raw)
    print('PASS',result['selected'],result['squared_flux_norm'],result['alignment'])
