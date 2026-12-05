#!/usr/bin/env python3
"""NRR-043: K-equivariant spatial four-flux lift at G9000 quarter-turn frequency.
Constructs L: R^8 -> H_- with P_F L = L Q, Q=[[0,I],[-I,0]].
This closes representation-level encounter, not bilinear input naturality.
"""
import argparse,json,math
from pathlib import Path
import numpy as np
ap=argparse.ArgumentParser()
ap.add_argument("--root",required=True)
ap.add_argument("--native",required=True)
ap.add_argument("--cache",required=True)
ap.add_argument("--tol",type=float,default=1e-8)
args=ap.parse_args()
native=json.loads(Path(args.native).read_text())
rows=json.loads(Path(args.cache).read_text())["measurements"]["automorphism_rows"]
a=np.asarray(native["deck"]["a"],dtype=int)
ab=np.asarray(native["deck"]["ab"],dtype=int)
def canon(x,y):return min((x,y),(int(a[x]),int(a[y])))
pairs=sorted({canon(x,y) for x in range(60) for y in range(60)})
assert len(pairs)==1800
ix={xy:i for i,xy in enumerate(pairs)}
T=np.array([ix[canon(int(ab[y]),x)] for x,y in pairs],dtype=int)
B=np.array([ix[canon(int(ab[x]),int(ab[y]))] for x,y in pairs],dtype=int)
assert np.array_equal(T[T],B)
K=[row for row in rows if row["deck_action"]["b"]=="b"]
assert len(K)==240
rho=np.load(Path(args.root)/"artifacts/npy/native_g60_four_flux_face_geometry_017.npz")["face_flux_representation"]
assert rho.shape==(480,4,4)
perms=[];reps=[]
for row in K:
    g=row["permutation"]
    perm=np.array([ix[canon(g[x],g[y])] for x,y in pairs],dtype=int)
    assert np.array_equal(perm[T],T[perm])
    perms.append(perm)
    reps.append(rho[row["automorphism_index"]])
perms=np.array(perms);reps=np.array(reps)
def average(seed,axis):
    v=np.eye(4)[axis]
    out=np.zeros((1800,4))
    for perm,rep in zip(perms,reps):
        out[perm[seed]]+=v@rep.T
    out/=len(K)
    return (out-out[B])/2
F=np.array([((k+1)%5)*1800+int(T[z]) for k in range(5) for z in range(1800)],dtype=int)
inv=np.empty(9000,dtype=int);inv[F]=np.arange(9000)
fullB=np.concatenate([B+1800*k for k in range(5)])
def project(seed):
    W=np.zeros((9000,4))
    W[:1800]=seed
    A=np.zeros_like(W);S=np.zeros_like(W)
    cur=W.copy()
    for j in range(20):
        # exact integer quarter-turn weights
        phase=j%4
        if phase==0:A+=cur
        elif phase==1:S+=cur
        elif phase==2:A-=cur
        else:S-=cur
        cur=cur[inv]
    assert np.array_equal(cur,W)
    return np.concatenate([A,-S],axis=1)/10
choice=None;L=None
# Start with NRR-041 seed. If its quarter-turn component vanishes,
# scan a bounded, deterministic list of independent spatial seeds.
for seed in range(1800):
    for axis in range(4):
        candidate=project(average(seed,axis))
        if np.linalg.matrix_rank(candidate,tol=args.tol)==8:
            L=candidate;choice=(seed,axis);break
    if L is not None:break
if L is None:
    print(json.dumps({"audit":"NRR-043","status":"no_rank_eight_seed_found"}))
    raise SystemExit(2)
I=np.eye(4)
Q=np.block([[np.zeros((4,4)),I],[-I,np.zeros((4,4))]])
transport=float(np.max(np.abs(L[inv]-L@Q)))
odd=float(np.max(np.abs(L[fullB]+L)))
max_cov=0.
for perm,rep in zip(perms,reps):
    gfull=np.concatenate([perm+1800*k for k in range(5)])
    D=np.block([[rep,np.zeros((4,4))],[np.zeros((4,4)),rep]])
    max_cov=max(max_cov,float(np.max(np.abs(L[gfull]-L@D.T))))
gram=L.T@L
result={"audit":"NRR-043","status":"spatial_quarter_turn_intertwiner",
 "seed":choice,"K_order":len(K),"lift_rank":int(np.linalg.matrix_rank(L,tol=args.tol)),
 "lift_norm":float(np.linalg.norm(L)),
 "lift_smallest_singular_value":float(np.linalg.svd(L,compute_uv=False)[-1]),
 "F_intertwining_max_abs":transport,"K_covariance_max_abs":max_cov,
 "odd_history_max_abs":odd,
 "Q2_plus_identity_max_abs":float(np.max(np.abs(Q@Q+np.eye(8)))),
 "Q10_plus_identity_max_abs":float(np.max(np.abs(np.linalg.matrix_power(Q,10)+np.eye(8)))),
 "Q20_minus_identity_max_abs":float(np.max(np.abs(np.linalg.matrix_power(Q,20)-np.eye(8)))),
 "constitutive_bilinear_input_lift_tested":False,
 "canonical_seed_tested":False,"tolerance":args.tol}
print(json.dumps(result,indent=2))
