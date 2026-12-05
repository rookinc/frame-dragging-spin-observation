import json,sys,subprocess,hashlib
from fractions import Fraction
import numpy as np
if not __debug__: raise RuntimeError('Assertions required')
subprocess.run([sys.executable,'verify_orbit19_certificate.py'],check=True,stdout=subprocess.DEVNULL)
raw=open('orbit19_exact_certificate.json','rb').read()
d=json.loads(raw)
h=np.array(d['B1'],dtype=np.int64)
p=d['projectors']['PCedge']
N=np.array(p['numerator'],dtype=np.int64); den=p['denominator']
assert abs(N).max()<100
eq=np.array_equal
lookup={tuple(row):i for i,row in enumerate(h)}
def action(g):
 t=d['actions']['edge_target'][g];s=np.array(d['actions']['edge_sign'][g])
 moved=np.empty_like(h);moved[:,t]=h*s
 return np.array([lookup[tuple(row)] for row in moved])
a,c=action(326),action(65)
def canon(x,y):return min((x,y),(int(a[x]),int(a[y])))
pairs=sorted({canon(x,y) for x,y in np.ndindex(60,60)})
ix={v:i for i,v in enumerate(pairs)}
assert len(ix)==1800
K={}
T=np.array([ix[canon(c[y],x)] for x,y in pairs])
for g in range(480):
 m=action(g)
 if eq(m[c],c[m]):
  assert eq(m[a],a[m])
  K[g]=m
def R(g,N):
 out=np.empty_like(N)
 out[d['actions']['edge_target'][g]]=np.array(d['actions']['edge_sign'][g])[:,None]*N
 return out
assert len(K)==240
json.dump(dict(deck=dict(a=a.tolist(),ab=c.tolist())),open('native.json','w'))
json.dump(dict(measurements=dict(automorphism_rows=[dict(automorphism_index=g,permutation=m.tolist(),deck_action={'b':'b'}) for g,m in K.items()])),open('cache.json','w'))
import runpy
sys.argv=['nrr043_spatial_quarter_turn_intertwiner.py','--root','.','--native','native.json','--cache','cache.json']
r=runpy.run_path(sys.argv[0])
print(r['L'][16],r['L'][524])
npz=np.load('artifacts/npy/native_g60_four_flux_face_geometry_017.npz')
print([(k,npz[k].shape) for k in npz.files][:12])
assert r['choice']==(0,0)
F=r['F']
def step(s,n):
 for _ in range(n):s=int(F[s])
 return s
support={i for i,(x,y) in enumerate(pairs) if x==y or x==c[y]}
assert len(support)==60 and set(T[list(support)])==support
assert all(step(848,n)%1800 not in support for n in range(20))
assert [step(848,n) for n in (5,15)]==[16,524]
assert not np.any(r['L'][[i for i in range(9000) if i%1800 not in support]])
# exact rational replay at row zero: cosine terms j=0,10 in frame zero, opposite odd rows; sine terms have twisted diagonal support
Q=Fraction
def rat(arr):return np.vectorize(lambda v: Q(float(v)),otypes=[object])(arr)
rho=rat(npz['face_flux_representation'])
basis=rat(npz['face_flux_basis'])
B2=np.array(d['B2'],dtype=object)
row=np.zeros(4,dtype=object)
for g,m in K.items():
 z=ix[canon(m[0],m[0])]
 row=row+(int(z==0)-int(z==T[T[0]]))*rho[g,:,0]
row=row/2400
assert np.max(abs(np.array(row,float)-r['L'][0,:4]))<1e-15
U,V=[np.array(d['projectors'][k]['numerator'],dtype=object) for k in ('PA','PB')]
div=den*d['projectors']['PA']['denominator']*d['projectors']['PB']['denominator']
print('basis projector discrepancy',np.max(abs(np.array(B2.T@N@B2,float)/(10*den)-npz['face_flux_projector'])))
A=abs(h)@abs(h).T
def dist(root):
 v=np.full(60,100);v[root]=0
 for _ in range(60):v=np.minimum(v,np.min(np.where(A>0,v+1,100),axis=1))
 return v
tags=np.array(d['signed_orbit'])
face,e,l,m,t=tags.T
def prep(x,y,k=1,j=2):
 p=(dist(x)==k).astype(int)@abs(h);q=(dist(y)==j).astype(int)@abs(h)
 w=B2[l,face]*B2[m,face]*p[l]*q[m]
 z=np.zeros((120,120),dtype=object)
 np.add.at(z,(l,m),w)
 return U@z@V
def response(X):
 z=np.zeros(120,dtype=object)
 np.add.at(z,e,t*X[l,m])
 return N@z
x,y=pairs[8]
X=prep(x,y)
assert eq(X,prep(a[x],a[y]))
i,j=next((i,j) for i,j in np.ndindex(X.shape) if X[i,j])
assert eq(X*X[i,j],np.outer(X[:,j],X[i,:]))
G=[g for g,v in K.items() if canon(v[x],v[y])==(x,y)]
assert len(G)==8 and not np.any(sum(R(g,U) for g in G))
for g in G: assert eq(R(g,R(g,X).T).T,X)
f=response(X)
assert eq(response(prep(c[x],c[y])),-f)
val=(row@basis.T@B2.T@f)/div
assert val and step(8,5)==0 and step(8,15)==488 and eq(r['L'][488],-r['L'][0])
idx=next(i for i,v in enumerate(f) if v)
print('rank one, pivot',i,j,'flux coordinate',idx,Q(int(f[idx]),div),'squared norm',Q(int(f@f),div**2),'readout',val,float(val))
other=prep(x,y,2,1)
print('other equal or negative',eq(other,X),eq(other,-X))
assert Q(-123,10**6)<val<Q(-122,10**6)
for endpoint,sg in [(0,1),(488,-1)]:
 xx,yy=pairs[endpoint]
 assert eq(response(prep(yy,c[xx])),sg*f)
assert Q(int(f[6]),div)==Q(1,1920) and Q(int(f@f),div**2)==Q(1,15360)
print('PASS terminal inverse-exchange geometry, archived contraction, rank and stabilizer')
g2=response(other)
print('ratio',Q(int(g2[6]),int(f[6])))
H=sum(R(g,N) for g in G)
print(G,H.trace(),len(G)*den,eq(H@H,len(G)*den*H))
H=H.astype(object)
assert eq(H,H.T) and eq(H@H,480*H) and H.trace()==480 and len(G)*den==480
assert eq(H*(f@f),480*np.outer(f,f))
assert eq(other,prep(a[x],a[y],2,1))
for g in G: assert eq(R(g,R(g,other).T).T,other)
i,j=next((i,j) for i,j in np.ndindex(other.shape) if other[i,j])
assert eq(other*other[i,j],np.outer(other[:,j],other[i,:]))
assert eq(g2,-2*f)
assert (row@basis.T@B2.T@g2)/div==-2*val
for endpoint,sg in [(0,1),(488,-1)]:
 xx,yy=pairs[endpoint]
 assert eq(response(prep(yy,c[xx],2,1)),sg*g2)
print('tensor proportional?',eq(other,-2*X))
print('second edge6 and norm squared',Q(int(g2[6]),div),Q(int(g2@g2),div**2))
print('PASS fixed space projector equals normalized outer product, second flux equals minus twice first')
observed={}
calibrated={}
for b,(k,j) in enumerate(((1,2),(2,1))):
 for timebit,n in enumerate((5,15)):
  endpoint=step(8,n)
  xx,yy=pairs[endpoint]
  z=response(prep(yy,c[xx],k,j))
  # scale by 1 or 1/2, common denominator 2*div
  z=z*(2-b)
  assert eq(z,2*(-1)**(b+timebit)*f)
  assert Q(int(z@z),4*div**2)==Q(1,15360)
  bit=int(z[6]<0)
  assert bit^b==timebit
  key=tuple(z)
  observed.setdefault(key,set()).add(timebit)
  calibrated.setdefault((key,b),set()).add(timebit)
  print(b,n,endpoint,Q(int(z[6]),2*div),bit^b)
assert len(observed)==2 and all(s=={0,1} for s in observed.values())
assert len(calibrated)==4 and all(len(s)==1 for s in calibrated.values())
assert step(8,5)!=step(8,15)
print('PASS full-vector collisions and calibrated recovery')
def reference(x,y):
 # ordered roots from terminal pair via inverse exchange
 u,v=y,c[x]
 grad=(dist(u)==1).astype(int)@h
 weight=(dist(v)==3).astype(int)@abs(h)
 return N@(grad*weight)
for n in (5,15):
 x,y=pairs[step(8,n)]
 w=reference(x,y)
 print(n,Q(int(w[6]),den),Q(int(w@w),den**2),eq(w,reference(a[x],a[y])))
 assert eq(w,reference(a[x],a[y]))
 assert eq(w.astype(object)*div, (1 if n==5 else -1)*32*den*f)
 assert Q(int(w@w),den**2)==Q(1,15)
 for rule,(k,j) in enumerate(((1,2),(2,1))):
  z=response(prep(y,c[x],k,j))
  dot=Q(int(z@w),div*den*(1+rule))
  assert dot==(-1)**rule*Q(1,480)
  assert (int(dot<0)^int(z[6]<0))==int(n==15)
  print(n,rule,'calibration inner product',dot)
# global covariance follows from distance and incidence naturality and projector commutation.
assert canon(c[pairs[0][0]],c[pairs[0][1]])==pairs[488]
print('PASS native reference and simultaneous calibration')
