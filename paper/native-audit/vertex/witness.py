"""Run in extracted directory with python witness.py (NumPy required)."""
import json, subprocess, sys, hashlib
from fractions import Fraction as F
import numpy as np
if not __debug__: raise RuntimeError("Assertions required")
subprocess.run([sys.executable,'verify_orbit19_certificate.py'],check=True,stdout=subprocess.DEVNULL)
raw=open('orbit19_exact_certificate.json','rb').read()
d=json.loads(raw)
P=d['projectors']
names=('PA','PB','PCedge')
U,V,C=[np.array(P[k]['numerator'],dtype=object) for k in names]
den=1
for k in names: den*=P[k]['denominator']
def R(g,x):
 y=np.empty_like(x)
 s=np.array(d['actions']['edge_sign'][g],dtype=object)
 y[d['actions']['edge_target'][g]]=s.reshape((120,)+(1,)*(x.ndim-1))*x
 return y
eq=np.array_equal
a,b,c=326,124,65
I=np.eye(120,dtype=int).astype(object)
signs={a:[1,1,1],b:[1,-1,-1],c:[1,-1,-1]}
for g,ss in signs.items():
 assert eq(R(g,R(g,I)),I)
 for p,s in zip((U,V,C),ss): assert eq(R(g,p),s*p)
assert eq(R(a,R(b,I)),R(c,I)) and eq(R(b,R(a,I)),R(c,I))
def flux(u,v):
 z=np.zeros(120,dtype=object)
 for _,e,p,q,s in d['signed_orbit']: z[e]+=s*u[p]*v[q]
 return C@z
def swap(t): return t[::-1]
def twist(t): return (R(c,t[0]),t[1])
def deck(g,t): return tuple(R(g,x) for x in t)
for i,j in np.ndindex(120,120):
 u,v=U[:,i],V[:,j]
 f=flux(u,v)
 if any(f): break
else: raise AssertionError()
x=(u,v)
assert eq(flux(*deck(a,x)),f) and eq(flux(*deck(b,x)),-f)
for g,h in [(a,b),(b,a)]: assert eq(flux(*deck(g,deck(h,x))),-f)
y=(v,u)
plus=flux(*twist(swap(y)))
minus=flux(*swap(twist(y)))
assert eq(plus,f) and eq(minus,-f)
k=next(k for k,t in enumerate(f) if t)
# Verify factors on actual quotient via vertex actions induced by incidence
H=np.array(d['B1'],dtype=object).T
lookup={tuple(col):t for t,col in enumerate(H.T)}
def perm(g): return [lookup[tuple(col)] for col in R(g,H).T]
A,W=perm(a),perm(c)
def rep(t):
 l,r=t
 return min(t,(A[l],A[r]))
def S(t): return t[::-1]
def M(t): return W[t[0]],t[1]
states=set()
for t in np.ndindex(60,60):
 states.add(rep(t))
 for op in (S,M):
  assert rep(op(rep(t)))==rep(op(t)) and op(op(t))==t
 assert rep(M(S(t)))!=rep(S(M(t)))
 assert rep(M(S(t)))==rep((W[t[1]],t[0]))
assert len(states)==1800
print(json.dumps(dict(certificate_sha256=hashlib.sha256(raw).hexdigest(),sector_signs_U_V_C=signs,quotient_classes=len(states),indices_U_V=[i,j],edge=k,swap_then_twist=str(F(plus[k],den)),twist_then_swap=str(F(minus[k],den)),norm_squared=str(F(f@f,den**2)),swap_then_twist_vector=[str(F(t,den)) for t in plus]),indent=2))
