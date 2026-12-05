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
orbits=[]
label=np.full(1800,-1)
for z,(x,y) in enumerate(pairs):
 if label[z]>=0:continue
 o=sorted({ix[canon(m[x],m[y])] for m in K.values()})
 label[o]=len(orbits);orbits.append(o)
print(len(orbits),sum(label==label[T]))
assert len(K)==240 and len(orbits)==18
partner=np.array([label[T[o[0]]] for o in orbits])
assert eq(partner[label],label[T]) and eq(partner[partner],np.arange(18)) and np.all(partner!=np.arange(18))
color=(label>partner[label]).astype(int)
assert eq(color[T],1-color)
for perm in K.values():
 for z,(x,y) in enumerate(pairs):
  assert color[ix[canon(perm[x],perm[y])]]==color[z]
I=np.arange(9000)
F=(I//1800+1)%5*1800+T[I%1800]
B=I//1800*1800+T[T[I%1800]]
assert eq(np.sort(F),I)
C=np.tile(color,5)
assert eq(C[B],C)
states=I.copy();bit=np.zeros(9000,dtype=int)
for n in range(1,21):
 bit^=C[states];states=F[states]
 if n<20:assert np.all(states!=I)
 if n==10:assert eq(states,B) and np.all(bit==1)
 if n in (5,15):
  decoded=bit^C[states]^1
  assert np.all(decoded==int(n==15))
  print(n,'correct',len(decoded))
assert eq(states,I) and not np.any(bit)
print('orbit partners',partner.tolist())
print('PASS 450 cycles, all starts, invariant update and read')
