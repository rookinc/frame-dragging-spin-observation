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
E={}
for j,col in enumerate(h.T):
 x,=np.where(col==-1)[0];y,=np.where(col==1)[0]
 assert (x,y) not in E
 E[x,y]=N[:,j];E[y,x]=-N[:,j]
 if j==0: target=ix[canon(int(x),int(y))]
zero=np.zeros(120,dtype=np.int64)
def field(x,y):return E.get((x,y),zero)
for x,y in np.ndindex(60,60):
 assert eq(field(x,y),field(a[x],a[y]))
 assert eq(field(c[x],c[y]),-field(x,y))
 assert canon(c[y],x)==canon(c[a[y]],a[x])
T=np.array([ix[canon(c[y],x)] for x,y in pairs])
B=np.array([ix[canon(c[x],c[y])] for x,y in pairs])
assert eq(T[T],B)
W=np.array([field(*v) for v in pairs])
assert eq(W@N,den*W)
# check rank eight by modular elimination (upper bound from sector membership)
rows=np.concatenate((W,W[T]),axis=1)%101
rank=0
for j in range(rows.shape[1]):
 hits=np.flatnonzero(rows[rank:,j])
 if len(hits)==0:continue
 i=rank+hits[0];rows[[rank,i]]=rows[[i,rank]]
 pivot=rows[rank]*pow(int(rows[rank,j]),-1,101)%101
 rows[rank+1:]=(rows[rank+1:]-rows[rank+1:,j,None]*pivot)%101
 rank+=1
# full transport
I=np.arange(9000);F=((I//1800+1)%5)*1800+T[I%1800]
assert eq(np.sort(F),I)
powers=[I]
for j in range(20):powers.append(F[powers[-1]])
assert eq(powers[20],I) and all(np.all(v!=I) for v in powers[1:20])
assert eq(powers[10],I//1800*1800+B[I%1800])
for j in (2,10):assert eq(W[powers[j]%1800],-W[I%1800])
start=int(powers[15][target])
def report(n):
 id=int(powers[n][start]);z=W[id%1800]
 return dict(steps=n,id=id,frame=id//1800,pair=list(map(int,pairs[id%1800])),edge0=str(Fraction(int(z[0]),den)),norm_squared=str(Fraction(int(z@z),den**2)))
assert eq(W[target],N[:,0]) and N[0,0]>0
print(json.dumps(dict(sha256=hashlib.sha256(raw).hexdigest(),vertices=len(I),cycles=450,paired_rank_mod101=rank,nonzero_vertices=int(5*np.any(W,axis=1).sum()),runs=[report(n) for n in (0,5,15)]),indent=2))
