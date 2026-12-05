"""Independent rational check on the stronger, individually reflection-fixed witness.

No NumPy or production-verifier imports. Move basis impulses before projection,
then reconstruct the orbit operator directly by a sum over its 480 group rows.
The separate main replay authenticates the exported row numbers by full-array comparison.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib, json
p=Path(__file__).resolve().parent
raw=(p/'inputs/orbit19.json').read_bytes()
if hashlib.sha256(raw).hexdigest()!='f95e81ebfe404b30bcba3c5be7b47d058795577d9dbdc1f035c582cae8ca8b92':
    raise ValueError('orbit19 digest')
c=json.loads(raw);w=json.loads((p/'witness.json').read_text()); act=c['actions']
to,sg=act['edge_target'],act['edge_sign']
target=w['identity_literal_contract'][2]
def impulse(g,j,z):return to[g][j],sg[g][j]*z
def proj(name,terms):
    a=c['projectors'][name]
    return [sum(F(z*row[j],a['denominator']) for j,z in terms) for row in a['numerator']]
def col(name,edge,sign_h):
    # Decompose 1/4(I + sign_h H)(I+S) at the basis impulse first.
    # This commutation is checked separately by the orbit-19 producer.
    u=(edge,F(1,4));v=impulse(325,*u)
    hu=impulse(2,*u);hv=impulse(2,*v)
    return proj(name,[u,v,(hu[0],sign_h*hu[1]),(hv[0],sign_h*hv[1])])
u=col('PA',8,-1); v=col('PB',10,1)
terms=[]
for g in range(480):
    i,a=impulse(g,0,1);j,b=impulse(g,8,1);k,d=impulse(g,10,1)
    terms.append((i,a*b*d*u[j]*v[k]))
f=proj('PCedge',terms)
def decoded(data):return [F(x,data['denominator']) for x in data['numerator']]
checks=(u==decoded(target['u']),v==decoded(target['v']),f==decoded(target['f']),
        sum(x*x for x in f)==F(3,81920))
if not all(checks):raise ValueError(('rational crosscheck',checks))
print('PASS independent rational column-projection and 480-row signed orbit sum; all 360 factor and response coordinates agree; norm squared = 3/81920')
