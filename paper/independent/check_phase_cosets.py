from pathlib import Path
import hashlib,json
from collections import Counter
import argparse
parser=argparse.ArgumentParser(description='Independent native phase check by regular kernel and cosets')
parser.add_argument('input',type=Path)
a=parser.parse_args().input
assert hashlib.sha256(a.read_bytes()).hexdigest()=='b37313b135495752b11e525bb61979163fdf54aec4be4f5d027dcee64c9efc21'
allrows=json.loads(a.read_bytes())['mapping_rows']
p={row['actual_index']:tuple(row['actual_permutation']) for row in allrows if row['reference_element']['d8_flip']==0}
r={row['actual_index']:row['reference_element']['d8_rotation'] for row in allrows if row['actual_index'] in p}
u={v:k for k,v in p.items()};assert len(u)==240
def prod(i,j):return u[tuple(p[i][a] for a in p[j])]
H=[a for a in p if r[a]==0];assert len(H)==60
e=next(a for a in H if all(h==k for h,k in enumerate(p[a])))
assert all(all(h!=k for h,k in enumerate(p[a])) for a in H if a!=e)
assert all(prod(a,b) in H for a in H for b in H)
fix={r[a]:a for a in p if p[a][0]==0}
assert set(fix)==set(range(4)) and [fix[k] for k in range(4)]==[0,3,2,5]
# Every coset acts regularly: all 60 destinations from every x under H.
assert all(len(set(p[a][x] for a in H))==60 for x in range(60))
for phase,i in fix.items():
 coset={prod(i,h) for h in H}
 assert coset=={a for a in p if r[a]==phase}
 assert all(len({p[a][x] for a in coset})==60 for x in range(60))
# Check additive r via coset reps and kernel normality. Composition is ordinary function composition.
for i in fix.values():
 assert {prod(i,h) for h in H}=={prod(h,i) for h in H}
for k,i in fix.items():
 for l,j in fix.items():
  assert prod(i,j)==fix[(k+l)%4]
print('input',hashlib.sha256(a.read_bytes()).hexdigest())
print('PASS: regular degree-60 kernel order 60; four normal-kernel cosets exhaust 240 actors. Each coset sends each start bijectively onto vertices; stabilizer in rotation-index coordinates',fix)
print('For actual index, (start,end,residue) gives unique actor, single start/end omits two bits under all H240. Input rows are graph automorphisms, no edge walk or physical implementation follows.')
