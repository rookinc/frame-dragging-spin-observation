import runpy, subprocess, itertools as I, hashlib
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import argparse
parser=argparse.ArgumentParser(description='Independent small-domain check of paper observation replay')
parser.add_argument('paper_root',type=Path)
p=parser.parse_args().paper_root
func=runpy.run_path(p/'replay/observation.py')
pairs=tuple(I.product((0,1),(0,1),(0,1)))
graphs=0
for mask in range(1,256):
 rows=[r for i,r in enumerate(pairs) if mask>>i&1]
 views={a for _,a,_ in rows}
 truth=None
 for k in (1,2):
  for coloring in I.product(range(k),repeat=2):
   forced=defaultdict(set)
   for o,a,m in rows: forced[(o,coloring[a])].add(m)
   if all(len(v)==1 for v in forced.values()):
    truth=k;break
  if truth:break
 assert truth==func['minimum'](rows);graphs+=1
laws=[dict(enumerate(F(x,4) for x in w)) for w in I.product(range(5),repeat=3) if sum(w)==4]
pairs_checked=0
for a,b in I.product(laws,repeat=2):
 opt=max(sum(a[i] if j==0 else b[i] for i,j in enumerate(dec))/2 for dec in I.product(range(2),repeat=3))
 assert opt==F(func['bayes'](a,b));pairs_checked+=1
assert subprocess.check_output(['python',p/'replay/observation.py'])==(p/'audit/observation-receipt.json').read_bytes()
print('PASS all',graphs,'nonempty binary observation/encoder/target relation tables; optimal Bayes decision by exhaustive decoder enumeration on',pairs_checked,'ordered pairs of normalized 3-point laws (quarter-grid); exact-byte manuscript observation receipt match.')
