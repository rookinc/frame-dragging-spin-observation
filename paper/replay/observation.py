"""Exact finite examples accompanying Theorems 1-2. Python standard library."""
from fractions import Fraction as F
from itertools import product
import json

def minimum(rows):
    symbols=sorted({a for o,a,m in rows})
    for k in range(1,len(symbols)+1):
        for lab in product(range(k),repeat=len(symbols)):
            color=dict(zip(symbols,lab))
            if all(o!=p or m==n or color[a]!=color[b] for o,a,m in rows for p,b,n in rows):
                return k
    return None

def bayes(p,q):
    assert sum(p.values())==sum(q.values())==1 and min([*p.values(),*q.values()])>=0
    t=p.keys()|q.keys()
    best=sum(max(p.get(i,0),q.get(i,0)) for i in t)/2
    tv=sum(abs(p.get(i,0)-q.get(i,0)) for i in t)/2
    assert best==(1+tv)/2
    return str(best)

def run():
    rows=[(e,a,k) for e in ['uv','vw','wu'] for k,a in enumerate(e)]
    fair={'00':F(1,2),'11':F(1,2)}
    anti={'01':F(1,2),'10':F(1,2)}
    triangle=minimum(rows); full=minimum([(e,(e,a),m) for e,a,m in rows])
    assert (triangle,full)==(3,2) and minimum([('o','a',0),('o','a',1)]) is None
    assert all(sum(w for t,w in fair.items() if t[i]=='1')==sum(w for t,w in anti.items() if t[i]=='1')==F(1,2) for i in [0,1])
    out={'triangle_symbols':triangle,'full_access_symbols':full,'self_loop':'impossible',
         'equal_law_success':bayes(fair,fair),'whole_transcript_success':bayes(fair,anti),
         'overlap_success':bayes({'0':F(3,4),'1':F(1,4)},{'0':F(1,4),'1':F(3,4)})}
    assert list(out.values())==[3,2,'impossible','1/2','1','3/4']
    return out
if __name__=='__main__': print(json.dumps(run(),indent=2))
