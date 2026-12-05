"""Reconstruct path lifting from the native graph and deck permutations."""
from collections import Counter
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
j = json.loads((HERE/'inputs/g60_native_generator_input_bundle_001.v1.json').read_text())
identity = list(range(60))
a,b = ([j['relabeled_involution_'+label+'_current_labels'][str(i)] for i in identity] for label in ('a','b'))
c = [a[b[i]] for i in identity]
group = {'1':identity,'a':a,'b':b,'ab':c}
E = {tuple(sorted(e)) for e in j['current_edges']}
assert len(E) == 120 and all(c[i] == b[a[i]] for i in identity)
assert all({tuple(sorted((g[x],g[y]))) for x,y in E} == E for g in group.values())
fibre = {v:min(g[v] for g in group.values()) for v in identity}
assert sorted(Counter(fibre.values()).values()) == [4]*15
neigh={v:sorted(y if x==v else x for x,y in E if x==v or y==v) for v in identity}
step = {(v,fibre[w]):w for v in identity for w in neigh[v]}
assert len(step)==240
adj={v:sorted(fibre[w] for w in neigh[v]) for v in set(fibre.values())}
assert all(sorted(fibre[w] for w in neigh[x])==adj[fibre[x]] for x in identity)
cycles={k:set() for k in (3,4,5)}
def paths(p):
    for n in adj[p[-1]]:
        if n==p[0] and len(p) in cycles and p[1]<p[-1]: cycles[len(p)].add(tuple(p))
        if n>p[0] and n not in p and len(p)<5: paths(p+[n])
for v in adj: paths([v])
def lift(x,path):
    for j in (*path[1:],path[0]): x=step[x,j]
    return x
counts={}
for n,loops in cycles.items():
    count=Counter()
    for path in sorted(loops):
        xs=[x for x in identity if fibre[x]==path[0]]
        hs=[name for name,g in group.items() if all(lift(x,path)==g[x] for x in xs)]
        assert len(hs)==1
        assert all(lift(x,path)==lift(x,(path[0],*path[:0:-1])) for x in xs)
        count[hs[0]]+=1
    counts[n]=dict(count)
assert counts=={3:{'1':10},4:{},5:{'ab':6,'b':6}}
print(json.dumps({'vertices':60,'chambers':15,'holonomy_counts':counts,'both_directions_all_four_starts':True},indent=2))
