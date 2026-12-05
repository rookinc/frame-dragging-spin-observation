"""Native G60 phase completion. Only exact integers and the archived permutations enter."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).resolve().parent/'phase'/'inputs'/'native_g60_fiber_product_isomorphism_044.json'
assert sha256(p.read_bytes()).hexdigest()=='b37313b135495752b11e525bb61979163fdf54aec4be4f5d027dcee64c9efc21'
rows=json.loads(p.read_text())['mapping_rows']; group=[]
for row in rows:
    h=row['reference_element']; perm=tuple(row['actual_permutation']); assert sorted(perm)==list(range(60))
    if h['d8_flip']==0: group.append((row['actual_index'],perm,h['d8_rotation']))
assert len(group)==240
# Recompute every ordered product on native vertices; check character composition.
k_by_perm={a:k for _,a,k in group}; assert len(k_by_perm)==240
for _,a,k in group:
    for _,b,l in group:
        assert k_by_perm[tuple(a[i] for i in b)]==(k+l)%4
# Exactly one actor for every input vertex, output vertex and phase, including loops.
full={(y,k) for y in range(60) for k in range(4)}
for x in range(60):
    counts=Counter((a[x],k) for _,a,k in group)
    assert set(counts)==full and all(v==1 for v in counts.values())
fix=sorted((k,i) for i,a,k in group if a[0]==0)
assert fix==[(0,0),(1,3),(2,2),(3,5)]
print(json.dumps({'input_sha256':sha256(p.read_bytes()).hexdigest(),'actors':240,'ordered_products':57600,'start_end_phase_cells':14400,'actors_per_cell':1,'stabilizer_zero_phase_and_index':fix,'minimum_supplement_alphabet':4,'fixed_width_bits':2,'augmented_transitive_action_free':True},indent=2))
