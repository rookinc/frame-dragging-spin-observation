#!/usr/bin/env python3
"""Exact checks for the reconstructed twelve-section closure model.

Python 3.10+, standard library only. Run from any directory.
This checks consequences of the displayed registry and collision law. It does
NOT replay the original native connection or certify an external S3 crosswalk.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import csv
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def transpose(a):
    return [list(row) for row in zip(*a)]

def mul(a, b):
    bt = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]

def add(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]

def scale(k,a):
    return [[k*x for x in row] for row in a]

def kron(a,b):
    return [[a[i][j]*b[k][l] for j in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]

def flat(a):
    return tuple(x for row in a for x in row)

def rank(a):
    if not a: return 0
    a = [[Q(x) for x in row] for row in a]
    nr,nc=len(a),len(a[0]); pivot=0
    for col in range(nc):
        found=next((i for i in range(pivot,nr) if a[i][col]),None)
        if found is None: continue
        a[pivot],a[found]=a[found],a[pivot]
        v=a[pivot][col];a[pivot]=[x/v for x in a[pivot]]
        for i in range(pivot+1,nr):
            if a[i][col]:
                v=a[i][col];a[i]=[x-v*y for x,y in zip(a[i],a[pivot])]
        pivot+=1
        if pivot==nr: break
    return pivot

def inverse(a):
    n=len(a);a=[[Q(x) for x in a[i]]+[Q(i==j) for j in range(n)] for i in range(n)]
    for c in range(n):
        p=next((i for i in range(c,n) if a[i][c]),None)
        if p is None: raise ValueError('singular matrix')
        a[c],a[p]=a[p],a[c];v=a[c][c];a[c]=[x/v for x in a[c]]
        for i in range(n):
            if i!=c:
                v=a[i][c];a[i]=[x-v*y for x,y in zip(a[i],a[c])]
    return [r[n:] for r in a]

def commute(a,b): return mul(a,b)==mul(b,a)
def perm_matrix(p): return [[int(p[j]==i) for j in range(len(p))] for i in range(len(p))]
def compose(p,q): return tuple(p[q[i]] for i in range(len(p)))

def commutant_dimension(mats):
    n=len(mats[0]);equations=[]
    for a in mats:
        for i in range(n):
            for j in range(n):
                row=[0]*(n*n)
                for k in range(n):
                    row[i*n+k]+=a[k][j]
                    row[k*n+j]-=a[i][k]
                equations.append(row)
    return n*n-rank(equations)

def pair_partitions(xs):
    if not xs:
        yield ();return
    for j in range(1,len(xs)):
        for rest in pair_partitions(xs[1:j]+xs[j+1:]):
            yield ((xs[0],xs[j]),)+rest

def square_registrations(p,q):
    for a,b in [(p,q),(q,p)]:
        for fa,fb in product([0,1],repeat=2):
            aa=a[::(-1 if fa else 1)];bb=b[::(-1 if fb else 1)]
            yield {aa[0]:0,aa[1]:2,bb[0]:1,bb[1]:3}

def gf2_rank(rows):
    pivots={}
    for row in rows:
        while row:
            p=row.bit_length()-1
            if p in pivots:row^=pivots[p]
            else:pivots[p]=row;break
    return len(pivots)

def main():
    checks={};measurements={}
    def check(name,ok):
        checks[name]=bool(ok)
        if not ok:raise AssertionError(name)
    coords={int(r['section']):(int(r['sheet']),int(r['square_cyclic']))
            for r in json.loads((ROOT/'data/registry.json').read_text())['rows']}
    ids=tuple(range(12));lookup={v:k for k,v in coords.items()}
    a=tuple(lookup[(coords[x][0],(coords[x][1]+2)%4)] for x in ids)
    pairs=tuple(sorted({tuple(sorted((x,a[x]))) for x in ids}))
    edges=tuple(e for e in combinations(ids,2) if e not in pairs)
    es=set(edges)
    triangles=tuple(t for t in combinations(ids,3) if all(e in es for e in combinations(t,2)))
    def collision(t,c):
        pp=tuple(combinations(t,2))
        return (sum(c[x][0]==c[y][0] for x,y in pp),sum(c[x][1]==c[y][1] for x,y in pp))
    def pattern(c):return tuple(int(collision(t,c)[0]==collision(t,c)[1]) for t in triangles)
    def p6(c):
        return [[(3*int(c[x][0]==c[y][0])-1)*
                 (int(c[x][1]==c[y][1])-int((c[x][1]-c[y][1])%4==2)) for y in ids] for x in ids]
    omega=pattern(coords);typ=Counter(collision(t,coords) for t in triangles)
    check('registry_bijection',len(lookup)==12)
    check('graph_counts',len(pairs)==6 and len(edges)==60 and len(triangles)==160)
    check('triangle_classes',typ=={(1,1):48,(0,0):24,(1,0):48,(0,1):36,(0,3):4})
    check('twisted_count',sum(omega)==72)
    I=eye(12);Ap=perm_matrix(a)
    A=[[int(i!=j and tuple(sorted((i,j))) in es) for j in ids] for i in ids]
    Qavg=[[Q(int(coords[i][1]==coords[j][1]),3) for j in ids] for i in ids]
    Swithin=[[Q(int(coords[i][0]==coords[j][0]),4) for j in ids] for i in ids]
    PO=scale(Q(1,2),add(I,scale(-1,Ap)))
    PE=add(I,scale(-1,Qavg));P=mul(PE,PO)
    check('projector_formula',P==scale(Q(1,6),p6(coords)))
    check('projector_symmetric_idempotent',transpose(P)==P and mul(P,P)==P)
    check('rank_four',rank(P)==4 and sum(P[i][i] for i in ids)==4)
    wrong=mul(add(I,scale(-1,Swithin)),PO)
    check('within_sheet_averaging_counterexample',wrong==PO and rank(wrong)==6)
    check('adjacency_annihilates',mul(A,P)==[[0]*12 for _ in ids])
    check('adjacency_spectrum',rank(A)==6 and rank(add(A,scale(2,I)))==7 and rank(add(A,scale(-10,I)))==11)
    PN=add(add(I,scale(Q(2,5),A)),scale(Q(-1,20),mul(A,A)))
    check('null_projector',PN==PO and rank(PN)==6)
    B=[[0]*12 for _ in ids]
    for t,w in zip(triangles,omega):
        if w:
            for x,y in combinations(t,2):B[x][y]+=1;B[y][x]+=1
    EO=[[int(coords[i][0]!=coords[j][0] and (coords[i][1]-coords[j][1])%4==2)
          for j in ids] for i in ids]
    check('triangle_incidence_operator',B==add(scale(4,A),scale(-2,EO)))
    check('incidence_projector_reconstruction',scale(Q(1,6),mul(add(scale(4,I),scale(-1,B)),PN))==P)
    check('incidence_action_minus_two',mul(B,P)==scale(-2,P))
    expected_bspec={36:1,-12:1,4:2,-6:4,-2:4}
    check('incidence_spectrum_exact',all(12-rank(add(B,scale(-v,I)))==m for v,m in expected_bspec.items()))
    # Rational basis for E x W, read in original section ordering.
    eb=((1,-1,0),(0,1,-1));wb=((1,0,-1,0),(0,1,0,-1))
    Z=[[u[coords[x][0]]*v[coords[x][1]] for u in eb for v in wb] for x in ids]
    Zi=mul(inverse(mul(transpose(Z),Z)),transpose(Z))
    check('basis_projector_agreement',mul(Z,Zi)==P)
    ss=list(permutations(range(3)))
    dd=[tuple((eps*q+k)%4 for q in range(4)) for eps in [1,-1] for k in range(4)]
    hs=[tuple(lookup[(s[coords[x][0]],d[coords[x][1]])] for x in ids) for s in ss for d in dd]
    hset=set(hs)
    check('product_group_48',len(hset)==48 and all(compose(g,h) in hset for g in hs for h in hs))
    check('all_product_actions_preserve_projector',all(commute(perm_matrix(g),P) for g in hs))
    check('restrictions_intertwine',all(mul(perm_matrix(g),Z)==mul(Z,mul(mul(Zi,perm_matrix(g)),Z)) for g in hs))
    sps=[tuple(lookup[(s[coords[x][0]],coords[x][1])] for x in ids) for s in ss]
    dps=[tuple(lookup[(coords[x][0],d[coords[x][1]])] for x in ids) for d in dd]
    S=[mul(mul(Zi,perm_matrix(g)),Z) for g in sps]
    D=[mul(mul(Zi,perm_matrix(g)),Z) for g in dps]
    check('all_48_cross_commutators_zero',all(commute(s,d) for s in S for d in D))
    check('factor_algebra_dimensions',rank([flat(s) for s in S])==4 and rank([flat(d) for d in D])==4)
    check('mutual_commutant_dimensions',commutant_dimension(S)==4 and commutant_dimension(D)==4)
    check('joint_full_matrix_algebra',rank([flat(mul(s,d)) for s in S for d in D])==16)
    check('joint_commutant_scalar',commutant_dimension(S+D)==1)
    C=S[ss.index((1,2,0))];N=add(scale(2,C),eye(4))
    check('complex_structure_exact',mul(N,N)==scale(-3,eye(4)))
    def parity(p):return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
    check('semilinear_sign_law',all(mul(s,N)==scale(parity(p),mul(N,s)) for p,s in zip(ss,S)))
    check('square_commutes_with_complex_structure',all(commute(d,N) for d in D))
    # The centralizer of the square real algebra inside J-linear maps is two-dimensional.
    check('complex_linear_commutant_real_dimension_two',commutant_dimension(D+[N])==2)
    # Six mutually orthogonal irreducible projectors.
    S0=[[Q(1,3)]*3 for _ in range(3)];SE=add(eye(3),scale(-1,S0))
    q0=[[Q(1,4)]*4 for _ in range(4)]
    z=[1,-1,1,-1];qchi=[[Q(z[i]*z[j],4) for j in range(4)] for i in range(4)]
    qw=scale(Q(1,2),add(eye(4),scale(-1,perm_matrix((2,3,0,1)))))
    ps=[kron(s,q) for s in [S0,SE] for q in [q0,qchi,qw]]
    check('six_sector_ranks',[rank(t) for t in ps]==[1,1,2,2,2,4])
    psum=[[sum(t[i][j] for t in ps) for j in ids] for i in ids]
    check('six_sector_resolution',psum==I and all(mul(t,t)==t for t in ps))
    check('six_sectors_orthogonal',all(mul(ps[i],ps[j])==[[0]*12 for _ in ids] for i in range(6) for j in range(i)))
    # Exhaustive graph-compatible product registrations, modulo global S3 and D8 names.
    regs=[]
    for grouping in pair_partitions(tuple(range(6))):
        opts=[list(square_registrations(pairs[i],pairs[j])) for i,j in grouping]
        for r1,r2 in product(opts[1],opts[2]):
            regs.append({x:(s,q) for s,r in enumerate([opts[0][0],r1,r2]) for x,q in r.items()})
    pats=[pattern(c) for c in regs]
    projkeys=[flat(p6(c)) for c in regs]
    check('registration_census_960',len(regs)==960 and len(set(pats))==960)
    check('native_formula_matches_one',sum(w==omega for w in pats)==1)
    counts=Counter(projkeys)
    check('graph_only_has_160_distinct_projectors',len(counts)==160 and set(counts.values())=={6})
    check('constant_zero_fixed_template_matches_zero',not any(sum(w)==0 for w in pats))
    # All automorphisms of the bare matching-complement graph.
    tri_index={t:i for i,t in enumerate(triangles)}
    preserve_omega=preserve_proj=0;count=0;pkey=flat(p6(coords))
    for pairperm in permutations(range(6)):
        for flips in product([0,1],repeat=6):
            g=[0]*12
            for k,(x,y) in enumerate(pairs):
                dest=pairs[pairperm[k]];g[x]=dest[flips[k]];g[y]=dest[1-flips[k]]
            count+=1
            po=all(omega[tri_index[tuple(sorted(g[x] for x in t))]]==w for t,w in zip(triangles,omega))
            pp=all(pkey[g[i]*12+g[j]]==pkey[i*12+j] for i in ids for j in ids)
            preserve_omega+=int(po);preserve_proj+=int(pp)
            if po:check('decorated_automorphism_in_H_'+str(preserve_omega),tuple(g) in hset)
    check('bare_graph_automorphisms_46080',count==46080)
    check('decorated_model_automorphisms_48',preserve_omega==48)
    check('projector_stabilizer_288',preserve_proj==288 and count//preserve_proj==160)
    # Binary triangle-to-edge system: consistency of the reconstructed holonomy.
    eindex={e:i for i,e in enumerate(edges)}
    rows=[sum(1<<eindex[e] for e in combinations(t,2)) for t in triangles]
    rr=gf2_rank(rows);aug=gf2_rank([r+(w<<60) for r,w in zip(rows,omega)])
    check('binary_edge_system_rank49_nullity11',rr==49 and aug==49)
    measurements.update({
      'section_count':12,'edge_count':60,'triangle_count':160,'twisted_count':72,
      'flat_count':88,'product_group_order':48,'cross_factor_comparisons':48,
      'group_product_comparisons':2304,'mixed_rank':4,'wrong_projector_rank':6,
      'factor_algebra_dimensions':[4,4],'factor_commutant_dimensions':[4,4],
      'joint_algebra_dimension':16,'joint_commutant_dimension':1,
      'sector_dimensions':[1,1,2,2,2,4],
      'adjacency_eigenvalues_multiplicities':{'10':1,'-2':5,'0':6},
      'closure_incidence_eigenvalues_multiplicities':{'36':1,'-12':1,'4':2,'-6':4,'-2':4},
      'registration_count':960,'collision_template_matches':1,
      'distinct_graph_compatible_projectors':160,'registrations_per_projector':6,
      'bare_graph_automorphism_count':46080,'decorated_model_automorphism_count':48,
      'projector_stabilizer_count':288,'constant_zero_fixed_template_matches':0,
      'triangle_edge_system_rank':rr,'triangle_edge_system_nullity':60-rr,
      'triality_matrix_rational_basis':[[str(x) for x in row] for row in C],
      'complex_structure_sqrt3_multiple':[[str(x) for x in row] for row in N]})
    data=ROOT/'data';data.mkdir(exist_ok=True)
    for filename,matrix in [('adjacency.csv',A),('mixed_projector_times6.csv',p6(coords)),('closure_incidence.csv',B)]:
        with (data/filename).open('w',newline='') as f:csv.writer(f).writerows(matrix)
    with (data/'triangles_reconstructed.csv').open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(['u','v','w','c_sheet','c_square','omega'])
        for t,w in zip(triangles,omega):writer.writerow([*t,*collision(t,coords),w])
    with (data/'edges.csv').open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(['u','v']);writer.writerows(edges)
    report={'status':'PASS','scope':'exact reconstruction from displayed registry and collision formula',
            'original_connection_replayed':False,'external_S3_crosswalk_certified':False,
            'physical_spin_or_angular_momentum_derived':False,
            'measurements':measurements,'checks':checks}
    report['input_sha256']=hashlib.sha256((data/'registry.json').read_bytes()).hexdigest()
    (ROOT/'verification/report.json').write_text(json.dumps(report,indent=2)+'\n')
    lines=['VERIFICATION: PASS','SCOPE: reconstructed finite model, not original native-connection replay']
    lines.extend(f'{k}: {v}' for k,v in measurements.items() if 'matrix' not in k and 'multiple' not in k)
    lines += [f'checks_passed: {len(checks)}','original_connection_replayed: false','external_S3_crosswalk_certified: false']
    (ROOT/'verification/report.txt').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines))

if __name__=='__main__':
    try:main()
    except Exception as exc:
        print(f'VERIFICATION: FAIL\n{type(exc).__name__}: {exc}',file=sys.stderr)
        raise
