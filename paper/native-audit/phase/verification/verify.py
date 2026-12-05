#!/usr/bin/env python3
"""Exact first-draft verification from the supplied 480-row native certificate.

Python standard library only. Source pass flags are never used as acceptance.
Graph adjacency, Project 41 history/cellular producers, and physical data are not
reconstructed. Infinite-group claims have proofs in the manuscript.
"""
from __future__ import annotations
import argparse
import csv
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_SHA256 = 'b37313b135495752b11e525bb61979163fdf54aec4be4f5d027dcee64c9efc21'

def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))

def inverse(p):
    q = [0] * len(p)
    for i, j in enumerate(p): q[j] = i
    return tuple(q)

def parity(p):
    return sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p))) % 2

def cycle_type(p):
    seen=set(); lengths=[]
    for i in range(len(p)):
        if i in seen: continue
        j=i; n=0
        while j not in seen:
            seen.add(j); n+=1; j=p[j]
        lengths.append(n)
    return tuple(sorted(lengths))

def cycles(*cs):
    p=list(range(5))
    for c in cs:
        for i,j in enumerate(c): p[j]=c[(i+1)%len(c)]
    return tuple(p)

def ref_mul(x,y):
    p,k,f=x; q,l,h=y
    return (compose(p,q),(k+(-1 if f else 1)*l)%4,(f+h)%2)

def matmul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(len(B)))
                       for j in range(len(B[0]))) for i in range(len(A)))

def eye(n): return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def mneg(A): return tuple(tuple(-x for x in r) for r in A)
def mpow(A,n):
    out=eye(len(A))
    for _ in range(n): out=matmul(out,A)
    return out

def kron(A,B):
    return tuple(tuple(A[i][j]*B[p][q] for j in range(len(A[0])) for q in range(len(B[0])))
                 for i in range(len(A)) for p in range(len(B)))
def mv(A,v): return tuple(sum(a*b for a,b in zip(r,v)) for r in A)

def rank(A):
    if not A: return 0
    M=[list(map(Fraction,r)) for r in A]; r=0; m=len(M); n=len(M[0])
    for c in range(n):
        p=next((i for i in range(r,m) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; z=M[r][c]; M[r]=[v/z for v in M[r]]
        for i in range(m):
            if i!=r and M[i][c]:
                z=M[i][c]; M[i]=[M[i][j]-z*M[r][j] for j in range(n)]
        r+=1
        if r==m: break
    return r

def main(input_path: Path, output: Path):
    raw=input_path.read_bytes(); cert=json.loads(raw)
    checks={}
    def check(name, condition):
        checks[name]=bool(condition)
        if not condition: raise AssertionError(name)

    check('input_sha256_matches_frozen_native_certificate',hashlib.sha256(raw).hexdigest()==EXPECTED_SHA256)
    rows=sorted(cert['mapping_rows'],key=lambda r:r['actual_index'])
    check('actual_indices_are_0_through_479',[r['actual_index'] for r in rows]==list(range(480)))
    perms=[tuple(r['actual_permutation']) for r in rows]
    refs=[(tuple(r['reference_element']['s5_permutation']),
           r['reference_element']['d8_rotation'],r['reference_element']['d8_flip']) for r in rows]
    check('all_native_rows_are_sixty_point_bijections',all(sorted(p)==list(range(60)) for p in perms))
    check('native_permutations_are_distinct',len(set(perms))==480)
    expected={(p,k,f) for p in permutations(range(5)) for k in range(4) for f in range(2) if parity(p)==k%2}
    check('reference_bijection_is_complete',set(refs)==expected and len(set(refs))==480)
    index={g:i for i,g in enumerate(refs)}; pindex={p:i for i,p in enumerate(perms)}
    ident=index[(tuple(range(5)),0,0)]
    I2=eye(2); R=((0,-1),(1,0)); F=((1,0),(0,-1))
    mats=[matmul(mpow(R,k),mpow(F,f)) for _,k,f in refs]
    table=[]; native_product_failures=0; plane_product_failures=0
    for i,x in enumerate(refs):
        row=[]
        for j,y in enumerate(refs):
            z=index[ref_mul(x,y)]; row.append(z)
            native_product_failures += compose(perms[i],perms[j]) != perms[z]
            plane_product_failures += matmul(mats[i],mats[j]) != mats[z]
        table.append(row)
    check('all_230400_native_products_match_model',native_product_failures==0)
    check('all_230400_phase_plane_products_match',plane_product_failures==0)
    inv=[pindex[inverse(p)] for p in perms]
    def mul(i,j): return table[i][j]
    def power(i,n):
        if n<0: i=inv[i]; n=-n
        y=ident
        for _ in range(n): y=mul(y,i)
        return y
    def comm(i,j): return mul(mul(mul(i,j),inv[i]),inv[j])
    def conj(i,j): return mul(mul(i,j),inv[i])
    def subgroup(gens):
        gens=tuple(set(gens)); found={ident}; stack=[ident]
        while stack:
            a=stack.pop()
            for b in gens:
                c=mul(a,b)
                if c not in found: found.add(c); stack.append(c)
        return frozenset(found)
    def element_order(i):
        x=ident
        for n in range(1,481):
            x=mul(x,i)
            if x==ident: return n
        raise AssertionError('finite element order not found')
    orders=[element_order(i) for i in range(480)]
    check('all_recorded_orders_independently_reproduced',all(orders[i]==rows[i]['actual_order'] for i in range(480)))
    # A deliberately damaged source-to-model correspondence is rejected without changing the file.
    damaged=list(perms); damaged[1]=perms[2]
    corruption_witness=next(((i,j) for i in range(480) for j in range(480)
                             if compose(damaged[i],damaged[j])!=damaged[mul(i,j)]),None)
    check('corrupted_native_correspondence_detected',corruption_witness is not None)
    a=index[(tuple(range(5)),2,0)]
    rho=index[(cycles((0,2),(1,3)),2,0)]
    s=index[(cycles((0,3),(1,2)),0,1)]
    t=index[(cycles((1,3)),1,1)]
    g=mul(s,t); z=mul(rho,a)
    check('named_commutator_witness_matches_indices',(s,t,g,rho)==(1,4,5,2))
    check('parent_g_square_is_rho_and_fourth_is_identity',power(g,2)==rho and power(g,4)==ident and rho!=ident)
    check('native_commutator_is_rho',comm(s,t)==rho)
    check('rho_has_four_fixed_points_28_exchanges',Counter(cycle_type(perms[rho]))==Counter({1:4,2:28}))
    check('g_has_native_parent_cycle_type',Counter(cycle_type(perms[g]))==Counter({1:2,2:1,4:14}))
    center={i for i in range(480) if all(mul(i,j)==mul(j,i) for j in range(480))}
    check('global_center_is_exactly_identity_and_deck',center=={ident,a})

    Vrel={tuple(range(5)),cycles((0,1),(2,3)),cycles((0,2),(1,3)),cycles((0,3),(1,2))}
    H=frozenset(index[(p,k,0)] for p in Vrel for k in (0,2))
    NH={i for i in range(480) if frozenset(conj(i,h) for h in H)==H}
    centralizer={i for i in NH if all(conj(i,h)==h for h in H)}
    check('relation_registration_register_order8',len(H)==8)
    check('normalizer_order96',len(NH)==96)
    check('normalizer_kernel_is_exponent_two_order16',len(centralizer)==16 and Counter(orders[i] for i in centralizer)==Counter({1:1,2:15}))
    check('qH_matches_native_fixedpoint_classifier',all(
        (not any(perms[i][v]==v for v in range(60))) == ((refs[i][1]//2) ^ (refs[i][0]!=tuple(range(5)))) for i in H))
    D=subgroup([s,t]); Gamma0=subgroup([s,t,a]); C_D={i for i in D if all(mul(i,j)==mul(j,i) for j in D)}
    check('dihedral_core_order8_center_rho',len(D)==8 and C_D=={ident,rho})
    check('Gamma0_is_D8_times_C2',len(Gamma0)==16 and a not in D and Gamma0<=NH)
    cGamma={i for i in Gamma0 if all(mul(i,j)==mul(j,i) for j in Gamma0)}
    extra=cGamma-D
    check('two_external_central_generators',extra=={a,z})
    check('algebraic_kernel_assignment_rho_z_a',mul(rho,z)==a and refs[z]==(cycles((0,2),(1,3)),0,0))
    H0=subgroup([a,mul(s,z)])
    cosets=[frozenset(mul(power(g,k),h) for h in H0) for k in range(4)]
    check('H0_order4_four_disjoint_cosets',len(H0)==4 and len(set(cosets))==4 and len(set.union(*(set(c) for c in cosets)))==16)
    coset_index={x:k for k,C in enumerate(cosets) for x in C}
    surface_action={i:tuple(coset_index[mul(i,power(g,k))] for k in range(4)) for i in Gamma0}
    kernel_surface={i for i,p in surface_action.items() if p==tuple(range(4))}
    check('surface_kernel_exactly_deck',kernel_surface=={ident,a})
    stabilizers=[frozenset(conj(power(g,k),h) for h in H0) for k in range(4)]
    check('surface_stabilizers_have_period_two',stabilizers[0]==stabilizers[2] and stabilizers[1]==stabilizers[3] and stabilizers[0]!=stabilizers[1])
    check('surface_rotation_has_period_four',surface_action[g]==(1,2,3,0))
    check('phase_plane_identifies_a_rho_and_forgets_z',mats[a]==mats[rho]==mneg(I2) and mats[z]==I2)
    check('phase_image_on_Gamma0_has_order8',len({mats[i] for i in Gamma0})==8)

    companions={i for i,(p,k,f) in enumerate(refs) if cycle_type(p)==(1,1,1,2) and k%2==1 and f==0}
    G24=subgroup(companions); Kphase={i for i in G24 if refs[i][1]==0}
    check('twenty_companions_generate_orientation_subgroup',len(companions)==20 and G24==frozenset(i for i,(_,k,f) in enumerate(refs) if f==0))
    check('all_companions_square_to_a',all(power(i,2)==a and orders[i]==4 for i in companions))
    check('phase_fibres_all_size60',Counter(refs[i][1] for i in G24)==Counter({0:60,1:60,2:60,3:60}))
    check('k_is_homomorphism_on_G24',all(refs[mul(i,j)][1]==(refs[i][1]+refs[j][1])%4 for i in G24 for j in G24))
    check('phase_kernel_is_native_A5',len(Kphase)==60 and all(parity(refs[i][0])==0 for i in Kphase))
    derived=subgroup(comm(i,j) for i in G24 for j in G24)
    check('G24_derived_equals_phase_kernel',derived==Kphase)
    check('phase_kernel_is_perfect',subgroup(comm(i,j) for i in Kphase for j in Kphase)==Kphase)
    parents={i for i in G24 if cycle_type(refs[i][0])==(1,4)}
    residuals={power(i,2) for i in parents}
    check('sixty_parents_fifteen_residuals',len(parents)==60 and len(residuals)==15)
    check('all_residuals_have_phase_exponent2',all(refs[i][1]==2 for i in residuals))
    invs=[i for i in range(480) if orders[i]==2]
    pairs=[(i,j) for i in invs for j in invs if mul(i,j) in parents]
    check('83_involutions_480_ordered_factorizations',len(invs)==83 and len(pairs)==480)
    check('eight_factorizations_per_parent',set(Counter(mul(i,j) for i,j in pairs).values())=={8})
    check('32_factorizations_per_residual',set(Counter(comm(i,j) for i,j in pairs).values())=={32})
    dihedrals={subgroup(pair) for pair in pairs}
    check('sixty_distinct_D8s',len(dihedrals)==60 and all(len(d)==8 for d in dihedrals))
    remaining=set(dihedrals); dorbits=[]
    while remaining:
        d=min(remaining,key=lambda x:tuple(sorted(x)))
        orb={frozenset(conj(i,h) for h in d) for i in range(480)}
        dorbits.append(orb); remaining-=orb
    check('D8_conjugacy_orbits_30_30',sorted(map(len,dorbits))==[30,30])
    remain=set(pairs); pair_orbits=[]
    while remain:
        i,j=min(remain); orb={(conj(x,i),conj(x,j)) for x in range(480)}
        pair_orbits.append(orb); remain-=orb
    check('ordered_pair_orbits_four_times120',sorted(map(len,pair_orbits))==[120]*4)
    fixed_profiles=[]
    for orb in dorbits:
        cc=Counter(sum(all(perms[i][v]==v for i in d) for v in range(60)) for d in orb)
        fixed_profiles.append(dict(cc))
    check('D8_common_fixedpoint_profiles',sorted([next(iter(p)) for p in fixed_profiles])==[0,2] and all(len(p)==1 for p in fixed_profiles))
    theta=[index[(p,(-k+2*f)%4,f)] for p,k,f in refs]
    check('central_twist_is_involutive',all(theta[theta[i]]==i for i in range(480)))
    check('central_twist_all_products',all(theta[mul(i,j)]==mul(theta[i],theta[j]) for i in range(480) for j in range(480)))
    orbit_id={d:k for k,orb in enumerate(dorbits) for d in orb}
    check('central_twist_exchanges_D8_orbits',all(orbit_id[frozenset(theta[i] for i in d)]!=orbit_id[d] for d in dihedrals))
    check('central_twist_preserves_all_residuals',all(theta[i]==i for i in residuals))
    # Sparse comparison (U_s U_t + U_t U_s)(e_v-e_rho(v))=0.
    sparse_count=0; sparse_fail=0
    for i,j in pairs:
        rr=comm(i,j); ij=mul(i,j); ji=mul(j,i)
        for v in range(60):
            rv=perms[rr][v]
            acc=Counter()
            for w,coef in [(perms[ij][v],1),(perms[ij][rv],-1),(perms[ji][v],1),(perms[ji][rv],-1)]: acc[w]+=coef
            sparse_fail+=any(acc.values()); sparse_count+=1
    check('28800_residual_odd_anticommutations',sparse_count==28800 and sparse_fail==0)
    check('all_residual_odd_dimensions_28',all(sum(perms[i][v]!=v for v in range(60))//2==28 for i in residuals))

    trans=sorted({refs[i][0] for i in companions}); triple_types=Counter(); target_rows=[]; residual_word_counts=Counter()
    for p,q,rp in product(trans,repeat=3):
        pp=compose(compose(p,q),rp); typ=cycle_type(pp); triple_types[str(typ)]+=1
        if typ!=(1,4): continue
        target=compose(pp,pp)
        for signs in product((-1,1),repeat=3):
            letters=[index[(p0,inc%4,0)] for p0,inc in zip((p,q,rp),signs)]
            parent=mul(mul(letters[0],letters[1]),letters[2]); rr=power(parent,2)
            checkval=refs[rr][0]==target and refs[rr][1:]==(2,0)
            if not checkval: raise AssertionError('word residual mismatch')
            nu=sum(signs); N=2*nu
            residual_word_counts[(rr,nu)]+=1
            if rr==rho:
                target_rows.append({'transposition_1':p,'transposition_2':q,'transposition_3':rp,'sign_1':signs[0],'sign_2':signs[1],'sign_3':signs[2], 'parent_actual_index':parent,'residual_actual_index':rr,'integer_N':N,'residual_winding_nu':nu,'phase_multiple_of_pi':nu})
    check('triple_type_census_480_340_180',triple_types==Counter({'(1, 4)':480,'(1, 1, 1, 2)':340,'(2, 3)':180}))
    check('256_target_word_resolutions',len(target_rows)==256)
    wind=Counter(x['residual_winding_nu'] for x in target_rows)
    check('target_winding_census_32_96_96_32',wind==Counter({-3:32,-1:96,1:96,3:32}))
    check('all_fifteen_residuals_share_winding_census',all(Counter({nu:residual_word_counts[(rr,nu)] for nu in (-3,-1,1,3)})==wind for rr in residuals))
    check('four_parent_endpoints_in_256_target_rows',len({x['parent_actual_index'] for x in target_rows})==4)
    def dmul(x,y): return ((x[0]+(-1 if x[1] else 1)*y[0])%4,(x[1]+y[1])%2)
    d8=list(product(range(4),range(2)))
    def carry(x,y): return (x[0]+(-1 if x[1] else 1)*y[0]-dmul(x,y)[0])//4
    check('512_twisted_carry_identities',all(carry(x,y)+carry(dmul(x,y),z0)==(-1 if x[1] else 1)*carry(y,z0)+carry(x,dmul(y,z0)) for x,y,z0 in product(d8,repeat=3)))
    def imul(x,y): return (x[0]+(-1 if x[1] else 1)*y[0],(x[1]+y[1])%2)
    bounded=list(product(range(-5,7),range(2)))
    check('13824_integer_dihedral_associativity_witnesses',all(imul(imul(x,y),z0)==imul(x,imul(y,z0)) for x,y,z0 in product(bounded,repeat=3)))
    check('finite_quarter_turn_corruption_detected',any(
        # Naively adding reduced rotations fails in the presence of reflection.
        (x[0]+y[0])%4 != dmul(x,y)[0] for x,y in product(d8,repeat=2)))
    check('primitive_lift_residual_N2_congruence',refs[rho][1]==2)
    check('bounded_odd_residual_lifts_distinguish_same_endpoint',all((2*n)%4==refs[power(rho,n)][1] for n in range(-20,21)))

    # Constructed four-real-dimensional representation. It is NOT imported as native history on X12.
    JJ=kron(R,I2); DD=kron(F,I2); FW=((0,1),(1,0)); ZZ=kron(I2,FW); I4=eye(4)
    representations={}
    for k,e,f in product(range(4),range(2),range(2)):
        native=mul(mul(power(g,k),power(s,e)),power(z,f))
        representations[native]=matmul(matmul(mpow(JJ,k),mpow(DD,e)),mpow(ZZ,f))
    check('constructed_representation_faithful_order16',len(representations)==16 and len(set(representations.values()))==16)
    check('all_256_constructed_representation_products',all(matmul(representations[i],representations[j])==representations[mul(i,j)] for i in Gamma0 for j in Gamma0))
    check('constructed_rho_minusI',representations[rho]==mneg(I4))
    check('constructed_deck_is_minus_square_reflection',representations[a]==mneg(ZZ))
    check('constructed_s_reverses_J',matmul(matmul(DD,JJ),DD)==mneg(JJ))
    stacked=[[representations[h][i][j]-int(i==j) for j in range(4)] for h in H0 for i in range(4)]
    check('H0_fixed_space_dimension1',4-rank(stacked)==1)
    v=(0,0,-1,1); orbit=[mv(mpow(JJ,k),v) for k in range(4)]
    check('surface_vector_stabilizer_exact_H0',{h for h in Gamma0 if mv(representations[h],v)==v}==set(H0))
    check('four_surface_vectors_span_only_two_real_dimensions',len(set(orbit))==4 and rank(orbit)==2)
    coset_halfturn_trace=sum(surface_action[rho][i]==i for i in range(4))
    check('surface_permutation_module_not_mixed_carrier',coset_halfturn_trace==0 and sum(representations[rho][i][i] for i in range(4))==-4)
    zcases=[]
    for name,Z2 in [('half_turn',mneg(I2))]+[(f'reflection_{k}',matmul(mpow(R,k),FW)) for k in range(4)]:
        z4=kron(I2,Z2)
        image={matmul(matmul(mpow(JJ,k),mpow(DD,e)),mpow(z4,f)) for k,e,f in product(range(4),range(2),range(2))}
        zcases.append({'choice':name,'image_order':len(image)})
    check('central_slot_halfturn_collapses_reflections_faithful',zcases[0]['image_order']==8 and all(x['image_order']==16 for x in zcases[1:]))
    # Direct commutator pairing on D/<rho>.
    pairfail=0
    for u,v0 in product(product((0,1),repeat=2),repeat=2):
        x=mul(power(s,u[0]),power(t,u[1])); y=mul(power(s,v0[0]),power(t,v0[1]))
        bit=(u[0]*v0[1]+u[1]*v0[0])%2
        pairfail+=comm(x,y)!=power(rho,bit)
    check('binary_alternating_commutator_pairing',pairfail==0)

    def key(i):
        p,k,f=refs[i]
        return {'actual_index':i,'s5_permutation':list(p),'rotation':k,'flip':f}
    report={
        'status':'pass','test_count':len(checks),'checks':checks,
        'input':{'path':'inputs/'+input_path.name,'sha256':EXPECTED_SHA256,'permutation_count':480,'degree':60},
        'counts':{'native_products':480**2,'phase_plane_products':480**2,'nonidentity_involutions':len(invs),
                  'rho_parents':len(parents),'rho_residuals':len(residuals),'ordered_involution_pairs':len(pairs),
                  'dihedral_subgroups':len(dihedrals),'D8_conjugacy_orbit_sizes':sorted(map(len,dorbits)),
                  'pair_conjugacy_orbit_sizes':sorted(map(len,pair_orbits)),
                  'normalizer_order':len(NH),'normalizer_kernel_order':len(centralizer),'Gamma0_order':len(Gamma0),
                  'companion_group_order':len(G24),'phase_kernel_order':len(Kphase),'residual_odd_dimension':28,
                  'sparse_anticommutation_checks':sparse_count,'target_word_count':len(target_rows),
                  'integer_carry_checks':512,'integer_associativity_witnesses':len(bounded)**3},
        'selected_elements':{n:key(i) for n,i in [('s',s),('t',t),('g',g),('rho_1',rho),('a_deck',a),('z_relation',z)]},
        'H0_actual_indices':sorted(H0),'four_cosets_actual_indices':[sorted(c) for c in cosets],
        'surface_generator_permutations':{n:list(surface_action[i]) for n,i in [('r',g),('s',s),('z',z),('a',a)]},
        'D8_orbit_common_fixedpoint_profiles':fixed_profiles,
        'target_word_windings':dict(sorted(wind.items())),
        'constructed_representation':{'surface_vectors':orbit,'surface_vector_span_rank':rank(orbit),'surface_permutation_rho_trace':coset_halfturn_trace,'mixed_representation_rho_trace':-4,'z_slot_classification':zcases},
        'negative_controls':{'damaged_correspondence_detected_at_pair':corruption_witness,'naive_unsigned_phase_addition_rejected':True},
        'not_verified_here':[
            'Native graph-adjacency identification and exhaustive enumeration of Aut(G60) from graph edges.',
            'Original Project 41 201AJ quotient/action-to-history producer and 201H873A-878A full common-generator provenance.',
            'Original registered-history complex and cellular 201EI/201EK producers.',
            'An independently selected native four-dimensional history carrier and its simultaneous intertwiner with X12 V_star.',
            'The full balanced-release 41/82-step path, which is cited from its source report.',
            'A physical action functional, physical phase readout, action-scale calibration, or universality test.'
        ],
        'proof_boundary':'Infinite-group, valuation, nonsplitting, and descent assertions are proved in the manuscript; bounded finite tests are not substitutes for those proofs.'
    }
    output.mkdir(parents=True,exist_ok=True)
    (output/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    with (output/'target_word_census.csv').open('w',newline='') as f:
        wr=csv.DictWriter(f,fieldnames=list(target_rows[0])); wr.writeheader(); wr.writerows(target_rows)
    with (output/'native_commutator_pairs.csv').open('w',newline='') as f:
        wr=csv.writer(f);wr.writerow(['s_index','t_index','parent_index','residual_index','subgroup_orbit'])
        for i,j in pairs: wr.writerow([i,j,mul(i,j),comm(i,j),orbit_id[subgroup([i,j])]])
    summary='\n'.join(['STATUS: pass',f'EXACT_CHECKS: {len(checks)}',f'NATIVE_PRODUCT_CHECKS: {480**2}',
                       'SOURCE_HISTORY_AND_CELL_PRODUCERS_REPLAYED: false','PHYSICAL_CALIBRATION_PERFORMED: false'])+'\n'
    (output/'report.txt').write_text(summary)
    print(summary,end='')
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,default=ROOT/'inputs/native_g60_fiber_product_isomorphism_044.json')
    parser.add_argument('--output',type=Path,default=ROOT/'verification/results')
    args=parser.parse_args()
    try: main(args.input,args.output)
    except (AssertionError,KeyError,ValueError,OSError) as exc:
        print(f'VERIFICATION FAILED: {exc}',file=sys.stderr)
        sys.exit(1)
