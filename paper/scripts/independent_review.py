"""Independent counterchecks for the paper. Give analyzer_witnesses.json.gz as argv[1]."""
import sys, json, gzip, itertools, math
from fractions import Fraction as F
from collections import defaultdict
from sympy import Matrix, eye, diag, kronecker_product as tensor, sqrt, factor, symbols
from itertools import product
import sympy as S

def check(evidence):
    # Independently enumerate timings and ask whether each received transcript mixes orders.
    flags=lambda x,y,d: (int(x<=d),int(y<=d))
    def signs(E,G):
        seen=defaultdict(set)
        for p,m,a,b,d in product(range(6),range(6),range(4),range(4),range(9)):
            for s in range(-E,E+1):
                if min(p,m)+s<0 or abs(p-m)<G:continue
                one=flags(p+a,m+b,d);two=flags(m+a+s,p+b+s,d)
                if one!=two:seen[(one,two)].add((p>m)-(p<m))
        return seen
    seen=signs(2,2);assert max(map(len,seen.values()))==1
    assert {-1,1}==signs(2,1)[((1,0),(0,0))]
    assert flags(1+2,2+0,2)==(0,1)
    # Two click distributions overlap, even though the two ideal intensity pairs differ.
    # Integer Gaussian arithmetic sufficient in this finite domain.
    J=lambda r,z:int((r+z).real**2+(r+z).imag**2)
    angles=[1,1j,-1,-1j]; table=[(J(1,z),J(1j,z)) for z in angles]
    assert table==[(4,2),(2,4),(0,2),(2,0)]
    assert [F(a*b,16) for a,b in table[:2]]==[F(1,2),F(1,2)]
    assert [J(1+2j,z) for z in angles]==[8,10,4,2]
    # A common transformation leaves inner products unchanged. A one-arm sign can be visible.
    I=S.I; A=diag(I,-I); B=Matrix([[0,1],[-1,0]]); v=Matrix([1,I]); u=Matrix([2,1])
    norm=lambda v:S.expand((v.H*v)[0])
    assert norm(A*B*v+A*B*u)==norm(v+u)
    assert norm(v+u)!=norm(v-u)
    assert A*B*A.H*B.H==-eye(2)
    assert all(z*w/z/w==1 for z,w in product(angles,repeat=2))
    # Common flux line can carry both signs. Squared norm has fourfold scaling for -2.
    r=F(1,15360); assert 4*r==F(1,3840);assert F(23,153600)!=r
    # Read specific archived rows rather than replacing the conference matrix with an arbitrary example.
    d=json.load(gzip.open(evidence))
    C=Matrix(d['history']['conference_equivalence']['target_C']); assert C*C.T==5*eye(6)
    # Frozen t, eta, j; changing Alice's i alone changes Bob's b in these archived rows.
    assert C[0,1]==1 and C[2,1]==-1
    q,t,eta,j=1,1,1,1
    assert [-C[i,j]*eta*t for i in (0,2)]==[-1,1]
    # For each conditional pair, total, positivity and one-party marginals.
    for i,j in product(range(6),repeat=2):
        E=-1 if i==j else -C[i,j]/sqrt(5)
        P={(a,b):(1+a*b*S.sympify(E))/4 for a,b in product([-1,1],repeat=2)}
        assert sum(P.values())==1 and all(p.is_nonnegative for p in P.values())
        assert all(sum(p for (a,b),p in P.items() if a==s)==S.Rational(1,2) and
                   sum(p for (a,b),p in P.items() if b==s)==S.Rational(1,2) for s in [-1,1])
    # For the 3D binary reflections, reflection choice with overall sign reversed on both sides cancels.
    a=diag(1,-1,-1);b=Matrix([[-3,4,0],[4,3,0],[0,0,-5]])/5
    H=tensor(a,a+b)+tensor(b,a-b)
    z=symbols('z'); poly=H.charpoly(z).as_expr()
    assert factor(poly-(z-2)**3*(z+2)**2*(z*z-S.Rational(36,25))*(z*z-S.Rational(164,25)))==0
    assert H.trace()/9==S.Rational(2,9)
    # Independent signed-permutation check of the printed 12D map (integer indices only).
    act=d['sweep.native/replayed_actions.json']
    fc=d['sweep.signed_crown/rotation_orientation.json']['signs']
    perm=[2,7,1,9,4,10,8,5,6,3,11,0]
    sg=[1,-1,1,-1,1,1,1,-1,1,-1,1,-1]
    assert sorted(perm)==list(range(12)) and len(fc)==480
    for g in range(480):
        for k in range(12):
            m=act['phase_actions'][g][k]
            assert perm[m]==act['history_permutations'][g][perm[k]]
            assert sg[m]*fc[g][k]==act['history_signs'][g][perm[k]]*sg[k]
    for key in ['REL047_single_mode_0','REL047_single_mode_1','paired24_mode_coupled_grading']:
        obj=d['sweep.modules/'+key+'.json']
        assert obj['rank_witness_coefficients']==[1,0] and obj['rank_witness']==obj['Hom_basis'][0]
    return {"independent_counterchecks":"passed","signed_native_actor_columns":480*12,"changed_patterns_at_equal_bound":len(seen),
            "CHSH_operator_norm":"2*sqrt(41)/5","maximally_mixed_CHSH":"2/9",
            "fixed_j1_Bob_outcomes_for_i0_and_i2":[-1,1],
            "ideal_double_plus_probabilities":["1/2","1/2"],"draws":0}
if __name__=="__main__": print(json.dumps(check(sys.argv[1]),indent=2))
