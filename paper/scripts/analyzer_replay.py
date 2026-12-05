"""Finite EPR inputs, algebraic probabilities and native intertwiners. No random sampling."""
import ast, gzip, itertools, json
from functools import lru_cache
from collections import Counter
from pathlib import Path
import numpy as np
import sympy as S

HERE=Path(__file__).resolve().parents[1]; D=json.loads(gzip.decompress((HERE/'data/analyzer_witnesses.json.gz').read_bytes()))
q5=S.sqrt(5); z=S.symbols('z'); A=np.array
def pm(p,sign=None):
    n=len(p); assert sorted(p)==list(range(n)); v=np.zeros((n,n),dtype=np.int64); v[p,np.arange(n)]=1 if sign is None else sign; return v
def exact(a,b): return (a-b).applyfunc(S.expand).is_zero_matrix is True
@lru_cache(None)
def num(x):
    # The enclosed coefficient data use only rational arithmetic and sqrt(5).
    def ev(n):
        if isinstance(n,ast.Constant) and type(n.value)==int:return S.Integer(n.value)
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return -ev(n.operand)
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='sqrt' and len(n.args)==1 and ev(n.args[0])==5:return q5
        if isinstance(n,ast.BinOp):
            a,b=ev(n.left),ev(n.right)
            if isinstance(n.op,ast.Add):return a+b
            if isinstance(n.op,ast.Sub):return a-b
            if isinstance(n.op,ast.Mult):return a*b
            if isinstance(n.op,ast.Div):return a/b
        raise ValueError(x)
    return S.expand(ev(ast.parse(str(x),mode='eval').body))
def M(v):return S.Matrix([[num(x) for x in row] for row in v])
res={}
def tables():
    h=D['history']; c=S.Matrix(h['conference_equivalence']['target_C'])
    assert c*c==5*S.eye(6) and c==c.T
    eq=h['conference_equivalence']; a=S.Matrix(h['objects']['conference_block_A'])
    assert S.diag(*eq['row_signs'])*a.extract(eq['row_permutation'],eq['column_permutation'])*S.diag(*eq['column_signs'])==c
    hb,ha=h['objects']['b_indices'],h['objects']['ab_indices']
    H=S.Matrix(h['objects']['K_hist']); assert H.extract(ha,hb)==a
    r=D['reconstruction']; B=S.Matrix(r['B_reconstructed']); p=S.Matrix(pm(r['to_upstream_permutation'],r['column_signs']))
    assert B.T*B==p.T*(H+5*S.eye(12))*p
    X=S.Matrix([[0,1],[1,0]]); Q=S.kronecker_product(X,S.eye(6)); T=S.kronecker_product(S.eye(2),c/q5)
    rho=(S.eye(12)+Q*T/q5)/12; I=S.eye(12); hcell={}
    for q,t in itertools.product((-1,1),repeat=2):
        proj=(I+q*Q)*(I+t*T)/4; hcell[q,t]=S.expand((rho*proj).trace())
        assert proj.trace()==3 and exact(proj*proj,proj) and hcell[q,t]==(1+q*t/q5)/4
    g035=D['program035']; assert S.Matrix(g035['signed_Gram_matrix_B_plus3'])==S.eye(6)+c
    laws={}; correlations={}; pairs=list(itertools.product((-1,1),repeat=2)); half=S.Rational(1,2)
    for i,j in itertools.product(range(6),repeat=2):
        for eta in (-1,1):
            law=dict.fromkeys(pairs,0)
            for (q,t),w in hcell.items():
                a=eta*q;b= -a if i==j else -c[i,j]*eta*t
                law[a,b]+=w
            Eij=-1 if i==j else -c[i,j]/q5; correlations[i,j]=Eij
            for (a,b),w in law.items():
                assert S.expand(w-(1+a*b*S.sympify(Eij))/4)==0 and S.sympify(w).is_nonnegative and (i==j or w.is_positive)
            assert sum(law.values())==1 and all(sum(law[x,y] for y in [-1,1])==half and sum(law[y,x] for y in [-1,1])==half for x in (-1,1))
            laws[str((i,j))]={str(k):str(v) for k,v in law.items()}
    for d in itertools.product((-1,1),repeat=6):
        for i,j in itertools.permutations(range(6),2):
            for a,b in pairs:
                assert (d[i]*a)*(d[j]*b)*(d[i]*d[j]*c[i,j])==a*b*c[i,j]
    i0,i1=g035['conditional_interface']['Alice_settings']; j0,j1=g035['conditional_interface']['Bob_settings']
    raw=correlations[i0,j0]+correlations[i0,j1]+correlations[i1,j0]-correlations[i1,j1]
    assert S.expand(raw+1+3/q5)==0
    signs=tuple(itertools.product((-1,1),repeat=4))
    hist=Counter(sum(a0*(b0+b1)+a1*(b0-b1) for a0,a1,b0,b1 in row)//4 for row in itertools.product(signs,repeat=4))
    assert dict(hist)=={-2:4096,-1:16384,0:24576,1:16384,2:4096}
    Z=S.diag(1,-1,-1);R=S.Matrix([[-3,4,0],[4,3,0],[0,0,-5]])/5
    C=S.kronecker_product(Z,Z+R)+S.kronecker_product(R,Z-R)
    assert S.trace(C)/9==S.Rational(2,9)
    assert S.factor(C.charpoly(z).as_expr()-(z-2)**3*(z+2)**2*(z**2-S.Rational(36,25))*(z**2-S.Rational(164,25)))==0
    res.update(conference=c.tolist(),cells={str(k):str(v) for k,v in hcell.items()},local_control_histogram=dict(sorted(hist.items())),
               conditional_signed_CHSH=str(raw),capacity='2*sqrt(41)/5',all_36_tables=laws)
def swaps():
    # Check literal quotient fiber representatives and product features under bare factor exchange.
    dd=D['decks']; axes=D['projectors']; vv=[]
    for sec in axes['axis_sets']:
        a,b=sec['character']; mat=np.zeros((60,3,2),dtype=np.int64)
        for m,r in enumerate(axes['G60_V4_orbit_representatives']):
            for perm,w in [(range(60),1),(dd['a'],a),(dd['b'],b),(dd['ab'],a*b)]:
                for j in range(3):
                    for k,x in enumerate(sec['unnormalized_axis_vectors'][j][m]):
                        v=100*num(x);assert v.is_Integer;mat[perm[r],j,k]=w*int(v)
        vv.append(mat)
    def features(U,V,rep):
        u,v=rep//60,rep%60
        x=U[u,:,0,None];y=U[u,:,1,None];w=V[v,None,:,0];z=V[v,None,:,1]
        return np.stack([x*w+5*y*z,x*z+y*w],axis=-1)
    checks=[]
    for d,quot in D['quotients'].items():
        reps=A(quot['fibers']);qid=A(quot['qid']);p=qid[(reps[:,0]%60)*60+reps[:,0]//60]
        assert np.array_equal(p[p],np.arange(1800))
        for i,j in itertools.product(range(2),repeat=2):
            f=features(vv[i],vv[j],reps[:,0]); fp=features(vv[i],vv[j],reps[:,1])
            compatible=np.array_equal(f,fp)
            assert compatible==(d=='a' or i==j)
            if compatible:
                f2=features(vv[j],vv[i],reps[:,0]);assert np.array_equal(f[p],f2.transpose(0,2,1,3))
                checks.append([d,i,j,'internal flip' if i==j else 'exchanges ordered sectors'])
    assert len(checks)==8
    res['bare_swap_placements']=checks
def ranks_mod(a,p=101):
    a=np.array(a,dtype=np.int64)%p; r=0
    for j in range(a.shape[1]):
        nz=np.flatnonzero(a[r:,j])
        if not len(nz):continue
        k=r+nz[0];a[[r,k]]=a[[k,r]];a[r]=(a[r]*pow(int(a[r,j]),-1,p))%p
        idx=np.flatnonzero(a[r+1:,j])+r+1
        if len(idx): a[idx]=(a[idx]-a[idx,j,None]*a[r])%p
        r+=1
        if r==a.shape[0]:break
    return r
@lru_cache(None)
def ff(x):
    y=num(x).subs(q5,45); n,d=y.as_numer_denom();return int(n)*pow(int(d),-1,101)%101
def ffm(x):return np.array([[ff(t) for t in row] for row in x],dtype=np.int64)
def maps():
    def get(f):return D['sweep.'+f+'.json']
    act=get('native/replayed_actions'); sg=get('signed_crown/rotation_orientation')['signs']; l=get('signed_crown/lifts_and_Gram')
    for row in l['signed_lifts']:
        m=pm(row['map'],row['signs']);assert np.array_equal(m,A(row['matrix']))
        for i in range(480):
            assert np.array_equal(m@pm(act['phase_actions'][i],sg[i]),pm(act['history_permutations'][i],act['history_signs'][i])@m)
        for v in ('K','Z'):assert np.array_equal(m@A(l['face_'+v]),row['history_'+v+'_sign']*A(act[v+'_history'])@m)
    assert sum(row['history_K_sign']==row['history_Z_sign']==1 for row in l['signed_lifts'])==2
    res['signed_crown']={'native_actors':480,'witnesses_with_both_fixed_signs':2,'supplied_lifts_checked':4}
    ranks={}
    for nm in ['REL047_single_mode_0','REL047_single_mode_1','paired24_unamended_grading','paired24_mode_coupled_grading']:
        d=get('modules/'+nm); m,n=d['target_dimension'],d['source_dimension']
        ps=[(d['source_'+v],d['target_'+v]) for v in ['J','Z']]+[(d['source_actor_generators'][str(g)],d['target_actor_generators'][str(g)]) for g in d['native_generator_indices']]
        # Row-major vec(X): XS - TX. Reducing coefficients at sqrt(5) -> 45 in F_101
        # certifies a lower bound on rank over Q(sqrt(5)) by a nonvanishing minor.
        Ablock=np.vstack([np.kron(np.eye(m,dtype=int),ffm(u).T)-np.kron(ffm(v),np.eye(n,dtype=int)) for u,v in ps])
        r=ranks_mod(Ablock)
        Ts=[M(x) for x in d['Hom_basis']]
        assert r+len(Ts)==m*n
        if Ts:
            assert ranks_mod(A([ffm(x).ravel() for x in d['Hom_basis']]))==len(Ts)
            for T in Ts:
                for u,v in ps: assert exact(T*M(u),M(v)*T)
            # The exact joint column span bounds every linear combination. A saved map attains it.
            maxrank=S.Matrix.hstack(*Ts).rank();w=M(d['rank_witness'])
            assert exact(w,sum((num(c)*T for c,T in zip(d['rank_witness_coefficients'],Ts)),S.zeros(m,n)))
            assert w.rank()==maxrank
        else:maxrank=0
        assert maxrank==d['maximum_rank_attained']
        ranks[nm]={'entries':m*n,'system_rank':r,'hom_dimension':len(Ts),'maximum_map_rank':maxrank}
    res['hom_spaces']=ranks
    two=get('compatibility/two_history_copies');U=M(two['stacked_map']);V=M(two['inverse'])
    coupled=get('modules/paired24_mode_coupled_grading')
    assert exact(U,S.Matrix.vstack(*(M(row) for row in coupled['Hom_basis'])))
    assert exact(U*V,S.eye(24)) and exact(U*M(two['source_density'])*V,S.kronecker_product(S.eye(2)/2,M(two['history_density'])))
    assert exact(V.T*M(two['source_metric'])*V,M(two['target_metric']))
    desc=get('compatibility/current_descent'); t=S.Symbol('t')
    for row in desc['results']:
        op=M(row['transported_24D_operator']);a,b,c,d=op[:12,:12],op[:12,12:],op[12:,:12],op[12:,12:]
        terms=[S.Poly(v,t,extension=q5) for v in ((t*t*b+t*(d-a)-c).applyfunc(S.expand)) if v!=0]
        if terms:
            p=terms[0]
            for v in terms[1:]:p=S.gcd(p,v)
            assert S.expand(p.monic().as_expr()-(t*t-t+(3-q5)/2))==0 and not exact(b,S.zeros(12))
        else:
            assert exact(b,S.zeros(12))
            assert exact(op,S.kronecker_product(S.eye(2),(5*S.eye(12)+q5*M(get('modules/paired24_mode_coupled_grading')['target_J']))/2))
    res['one_real_history']={'frame_shift':'does not descend','oriented_difference':'does not descend','positive_square':'descends on every nonzero real quotient'}
if __name__=='__main__':
    tables();swaps();maps(); print(json.dumps(res,indent=2,default=str,sort_keys=True))
