"""Exact small checks for Mk2 and Mk3. No input or random source required."""
from itertools import product
from collections import Counter
import json

def dags(n):
    return product(*(range(1<<i) for i in range(n)))

def subs(m):
    u=m
    while True:
        yield u
        if not u: break
        u=(u-1)&m

def max_out(P,U):
    return max(sum((p&A)!=0 and (U^A)>>i&1 for i,p in enumerate(P)) for A in subs(U))

def rank(a,p):
    pivots={}
    for z in a:
        for i in range(len(z)):
            if not z[i]: continue
            if i not in pivots:
                v=pow(z[i],-1,p)
                pivots[i]=[(x*v)%p for x in z]
                break
            z=[(x-z[i]*y)%p for x,y in zip(z,pivots[i])]
    return len(pivots)

def test_space():
    result=Counter()
    for n in range(1,5):
        cube=range(1<<n)
        for P in dags(n):
            result['DAGs']+=1
            K=[max_out(P,U) for U in cube]
            # Normalize x to all-zero. Each distinct input to the residual truth tables
            # is indexed by (gate, subset of its active predecessors).
            if P==(0,1,2):
                assert K[7]==1
            addr={(i,u):j for j,(i,u) in enumerate((i,u) for i,p in enumerate(P)
                                                     for u in subs(p) if u)}
            events=[[(i,addr[i,z&p]) for i,p in enumerate(P) if z&p] for z in cube]
            tested=set()
            for d in range(1<<len(addr)):
                result['normalized_tables']+=1
                faults=[sum(((z>>i)^(d>>k))&1 for i,k in a) for z,a in enumerate(events)]
                if P==(0,1,2) and d==(1<<addr[1,1]):
                    assert max(faults)==1
                    result['chain_all_eight']+=1
                for r in range(max(K)+1):
                    Z=tuple(z for z in cube if faults[z]<=r)
                    result['cases_with_budget']+=1
                    if (r,Z) in tested: continue
                    tested.add((r,Z))
                    allowed=[u for u in cube if K[u]<=r]
                    assert len(Z)<=len(allowed)
                    for p in (2,3):
                        # Row for a point. Column for a surviving monomial.
                        mat=[[int(z&u==u) for u in allowed] for z in Z]
                        assert rank(mat,p)==len(Z)
                        result['rank_tests']+=1
            for r in range(max(K)+1):
                for u in cube:
                    assert all(K[v]<=K[u] for v in subs(u))
    return dict(result)

def test_joint():
    c=Counter()
    for n in range(1,4):
        for P in dags(n):
            block=[list(subs(m)) for m in P]
            off=[sum(map(len,block[:i])) for i in range(n)]
            loc=[{a:off[i]+j for j,a in enumerate(t)} for i,t in enumerate(block)]
            cube=range(1<<sum(map(len,block)))
            def row(D):
                x=0
                pi=0
                real=0
                for i,p in enumerate(P):
                    j=loc[i][x&p]
                    x|=((D>>j)&1)<<i
                    real|=1<<j
                    pi|=(((D>>off[i])&((1<<len(block[i]))-1)).bit_count()%2)<<i
                return x,pi,real
            rows=[row(D) for D in cube]
            I=[u for u in range(1<<n) if max_out(P,u)==0]
            for D,(x,a,X) in enumerate(rows):
                cols=[]
                used=set()
                for E,(y,b,Y) in enumerate(rows):
                    c['pairs_examined']+=1
                    if (D^E)&~(X&Y): continue
                    c['compatible']+=1
                    F=a^b
                    assert F in I and F not in used
                    used.add(F)
                    assert E==D^sum(1<<loc[i][x&p] for i,p in enumerate(P) if F>>i&1)
                    cols.append(b)
                    if (x^y)>>(n-1)&1: c['opposite_output']+=1
                for prime in (2,3):
                    assert rank([[int(b&u==u) for u in I] for b in cols],prime)==len(cols)
                    c['row_basis_checks']+=1
    return dict(c)

if __name__=='__main__':
    print(json.dumps(dict(one_side=test_space(),common_actual=test_joint()),indent=2,sort_keys=True))
