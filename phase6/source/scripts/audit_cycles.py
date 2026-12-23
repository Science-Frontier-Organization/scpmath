"""Check the graph expansions independently of the asymptotic arguments."""
import json, runpy
from functools import lru_cache
from math import prod,comb,factorial
from itertools import combinations,permutations,product
from pathlib import Path
from collections import Counter, defaultdict
from random import Random
chains=runpy.run_path(str(Path(__file__).with_name('chain_terms.py')))

def parts(V):
    v=tuple(sorted(V))
    for k in range(len(v)+1):
        for xs in combinations(v,k):yield frozenset(xs)

def reach(E,S):
    S=set(S)
    while True:
        A={j for i,j in E if i in S}
        if A<=S:return S
        S.update(A)

def comps(V,E):
    R={i:reach(E,{i}) for i in V}
    return {frozenset(j for j in V if i in R[j] and j in R[i]) for i in V}

def cr(V,E):
    if len(V)<2:return 0
    W=comps(V,E)
    if len(W)>1:
        return max(cr(U,{(i,j) for i,j in E if i in U and j in U}) for U in W)
    return 1+min(cr(V-{i},{(a,b) for a,b in E if i not in (a,b)}) for i in V)

@lru_cache(None)
def U(m,h,j=1):
    if h==0 or m==0:return (2*j+1)**m
    return (j+1)*U(m-1,h-1,j)+j*U(m-1,h-1,j+1)

def arcs(m):
    return tuple((i,j) for i in range(m+1) for j in range(1,m+2) if i!=j)

def directed_check():
    table={}
    for m in range(5):
        V=set(range(1,m+1))
        edges=arcs(m)
        inner=tuple((i,j) for i,j in edges if i and j<=m)
        ext=frozenset(edges)-set(inner)
        terms=chains['coefficients'](m+2,edges)
        assert len(terms)==U(m,m)
        fb=[frozenset(range(1,b+1)) for b in range(m+1)]
        # Project the full coefficients onto all internal graph shapes.
        masks=[(sum(1<<edges.index(e) for e in t),c) for t,c in terms.items()]
        hist=Counter()
        maxima=Counter()
        for E in parts(inner):
            bound=cr(V,E)
            e_bits=sum(1<<edges.index(e) for e in E|ext)
            c=Counter()
            for F,sign in masks:c[e_bits&F]+=sign
            size=sum(bool(z) for z in c.values())
            assert size<=U(m,bound)
            assert size<=prod(U(len(B),len(B)) for B in comps(V,E))
            for h,F in enumerate(fb):
                if all((i,j) in E for i,j in inner if i in F or j in F) and all(i in F or j in F for i,j in E):
                    assert size==U(m,h)
            for h in range(bound,m+1):maxima[h]=max(maxima[h],size)
            hist[bound]+=1
        assert all(maxima[h]==U(m,h) for h in range(m+1))
        table[m]=dict(skeletons=sum(hist.values()),maxima=[maxima[h] for h in range(m+1)])
    return table

def mobius():
    tested=0
    for m in range(4):
        E=arcs(m)
        terms=chains['coefficients'](m+2,E)
        vals=[int(m+1 not in reach([e for i,e in enumerate(E) if not (bits>>i)&1],{0}))
              for bits in range(1<<len(E))]
        for i in range(len(E)):
            for b in range(len(vals)):
                if b>>i&1:vals[b]-=vals[b^(1<<i)]
        expected={sum(1<<E.index(e) for e in t):v for t,v in terms.items()}
        assert expected=={b:v for b,v in enumerate(vals) if v}
        tested+=len(vals)
    return tested

def triangles():
    results=[]
    for m in range(1,7):
        E=arcs(m)
        terms=chains['coefficients'](m+2,E)
        # Map absence monomials to positions in the two blades of the minor.
        def codes(t):
            return (tuple(e for e in t if e[0]<e[1]),tuple(e for e in t if e[1]<e[0]))
        row={};col={}
        for i,x in enumerate(permutations(range(1,m+1))):
            p=(0,)+x+(m+1,)
            t=tuple((a,b) for a,b in E if p.index(a)<p.index(b))
            r,c=codes(t)
            row[r]=col[c]=(len(c),x)
        assert len(row)==len(col)==factorial(m)
        diagonal=off=0
        for t,co in terms.items():
            r,c=codes(t)
            if r in row and c in col:
                if row[r]==col[c]:
                    diagonal+=1
                    assert abs(co)==1
                else:
                    assert row[r][0]>col[c][0]
                    off+=1
        assert diagonal==factorial(m)
        results.append(dict(m=m,diagonal=diagonal,off=off,terms=len(terms)))
    return results

def determinant(M):
    if len(M)==0:return 1
    return sum((-1)**j*x*determinant([a[:j]+a[j+1:] for a in M[1:]])
               for j,x in enumerate(M[0]) if x)

def tree(T):
    H=sorted(T)
    return determinant([[int(i==j)*len(T[i])-T[i].count(j) for j in H] for i in H])

def semantic(g):
    m=3
    V=set(range(1,m+1))
    count=Counter()
    for E in parts(arcs(m)):
        S=reach(E,{0})
        reject=int(m+1 not in S)
        h=max([len(C) for C in comps(S,E)]+[1])
        cyclic=set().union(*(C for C in comps(S,E) if len(C)>1))
        c=sum(len([u for u,v in E if v==i and u in S])>1 for i in cyclic)
        if reject:count['negative']+=1
        p={1:3,2:17,3:223,4:4099}[h]
        # For positive inputs t is in reach but no closed H is ever used.
        total=small=one=0
        left=set();right=set()
        for e in sorted(E):
            mask=g.randrange(1,4)
            if mask&1:left.add(e)
            if mask&2:right.add(e)
        for H in parts(V):
            R=H|{0}
            if any(i in R and j not in R for i,j in E):continue
            count['closed']+=1
            A={v:sorted(u for u in R if (u,v) in left) for v in H}
            B={v:sorted(u for u in R if (u,v) in right) for v in H}
            L={v:A[v]+B[v] for v in H}
            main={v:L[v][:1] for v in H}
            one+=tree(main)
            small+=int(tree({v:A[v][:h]+B[v][:h] for v in H})%p!=0)
            G={}
            for J in parts(H):
                raw={(u,v) for v in H for u in (L[v] if v in J else main[v])}
                G[J]=int(reach(raw,{0})==R)
                assert G[J]==int(tree({v:(L[v] if v in J else main[v]) for v in H})>0)
                count['releases']+=1
            for J in parts(H):
                term=sum((-1)**(len(J)-len(B0))*G[B0] for B0 in parts(J))
                if len(J)<=c:total+=term
                else:assert term==0
        if h==1:assert one==reject
        if one!=reject:count['priority_failure']+=1
        assert total==small==reject
        count['assignments']+=1
    return dict(count)

if __name__=='__main__':
    seed=202612222213
    print(json.dumps(dict(seed=seed,skeletons=directed_check(),mobius_entries=mobius(),
                         minors=triangles(),semantic=semantic(Random(seed))),sort_keys=True,indent=2))
