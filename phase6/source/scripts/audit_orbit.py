"""Independent finite enumeration for U2-U5, Dp2-Dp4 and small activation layouts.
Point numbers are 0-based. No random sampling.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, factorial, perm
import json
if not __debug__:
    raise SystemExit("enable assertions")


def second():
    # Exact probability of all draws forming a two-sided permutation.
    out=[]
    for n,a,k in [(2,1,2),(2,0,2),(3,2,2),(3,1,2),(2,1,3),(3,3,2)]:
        pairs=list(product(range(n),repeat=2))
        p=F(factorial(n),n**n)**2
        t=n-a
        indices=list(product(range(k),repeat=t))
        maps=[tuple(range(a))+tuple(a+i*k+j for i,j in enumerate(row)) for row in indices]
        e=e2=0
        hist=Counter()
        for flat in product(pairs,repeat=a+t*k):
            hits=sum(len({flat[i][0] for i in ix})==n and len({flat[i][1] for i in ix})==n
                     for ix in maps)
            hist[hits]+=1
            e+=hits
            e2+=hits**2
        den=len(pairs)**(a+t*k)
        assert sum(hist.values())==den
        assert F(e,den*k**t)==p
        exact=F(e2,den*k**(2*t))/(p**2)
        formula=sum(F(comb(t,x)*(k-1)**(t-x),k**t)*F(n**(a+x),perm(n,a+x))**2
                    for x in range(t+1))
        assert exact==formula
        out.append(dict(n=n,a=a,k=k,layouts=den,weighted_second=str(exact),
                        matching_histogram=sorted(hist.items())))
    # Nonselected pairs really have two independent coordinates on conditioning.
    for n in (2,3):
        unselected=Counter()
        for p in permutations(range(n)):
            for q in permutations(range(n)):
                for i,j in product(range(n),repeat=2):
                    unselected[i,j]+=1
        assert set(unselected.values())=={factorial(n)**2}
    return out


def closure(edges):
    s={0}
    while True:
        new=s|{z for x,y,z in edges if x in s and y in s}
        if new==s:
            return s
        s=new


def minterms(n):
    universe=[(x,y,z) for x in range(n-1) for y in range(n-1)
              for z in range(1,n) if z not in (x,y)]
    fs=[]
    for k in range(1,n):
        for e in combinations(universe,k):
            es=frozenset(e)
            if n-1 in closure(es) and all(n-1 not in closure(es-{r}) for r in es):
                fs.append((es,closure(es)))
    stats=Counter()
    for es,s in fs:
        for fs2,t in fs:
            if es==fs2:
                continue
            extra=fs2-es
            flags=[(x in s and y in s,z in s) for x,y,z in extra]
            assert any(u for u,v in flags) and any(not u or v for u,v in flags)
            if not any(u and not v for u,v in flags):
                assert t<=s and all(u and v for u,v in flags)
                stats['no_escaping']+=1
            if all(u for u,v in flags):
                stats['no_exterior_parent']+=1
            if all(not v or not u for u,v in flags):
                stats['no_interior_rule']+=1
            stats['different_ordered_pairs']+=1
    return dict(minimal=len(fs),pairs=dict(stats))


def merge(leaves,make,edges):
    # An ordered conjunction tree, not needed for enumerating label permutations.
    while len(leaves)>1:
        res=[]
        for i in range(0,len(leaves),2):
            if i+1==len(leaves):
                res.append(leaves[i])
            else:
                z=make()
                edges.add((leaves[i],leaves[i+1],z))
                res.append(z)
        leaves=res
    return leaves[0]


def code(es,z):
    # Canonical code by walking backwards in the unique ordered production DAG.
    producers={k:(i,j) for i,j,k in es}
    assert len(producers)==len(es)
    names={0:0}
    listing=[]
    def visit(x):
        if x in names:
            return names[x]
        u,v=producers[x]
        p,q=visit(u),visit(v)
        names[x]=len(names)
        listing.append((p,q,names[x]))
        return names[x]
    visit(z)
    assert len(listing)==len(es)
    return tuple(listing)


def minimal_layout():
    # One directed edge on two binary labels. Five real data leaves, a filler.
    n=6
    src=set((0,0,i) for i in range(1,2*n+1))
    codes=Counter()
    true_sets=set()
    work=0
    for b,c in product(range(2),repeat=2):
        # Left permutation exhaustive, relative right permutation exhaustive separately.
        for pi in permutations(range(n)):
            q=pi[2:]+pi[:2]
            for r in (q, tuple(range(n)),pi[::-1]):
                it=iter(range(25,1000))
                make=lambda:next(it)
                e=set(src)
                ids=(13+b,15+b,17+c,19+c,21+2*b+c,make())
                for i,z in enumerate(ids):
                    e.add((1+pi[i],1+n+r[i],z))
                a0,t0,a1,t1,s,dummy=ids
                p,z1,r0,r1=make(),make(),make(),make()
                e.update([(a0,s,p),(p,a1,z1),(a0,t0,r0),(z1,t1,r1)])
                target=merge([r0,r1,dummy],make,e)
                assert target in closure(e)
                assert all(target not in closure(e-{x}) for x in e)
                codes[code(e,target)]+=1
                true_sets.add(tuple(sorted((a0,t0,a1,t1,s))))
                work+=len(e)
    assert len(codes)==1 and len(true_sets)==4
    return dict(examples=sum(codes.values()),codes=len(codes),single_deletions=work)


def escape():
    # Direct implementation of the symmetric Dp2 two-vertex template.
    P,Q=range(1,4),range(4,7)
    data=list(range(7,15))  # A0, A1, edge, domain 2
    fixed={(0,0,i) for i in [*P,*Q]}
    fixed|={(7+i,7+i,15+i) for i in range(2)}
    fixed|={(15+i,11+2*i+j,17+j) for i,j in product(range(2),repeat=2)}
    fixed|={(9+j,17+j,19+j) for j in range(2)}
    fixed|={(15+i,15+i,21) for i in range(2)}
    fixed|={(19+i,19+i,22) for i in range(2)}
    fixed.add((21,22,23))
    def ok(mask):
        return any(mask[i] and mask[2+j] and mask[4+2*i+j]
                   for i,j in product(range(2),repeat=2))
    tests=0
    for mask in product([0,1],repeat=8):
        e=fixed|{(1,4,v) for v,x in zip(data,mask) if x}
        s=closure(e)
        assert all((v in s)==bool(x) for v,x in zip(data,mask))
        assert (23 in s)==ok(mask)
        full=closure(e|{(23,23,v) for v in range(24)})
        assert (23 in full)==ok(mask)
        if ok(mask):
            assert len(full)==24
        tests+=1
    orbits=Counter()
    for i,j in product(range(2),repeat=2):
        for p in permutations(P):
            for q in permutations(Q):
                es=fixed|set(zip(p,q,(7+i,9+j,11+2*i+j)))
                s=closure(es)
                assert len(s)==16 and 23 in s
                assert all((a in s and b in s and c not in s) for a,b,c in
                           product(P,Q,set(data)-s))
                f=dict(enumerate(range(24)))
                for t in range(3):
                    f[p[t]]=t+1
                    f[q[t]]=t+4
                for x in (7,15):
                    for u in range(2):
                        f[x+u]=x+(u^i)
                for x in (9,17,19):
                    for v in range(2):
                        f[x+v]=x+(v^j)
                for u,v in product(range(2),repeat=2):
                    f[11+2*u+v]=11+2*(u^i)+(v^j)
                assert len(set(f.values()))==24
                orbits[frozenset((f[a],f[b],f[c]) for a,b,c in es)]+=1
    assert len(orbits)==1
    return dict(all_masks=tests,examples=sum(orbits.values()),orbits=len(orbits))


if __name__=='__main__':
    print(json.dumps(dict(second=second(),extremes={n:minterms(n) for n in (2,3,4,5)},
                          orbit=minimal_layout(),escape=escape()),indent=2,sort_keys=True))
