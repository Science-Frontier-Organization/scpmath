"""Independent finite checks of the uniform prime-implicant analysis. Deterministic."""
import sys,json
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations,permutations
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit_linear import parts,odd
if not __debug__:
    raise SystemExit("assertions required")


def uedge(a,b):
    return (a,b) if a<b else (b,a)


def parity_inputs(m,bip):
    n=m//2
    # Delete tree leaves and force the last edge at each leaf by the parity equation.
    if bip:
        edges=list(product(range(n),range(n,m)))
        tree=[(v,n) for v in range(1,n)]+[(v,0) for v in range(n+1,m)]+[(n,0)]
    else:
        edges=list(combinations(range(m),2))
        tree=[(v,0) for v in range(1,m)]
    rest=sorted(set(edges)-{uedge(a,b) for a,b in tree})
    for k in range(min(m,len(rest)+1)):
        for bits in combinations(rest,k):
            E=set(bits)
            parity=[0]*m
            for a,b in bits:
                parity[a]^=1
                parity[b]^=1
            for a,b in tree:
                if not parity[a]:
                    E.add(uedge(a,b))
                    parity[b]^=1
            assert parity[0]
            if len(E)>m-1:
                continue
            cc=parts(m,E)
            if len(E)==m-len(cc):
                yield frozenset(E),cc


def check_orbit(E,v,C):
    adj = {u:sorted(b if a==u else a for a,b in E if a==u or b==u) for u in C}
    first=v,adj[v][0]
    arc=first
    seen=set()
    while arc not in seen:
        seen.add(arc)
        a,b=arc
        row=adj[b]
        arc=b,row[(row.index(a)+1)%len(row)]
    assert arc==first
    assert {a for a,b in seen}==C
    assert seen=={(a,b) for a in C for b in adj[a]}


def audit_graphs(m,bip):
    n=m//2
    forests=dict(parity_inputs(m,bip))
    if m<=6 or (m==8 and bip):
        avail=list(product(range(n),range(n,m))) if bip else list(combinations(range(m),2))
        exact=set()
        for k in range(n,m):
            for G in combinations(avail,k):
                if odd(m,G) and all(not odd(m,G[:i]+G[i+1:]) for i in range(k)):
                    exact.add(frozenset(G))
        assert set(forests)==exact
    forward=Counter()
    total=Counter()
    counts=Counter()
    moments=Counter()
    checks=0
    orbits=0
    for G,components in forests.items():
        comps=sorted(components,key=len,reverse=True)
        sz=[len(c) for c in comps]
        counts[len(comps)]+=1
        rest=[m-sum(sz[:j]) for j in range(1,7)]
        p=1
        for j,x in enumerate(rest,1):
            p*=x
            moments[j]+=p
        deg=Counter(x for e in G for x in e)
        assert all(deg[v]%2==1 for v in range(m))
        for C in comps:
            if len(C)>2 or m<=6:
                check_orbit(G,min(C),C)
                orbits+=1
        owner={v:i for i,C in enumerate(comps) for v in C}
        outgoing=F()
        for u,v in G:
            i=owner[u]
            if bip:
                assert u<n<=v
                choices=((x,y) for x in range(n,m) for y in range(n) if len({i,owner[x],owner[y]})==3)
                for x,y in choices:
                    new=(G-{(u,v)})|{(u,x),(y,x),(y,v)}
                    assert new in forests and len(forests[new])+2==len(comps)
                    wt=F(1,(deg[x]+2)*(deg[y]+2))
                    outgoing+=wt
                    forward[new]+=wt
                    checks+=1
            else:
                for w in range(m):
                    if owner[w]==i:
                        continue
                    new=(G-{(u,v)})|{uedge(u,w),uedge(v,w)}
                    assert new in forests and len(forests[new])+1==len(comps)
                    wt=F(1,deg[w]+2)
                    outgoing+=wt
                    forward[new]+=wt
                    checks+=1
        if bip:
            assert outgoing>=F(m*rest[0]*rest[1],512)
        else:
            assert outgoing>=F(m*rest[0],8)
        total['r1rk']+=rest[0]*rest[1]
    assert max(forward.values(),default=0)<=m
    for k,p in moments.items():
        if k%2 and bip: continue
        assert p<=len(forests)*(512**(k//2) if bip else 8**k)
    return dict(m=m,bipartite=bip,forests=len(forests),by_components=dict(counts),
                mean_r1r2=str(F(total['r1rk'],len(forests))),rotation_orbits=orbits,
                weighted_mergers=checks,max_incoming=str(max(forward.values(),default=0)))


def toeplitz():
    # Exact uniformity check for every nonzero input difference, many shapes.
    checks=0
    for w in range(1,7):
        for j in range(1,5):
            for x in range(1,1<<w):
                count=Counter()
                for mat in range(1<<(w+j-1)):
                    val=tuple(((mat>>r)&x).bit_count()%2 for r in range(j))
                    count[val]+=1
                assert len(count)==1<<j and set(count.values())=={1<<(w-1)}
                checks+=1
    return checks


if __name__=='__main__':
    print(json.dumps(dict(sample='exhaustive, deterministic',
          forests=[audit_graphs(m,bip) for bip in (True,False)
                   for m in ((2,4,6,8,10) if bip else (2,4,6,8))],
          toeplitz_differences=toeplitz()),indent=2,sort_keys=True))
