"""Finite information and intervention constraints. All coordinates are
synthetic bits. No observations of people, no past datasets, no network."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from math import log2

def cuts(k):
    return range(1<<k)
def coords(mask):
    return [j for j in range(mask.bit_length()) if (mask>>j)&1]

def hall(m,masks):
    S=max(cuts(m),key=lambda s:s.bit_count()-sum(bool(s&u) for u in masks))
    deficit=S.bit_count()-sum(bool(S&u) for u in masks)
    return deficit,S

def matched(m,masks):
    # Maximum partial matching by exhaustive independent slot assignments.
    chosen={0}
    for mask in masks:
        chosen.update([s|(1<<i) for s in chosen for i in coords(mask)])
    return max(s.bit_count() for s in chosen)

def span(rows):
    L={0}
    for v in rows:L.update([x^v for x in L])
    return tuple(sorted(L))

def rado(m,spaces):
    k=len(spaces)
    def value(J):
        l=span(v for i in coords(J) for v in spaces[i])
        return k-J.bit_count()+len(l).bit_length()-1
    J=min(cuts(k),key=value)
    return value(J),J

def linear_opt(spaces):
    return max(len(span(v)).bit_length()-1 for v in product(*spaces))

@lru_cache(None)
def fibres(m,space):
    # A slot may compute ANY Boolean of its projected input (not only linear).
    g={}
    for x in cuts(m):
        obs=tuple((x&v).bit_count()%2 for v in space)
        g[obs]=g.get(obs,0)|(1<<x)
    return tuple(g.values())

@lru_cache(None)
def split_masks(m,worlds,space):
    pieces=[g&worlds for g in fibres(m,space) if g&worlds]
    # One can quotient the swap of output labels.
    ans={0}
    for g in pieces[1:]:ans.update([p|g for p in ans])
    return tuple(sorted(ans))

@lru_cache(None)
def oracle(m,worlds,spaces):
    # Exhaustive adaptive minimax. Coordinates can be revisited. A later test
    # may be any nonlinear Boolean function chosen in light of the transcript.
    if not spaces or worlds.bit_count()<=1:return worlds.bit_count()
    lower=(worlds.bit_count()+(1<<len(spaces))-1)>>len(spaces)
    best=worlds.bit_count()
    for a in split_masks(m,worlds,spaces[0]):
        k=max(oracle(m,a,spaces[1:]),oracle(m,worlds^a,spaces[1:]))
        best=min(best,k)
        if best==lower:break
    return best

def test_cuts():
    groups=[];count=0;linear=0
    m=3
    allspaces=sorted({span(v) for k in range(4) for v in combinations(range(1,8),k)})
    assert len(allspaces)==16
    hist=Counter()
    for E in product(allspaces,repeat=3):
        r,J=rado(m,E)
        assert linear_opt(E)==r
        direct=oracle(m,(1<<(1<<m))-1,E)
        assert direct==1<<(m-r)
        hist[str(m-r)]+=1
        linear+=1
    for k in range(5):
        by=Counter()
        for masks in product(cuts(m),repeat=k):
            d,S=hall(m,masks)
            assert matched(m,masks)==m-d
            E=tuple(span(1<<i for i in coords(v)) for v in masks)
            assert rado(m,E)[0]==m-d
            if k<=3:assert oracle(m,(1<<(1<<m))-1,E)==1<<d
            by[str(d)]+=1
            count+=1
        groups.append(dict(k=k,tests=sum(by.values()),byDeficit=dict(by)))
    return dict(coordinateCases=count,coordinateDetails=groups,subspaces=len(allspaces),
                orderedTriples=linear,dimensionDeficit=dict(hist))

def partitions(U):
    if not U:
        yield ()
        return
    x=U[0]
    for pi in partitions(U[1:]):
        yield ((x,),)+pi
        for i in range(len(pi)):yield pi[:i]+((x,)+pi[i],)+pi[i+1:]

def policy_demo():
    # A blinded recorder can only distinguish W. Later probes are chosen
    # from a projection set. An action at a node must work for all its worlds.
    def cost(worlds,tests,goal):
        # Tests: iterable of deterministic label vectors or None if unavailable.
        @lru_cache(None)
        def opt(S):
            overlap=set(goal[S[0]])
            for x in S[1:]:overlap.intersection_update(goal[x])
            if overlap:return 0
            best=99
            for f in tests:
                if any(f[x] is None for x in S):continue
                groups={v:tuple(x for x in S if f[x]==v) for v in set(f[x] for x in S)}
                if len(groups)<2:continue
                best=min(best,1+max(opt(g) for g in groups.values()))
            return best
        return opt(tuple(worlds))
    def colors(W,A,tests,goal,h):
        best=99
        for pi in partitions(tuple(sorted(set(W)))):
            if len(pi)>=best:continue
            possible=True
            for cell in pi:
                for a in set(A):
                    worlds=[i for i,w in enumerate(W) if w in cell and A[i]==a]
                    if worlds and cost(worlds,tests,goal)>h:possible=False;break
                if not possible:break
            if possible:best=len(pi)
        return None if best==99 else (best-1).bit_length()
    unique=[{i} for i in range(4)]
    # first see high bit; querying the low bit needs the corresponding permission
    tests=[(0,0,1,1),(0,1,None,None),(None,None,0,1)]
    assert cost(range(4),tests,unique)==2
    nofirst=cost(range(4),tests[1:],unique)
    assert nofirst==99
    pairwise=[(0,1,None),(None,0,1),(0,None,1)]
    assert cost(range(3),pairwise,unique[:3])==99
    remedy=[{0,1},{1,2},{2,0}]
    remedies=[colors([0,1,2],[0]*3,[],remedy,h) for h in (0,1)]
    assert remedies==[1,1]
    tests_by_budget={}
    for key,W in {'omniscient':(0,1,2,3),'onlyFirst':(0,0,1,1),'onlyLast':(0,1,0,1),'blind':(0,0,0,0)}.items():
        tests_by_budget[key]=[colors(W,[0]*4,tests,unique,h) for h in range(3)]
    assert tests_by_budget=={'omniscient':[2,1,0],'onlyFirst':[None,1,0],'onlyLast':[None,1,0],'blind':[None,None,0]}
    return dict(worstBitsForMaxProbes012=tests_by_budget,adaptiveDepth=2,allPairsButNoCommonStart=True,
                pairwiseRemediesButNeedBits=remedies[0],impossibleValue='null')

def stages():
    # U unread | L lost | N newly measurable stable | F never generated and irreproducible.
    u,l,n=3,2,2
    assets=u+l+n
    rows=[]
    for b in range(7):
        for h in range(7):
            tables=[(1<<(u+l))-1]*b+[((1<<u)-1)|(((1<<n)-1)<<(u+l))]*h
            deficit,cut=hall(assets,tables)
            assert deficit==max(0,l-b,n-h,assets-b-h)
            rows.append(dict(b=b,h=h,unresolved=deficit,oneWorstSubset=coords(cut)))
    return dict(u=u,l=l,n=n,frontier=rows,
        example=dict(slots=[[0,1],[0,1],[0,1]],unmatched=hall(3,[3,3,3])[0]),
        provenance=dict(current='X xor Y',hiddenPairs=[[0,1],[1,0]],afterResetX=[1,0],
                        effectOfToggleX=[-1,-1],rankOfTwoCopies=rado(2,((0,3),(0,3)))[0],
                        rankWithY=rado(2,((0,3),(0,2)))[0]))
def audit():
    return dict(rank=test_cuts(),decision=policy_demo(),stages=stages())
if __name__=='__main__':print(audit()['rank'])
