"""Finite tests of the C6 ordered-type reduction. See 06b_type_levels.md.
Pure Python. Checks an explicit two-level heterogeneous family, not every DFA.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
from graphs import graph, color

DUAL=str.maketrans("12","21")
def all_types(k):
    def rec(i,j):
        if not (i or j):
            yield ''
        for a,h,l in (('1',1,0),('2',0,1),('3',1,1)):
            if i>=h and j>=l:
                for t in rec(i-h,j-l):yield a+t
    yield from rec(k,k)

def factors(t):
    i=j=0
    for k,c in enumerate(t,1):
        j+=(c=='1')-(c=='2')
        if j==0:yield t[i:k];i=k
    assert i==len(t)

def blocks(t):
    if t=='3':return ['3']
    if t[0]=='2':return [s.translate(DUAL) for s in blocks(t.translate(DUAL))]
    i=len(t)-len(t.lstrip('1'))
    assert 0<i<len(t)
    ans=[t[:i]]
    while i<len(t):
        j=i;d=sum(c!='2' for c in ans[-1])
        while j<len(t) and (d or t[j]=='1'):
            d-=t[j]!='1';j+=1
        assert not d and i<j
        ans.append(t[i:j]);i=j
    assert set(ans[-1])=={'2'}
    return ans

def level(t):
    return max(len(blocks(s)) for s in factors(t))-1
def order(x,y):
    a=set(x);b=set(y)
    return ''.join('3' if i in a&b else ('1' if i in a else '2') for i in sorted(a|b))

def check_types(k):
    cnt=Counter()
    for t in all_types(k):
        j=level(t);cnt[j]+=1
        assert j==level(t.translate(DUAL)) and 0<=j<=k
        if not j:assert t=='3'*k
        if j==1:
            # concatenate t's independent shared points and growing or
            # decreasing disjoint intervals. All pairs realize this type.
            v=[[] for _ in range(8)];pos=0
            for s in factors(t):
                if s=='3':
                    for row in v:row.append(pos)
                    pos+=1
                else:
                    m=s.count('1')
                    assert s in ('1'*m+'2'*m,'2'*m+'1'*m)
                    for row in (v if s[0]=='1' else v[::-1]):
                        row.extend(range(pos,pos+m));pos+=m
            assert all(order(x,y)==t for x,y in combinations(v,2))
    assert level('1'+'3'*(k-1)+'2')==k
    assert sum(cnt.values())==sum(comb(k,i)*comb(k+i,i) for i in range(k+1))
    return dict(sorted(cnt.items()))

def reps(G):
    return [j for j,S in enumerate(G)
            if not any(S<T or (S==T and i<j) for i,T in enumerate(G))]
def domination():
    cnt=0;drops=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for i in range(2**len(pairs)):
            G=[set() for _ in range(n)]
            for k,(x,y) in enumerate(pairs):
                if i>>k&1:G[x].add(y);G[y].add(x)
            R=reps(G)
            p=[next(u for u in R if S<=G[u]) for S in G]
            assert all(p[y] in G[p[x]] for x,y in pairs if x in G[y])
            drops+=len(R)<n
            cnt+=1
    ex=[]
    for n in range(2,16):
        rows=[{q:c for q in range(n) if (q!=i)==c} for i in range(n) for c in range(2)]
        G=graph(rows);assert color(G,2) and color(G,1) is None
        coarse=graph([rows[2*i]|rows[2*i+1] for i in range(n)])
        assert all(len(S)==n-1 for S in coarse)
        ex.append([n,2,n])
    return dict(graphs=cnt,smaller=drops,mergingCompatible=ex)

# Heterogeneous trees. High nodes have a left fragment, a nonempty
# sequence of full bins of P children, and a right fragment. We use a
# single offset at both levels. An unoccupied child contributes e.
P=5
L=3
R=2
def make(rounds,rng=None):
    # Child capacity is one of A,B; each inner bin type either 0,1.
    # Nonuniform physical bin counts, same sets of available types.
    def order_list(t,types):
        z=list(types)*t
        if rng:
            z+=rng.choices(types,k=rng.randrange(5));rng.shuffle(z)
        return z
    outer=order_list(rounds,'ab')
    child=[];ranks={};i=0
    for j,label in enumerate(outer):
        ranks[(j,)]=i;i+=1
        for off in range(P):
            ty=('A' if (off+(label=='a'))%2 else 'B')
            inner=order_list(rounds,(0,1))
            child.append((ty,inner))
            for h in range(len(inner)):
                ranks[j,off,h]=i;i+=1
    return outer,child,ranks

def place(host,slots):
    # Two variable parent bins, one independent child bin in each.
    # Both parent bins have type a, the child bins type 1.
    outer,child,r=host
    marks=set();ids=[]
    for j,h in (slots[:2],slots[2:]):
        assert outer[j]=='a'
        assert child[j*P+2][1][h]==1
        marks.add((j,2,h,3))
        ids.extend((r[j,],r[j,2,h]))
    assert ids==sorted(set(ids))
    return marks,tuple(ids)

def canonical(host,x):
    # In an expanded host, number the roles by round. Within a round
    # type a precedes type b, and 0 precedes 1.
    return place(host,(2*x[0],2*x[1]+1,2*x[2],2*x[3]+1))[0]
def collapse(items):
    out=[]
    for a in items:
        if a!='e' or not out or out[-1]!='e':out.append(a)
    return tuple(out)
def paired(host,x,y):
    # Evaluate in the free product with one idempotent per level.
    o,child,_=host
    pc={j*P+off for j,off,_,_ in x|y}
    def evaluate(i):
        if i not in pc:return 'e'
        ty,bins=child[i];j,off=divmod(i,P)
        live={(h,t) for a,b,h,t in x|y if (a,b)==(j,off)}
        row=['e']*L
        for h,label in enumerate(bins):
            for t in range(P):
                m=(j,off,h,t)
                row.append((label,t,m in x,m in y) if (h,t) in live else 'e')
        return (o[j],ty,collapse(row+['e']*R))
    return collapse(['e']*L+[evaluate(i) for i in range(len(child))]+['e']*R)

def pump():
    rng=Random(20261220);cnt=0;types=set();same_outer=0
    H={t:make(t) for t in (8,13,25)}
    for _ in range(10):
        h=make(4,rng)
        def vertex():
            slots=[]
            for j in sorted(rng.sample([i for i,c in enumerate(h[0]) if c=='a'],2)):
                hi=h[1][j*P+2][1]
                slots.extend((j,rng.choice([i for i,c in enumerate(hi) if c==1])))
            return place(h,slots)
        for _ in range(100):
            x,I=vertex();y,J=vertex()
            if {a[0] for a in x}&{a[0] for a in y}:same_outer+=1
            t=order(I,J);types.add(t);target=paired(h,x,y)
            for n,K in H.items():
                p=sorted(rng.sample(range(n),len(t)))
                X=tuple(a for a,c in zip(p,t) if c!='2')
                Y=tuple(a for a,c in zip(p,t) if c!='1')
                u=canonical(K,X);v=canonical(K,Y)
                assert paired(K,u,v)==target;cnt+=1
    return dict(comparisons=cnt,orderTypes=len(types),overlapPairs=same_outer)
def audit():
    assert blocks('1121112121212222')==['11','211121','212122','22']
    assert blocks('131122311222')==['1','311','22311','222']
    return dict(byWidth={k:check_types(k) for k in range(1,7)},
                domination=domination(),twoLevel=pump())
if __name__=='__main__':print(audit())
