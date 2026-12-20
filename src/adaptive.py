"""E5. Public-state, fixed hidden world controlled evidence.
Moves[q][a] consists of (next_public_state, weights_by_hidden_world).
The outcome number itself is observed as well. All weights use denominator D.
Accept[q] lists the worlds accepting each terminal answer as a bit mask.
"""
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,log,ceil
from random import Random

@dataclass
class Model:
    m:int
    D:int
    moves:list
    accept:list
    def __post_init__(self):
        self.n=len(self.moves)
        assert len(self.accept)==self.n
        for choices in self.moves:
            for a in choices:
                assert all(len(p)==self.m and min(p)>=0 and 0<=u<self.n for u,p in a)
                assert all(sum(p[i] for u,p in a)==self.D for i in range(self.m))
        self.bits=[1<<i for i in range(self.m)]
        self.masks=sorted(range(1,1<<self.m),key=int.bit_count)
        self.all=set(range(self.n))
    def analyze(self,mode='limit'):
        good={0:self.all};witness={}
        for T in self.masks:
            base={q for q in self.all if any(A&T==T for A in self.accept[q])}
            def safe(S,q):
                for ai,a in enumerate(self.moves[q]):
                    diff=False;possible=True;common=set()
                    for u,p in a:
                        P=[p[i] for i,b in enumerate(self.bits) if T&b]
                        B=sum(b for i,b in enumerate(self.bits) if T&b and p[i])
                        if not B:continue
                        if u not in (S if B==T else good[B]):
                            possible=False;break
                        diff|=max(P)>min(P)
                        if B==T:common.add(u)
                    if possible:yield ai,diff,common
            if mode=='finite':
                S=set(base)
                while True:
                    z=S|{q for q in self.all-S if next(safe(S,q),None) is not None}
                    if S==z:break
                    S=z
            else:
                assert mode=='limit'
                S=set.intersection(self.all,*(good[T^b] for b in self.bits if T&b))
                while True:
                    reachable=set(base);policy={}
                    while True:
                        added=set()
                        for q in S-reachable:
                            for a,diff,Y in safe(S,q):
                                if diff or Y&reachable:
                                    added.add(q);policy[q]=a;break
                        if not added:break
                        reachable|=added
                    if reachable==S:break
                    S=reachable
                witness[T]=policy
            good[T]=S
        return good,witness
    def archive(self,q=0):
        out={}
        for key in ('finite','limit'):
            val,pi=self.analyze(key)
            ok={T for T,S in val.items() if q in S}
            # Minimum number of colors, with a decoder for the entire color.
            @lru_cache(None)
            def chi(S):
                if S in ok:return (S,) if S else ()
                groups=[(t,)+chi(S^t) for t in sorted(ok) if t and t&S==t and t&(S&-S)]
                return min(groups,key=len) if groups else tuple([0]*(1<<self.m))
            v=chi((1<<self.m)-1)
            out[key]=dict(allowed=sorted(ok-{0}),partition=None if 0 in v else v,
                       bits=(len(v)-1).bit_length() if not (0 in v) else None)
        return out

def bayes(m,steps):
    """Exact uniform-prior error; no recursion from the qualitative test."""
    D=m.D
    @lru_cache(None)
    def val(q,w,h):
        stop=sum(w)-max([sum(x for x,b in zip(w,m.bits) if b&S) for S in m.accept[q]]+[0])
        cost=stop*D**h
        if not cost or not h:return cost
        for a in m.moves[q]:
            s=0
            for u,p in a:
                v=tuple(x*y for x,y in zip(w,p));g=gcd(*v)
                if g:s+=g*val(u,tuple(x//g for x in v),h-1)
            cost=min(cost,s)
        return cost
    return [F(val(0,(1,)*m.m,h),m.m*D**h) for h in range(steps+1)]

def coins():
    s=[1,2,4]
    # Only a horizon-indexed policy can identify all three: coin first,
    # one irreversible measurement for worlds 0 vs 1 last.
    x=Model(3,4,[
        [[(0,(2,2,3)),(0,(2,2,1))],[(1,(4,0,0)),(1,(0,4,4))]],[]],[s,s])
    # Each pair separable, three together impossible.
    b=[[(1,tuple(1*(i==j) for i in range(3))),(1,tuple(1*(i!=j) for i in range(3)))]
       for j in range(3)]
    y=Model(3,1,[b,[]],[s,s])
    # Only parity has noisy observations; a second bit needs storage.
    z=Model(4,4,[[[(0,(1,3,1,3)),(0,(3,1,3,1))]]],[[1,2,4,8]])
    # One free output unless uncertain; adverse outcome closes the port.
    u=Model(2,4,[[[(1,(0,3)),(1,(4,1))]],[]],[[1,2],[1,2]])
    v=Model(2,4,[[[(0,(0,3)),(0,(4,1))]]],[[1,2]])
    # Repair with no right to reset. Waiting can lead to a point
    # where a single terminal action is acceptable for both.
    w=Model(2,2,[[[(1,(2,1)),(0,(0,1))]],[]],[[],[3]])
    return dict(waitThenCommit=x,irreversible=y,noisyAlias=z,oneChance=u,
                repeated=v,commonRepair=w)
def all_two():
    # One action per state, two outcomes labeled by the next state.
    # Compare with the pairwise affinity survival criterion: from each
    # reachable common state there must be a path to unequal probabilities.
    count=finite=limit=0
    for k in product(range(4),repeat=4):
        M=[]
        for i in (0,2):
            M.append([[(0,k[i:i+2]),(1,tuple(3-x for x in k[i:i+2]))]])
        m=Model(2,3,M,[[1,2],[1,2]])
        l=m.analyze()[0][3];f=m.analyze('finite')[0][3]
        reach=[{q}|{u for u,p in M[q][0] if min(p)>0} for q in range(2)]
        I={q for q in range(2) if k[2*q]!=k[2*q+1]}
        assert l=={q for q in range(2) if all(reach[u]&I for u in reach[q])}
        y=bayes(m,2)
        assert (0 in f)==(y[-1]==0)
        count+=1;finite+=0 in f;limit+=0 in l
    return dict(machines=count,exact=finite,limit=limit)
def fuzz():
    rng=Random(1710);counts=[0,0,0]
    # A bounded exact guarantee on each layer takes at most n steps.
    # Exact Bayes DP has no tests involving the viability fixed point.
    for m in (2,3):
        for j in range(140):
            n=2;M=[]
            for q in range(n):
                row=[]
                for k in range(2):
                    p=tuple(rng.randrange(3) for i in range(m))
                    row.append([(rng.randrange(n),p),(rng.randrange(n),tuple(2-a for a in p))])
                M.append(row)
            A=[[rng.randrange(1<<m) for i in range(m+1)] for q in range(n)]
            model=Model(m,2,M,A)
            g,policy=model.analyze();f=model.analyze('finite')[0];T=2**m-1
            assert all(f[t]<=g[t] for t in f)
            assert all(g[t]<=g[s] for t in g for s in g if t&s==s)
            b=bayes(model,m*n)
            assert (0 in f[T])==(b[-1]==0)
            if 0 in f[T]:counts[0]+=1
            elif 0 in g[T]:counts[1]+=1
            else:
                counts[2]+=1
                assert b[-1]>=F(1,(2**(n*m))*m)
    return dict(total=sum(counts),finite=counts[0],limitOnly=counts[1],floor=counts[2])
def audit():
    v={}
    for label,m in coins().items():
        a=m.archive();err=bayes(m,25)
        v[label]=dict(archive=a,bayes=[str(e) for e in err],
                      final=float(err[-1]),initial=float(err[0]))
        if label=='waitThenCommit':
            assert a['limit']['bits']==0 and a['finite']['bits']==1
            assert 0<err[-1]<F(1,12)
        if label=='irreversible':
            assert all(t in a['limit']['allowed'] for t in (3,5,6))
            assert a['limit']['bits']==1 and err[-1]==F(1,3)
        if label=='noisyAlias':
            assert (a['limit']['bits'],a['finite']['bits'])==(1,2)
            assert err[-1]>=F(1,2)
        if label in ['oneChance','repeated']:
            assert all(e==F(1,2*4**(h if label=='repeated' else min(1,h))) for h,e in enumerate(err))
        if label=='commonRepair':
            assert all(e==F(1,2**(h+1)) for h,e in enumerate(err) if h>=1)
    return dict(cases=v,two=all_two(),random=fuzz())
if __name__=='__main__':print(audit())
