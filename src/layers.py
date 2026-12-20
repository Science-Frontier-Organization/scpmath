"""E6. Layer peeling with distinct physical supports and statistical tests.
This code computes limit-sure stopping, *expected* observation levels,
an independent almost-sure fixed point, and explicit deadline policies.
"""
from adaptive import Model,coins,bayes
from fractions import Fraction as F
from math import log2,ceil
from random import Random
from itertools import product
from functools import lru_cache

class Support:
    def __init__(self,M):
        self.M=M
        self.ids=[(q,T) for T in M.masks for q in range(M.n)]
        index={s:i for i,s in enumerate(self.ids)}
        self.Z={i for i,(q,T) in enumerate(self.ids) if any(A&T==T for A in M.accept[q])}
        self.moves=[]
        for i,(q,T) in enumerate(self.ids):
            def action(a):
                out=[]
                for j,p in a:
                    U=sum(b for v,b in enumerate(M.bits) if T&b and p[v])
                    if U:out.append((index[j,U],p))
                    else:out.append((i,p)) # impossible for T, irrelevant dummy
                return out
            self.moves.append([action(a) for a in M.moves[q]])

    def safe(self,i,S):
        q,T=self.ids[i]
        return [a for a in self.moves[i] if all(u in S for u,p in a
                if any(p[j] and b&T for j,b in enumerate(self.M.bits)))]

    def step(self,S):
        M=self.M
        # Holding a statistical guess never changes the true observable
        # support, the enabled actions, or the common terminal requirement.
        A=[[2**M.m-1] if i in self.Z else [] for i in range(len(self.ids))]
        B=Model(M.m,M.D,[self.safe(i,S) if i in S else [] for i in range(len(self.ids))],A)
        g=B.analyze('limit')[0]
        return {i for i in S if i in g[self.ids[i][1]]}

    def almost(self):
        # Independent qualitative almost-sure solver. In every possible
        # environment the goal must remain reachable with positive support
        # when all actions with unsafe successors have been removed.
        S=set(range(len(self.ids)))
        while True:
            A={i:self.safe(i,S) for i in S}
            z=set(S)
            for j,b in enumerate(self.M.bits):
                R=set(self.Z)
                while True:
                    y=R|{i for i in S-R if b&self.ids[i][1]
                          and any(p[j] and u in R for a in A[i] for u,p in a)}
                    if y==R:break
                    R=y
                z-={i for i in S-R if b&self.ids[i][1]}
            if S==z:return S
            S=z
    def classify(self):
        M=self.M
        finite,lim=(M.analyze(s)[0] for s in ('finite','limit'))
        S={i for i,(q,T) in enumerate(self.ids) if q in lim[T]}
        ranks={};steps=0
        while True:
            pairs={self.ids[i] for i in S}
            assert all((q,B) in pairs for q,T in pairs for B in M.masks if B&T==B)
            z=self.step(S)
            if z==S:break
            steps+=1;assert steps<=M.n
            for i in S-z:ranks[self.ids[i]]=steps
            S=z
        assert S==self.almost()
        for i,(q,T) in enumerate(self.ids):
            if i in S:ranks[q,T]='bounded' if q in finite[T] else 'almost'
            elif q not in lim[T]:ranks[q,T]='floor'
        return ranks

def ladder(j):
    # Two environments. At level i+1 the confirming one is i mod 2.
    M=[]
    for i in range(j):
        p=(1,0) if i%2==0 else (0,1)
        q=[[(i,p),(i,tuple(2-x for x in p))]]
        if i:q.append([(i-1,(2,2))])
        M.append(q)
    return Model(2,2,M,[[1,2]]*j)

def forward(times):
    # No positive evidence by the end => guess world 1.
    out=[]
    for e in (0,1):
        prob=F(1);money=F(0)
        for i in reversed(range(len(times))):
            t=times[i]
            if i%2==e:
                q=F(1,2**t)
                money+=prob*2*(1-q);prob*=q
            else:money+=prob*t
            if i:money+=prob # irreversible advance
        out.append((prob*(e==0),money))
    return out
def policy(j,L):
    # Target error 2^-L. The inner stages use simple logarithms.
    a=[L]
    while len(a)<j:
        a.append(max(1,(a[-1]-1).bit_length()))
    if j>=2:
        v=max(1,log2(a[-2]))
        a[-1]=max(1,ceil(v-log2(v)+1))
    y=forward(a)
    assert max(t[0] for t in y)<=F(1,2**L)
    return dict(times=a,logError=L,mean=[float(x[1]) for x in y],
                worst=float(max(x[1] for x in y)),cap=sum(a)+j-1)

def constrained(j,H):
    """Minimum sum of expected costs when a deterministic schedule must
    have error <= 2^-H and always answer world 1 if no confirmation.
    For the demonstration only; not the minimax optimization."""
    @lru_cache(None)
    def solve(i,a,b):
        if i==0:
            t=max(0,H-a)
            return (2*(1-F(1,2**t))/2**a+F(t,2**b),(t,))
        e=i%2
        def choice(t):
            A=a+t*(1-e);B=b+t*e
            val,seq=solve(i-1,A,B)
            return (val+F(1,2**A)+F(1,2**B)+F(t,2**(a if e else b))+
                    2*(1-F(1,2**t))/2**(b if e else a),seq+(t,))
        return min(choice(t) for t in range(H+1))
    z,seq=solve(j-1,0,0)
    v=forward(seq)
    assert sum(y for x,y in v)==z and max(x for x,y in v)<=F(1,2**H)
    return dict(j=j,H=H,average=str(z/2),times=seq)
def audit():
    tests={}
    for name,m in coins().items():
        y=Support(m).classify();tests[name]=y[0,(1<<m.m)-1]
    cases=[]
    for j in range(1,11):
        y=Support(ladder(j)).classify()
        assert all(y[i,3]==i+1 for i in range(j))
        cases.append([y[i,3] for i in range(j)])
    rng=Random(91033);checks=0
    kinds={'bounded':0,'floor':0,'almost':0}
    for n,m in product([1,2,3,4],[2,3]):
        for it in range(85):
            moves=[]
            for q in range(n):
                z=[]
                for i in range(2):
                    v=tuple(rng.randrange(4) for _ in range(m))
                    z.append([(rng.randrange(n),v),(rng.randrange(n),tuple(3-u for u in v))])
                moves.append(z)
            ans=[([1<<i for i in range(m)] if it%2 else
                   [rng.randrange(2**m) for i in range(m)]) for q in range(n)]
            y=Support(Model(m,3,moves,ans)).classify();checks+=1
            for t in y.values():kinds[str(t)]=kinds.get(str(t),0)+1
    return dict(examples=tests,ladders=cases,random=checks,points=kinds,
          expectedPolicies=[policy(j,L) for j in range(1,6) for L in (16,256,4096,65536)],
          scheduleOpt=[constrained(j,H) for j in range(1,5) for H in (4,8,12)])
if __name__=='__main__':
    r=audit();print({k:v for k,v in r.items() if k!='expectedPolicies'})
    for a in r['expectedPolicies']:print(a)
