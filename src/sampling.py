"""F21. Ordered noisy audit. Each charged observation is independent.
Storage and post-processing are free. The tournament obtains new estimates
only for representatives returned by the two previous child tables.
All tests except the separate binomial demonstration use exact fractions.
"""
from itertools import product,combinations
from fractions import Fraction as Q
from math import ceil,log
from random import Random
from collections import Counter
from opportunity import eta, tables
from ownership import skeleton, public, real, family, menus
ROLES=tuple((a,b) for a in range(3) for b in range(a+1,4))

def join(A,B,evaluator=None):
    """Split each role list across adjacent intervals, recompute candidate
    scores if evaluator is supplied. Otherwise just add the stored scores."""
    T={}
    for a,b in ROLES:
        def pairs():
            for cut in range(a,b+1):
                c,t=A[a,cut] if cut>a else (0,())
                v,u=B[cut,b] if cut<b else (0,())
                yield c+v,t+u
        T[a,b]=max((evaluator(a,positions) if evaluator else value,positions)
                       for value,positions in pairs())
    return T

def winner(T):
    return max([(0,())]+[v for (a,b),v in T.items() if a<=1<b])

def one(i,score):
    return {(a,b):(score(a,(i,)*(b-a)),(i,)*(b-a)) for a,b in ROLES}

def bound(eps,level):return eps*Q(3,4)**level/64

class Trial:
    def __init__(self,p,q,eps):
        self.s=[a[0]-b[0] for a,b in zip(p,q)]
        self.f=[a[1]-b[1] for a,b in zip(p,q)]
        self.n=n=len(p);self.e=eps
        ids,_=skeleton(public(p),public(q),eps/8)
        self.blocks=list(zip(ids,ids[1:]+[n]));self.M=M=len(ids)
        self.rep=[u for u,v in self.blocks for _ in range(v-u)]
        self.root=((M-1).bit_length(),0)
    def range(self,node):
        k,j=node
        return self.blocks[j<<k][0],self.blocks[min(self.M,(j+1)<<k)-1][1]
    def children(self,node):
        k,j=node
        return [(k-1,n) for n in (2*j,2*j+1) if (n<<(k-1))<self.M]
    def score(self,est):
        def val(role,where):
            total=0
            for i in where:
                if role==0:total+=self.f[i]
                elif role==1:total+=self.s[i]+est[self.rep[i]]
                else:total-=est[self.rep[i]]
                role+=1
            return total
        return val
    def leaf(self,indices,est):
        # Every assignment for a given role list has the same signed d term
        # inside a single block. Ties can be resolved with the public scores.
        f=self.score(est);T=one(indices[0],f)
        for j in indices[1:]:T=join(T,one(j,f))
        return T
    def build(self,oracle):
        self.cache={};self.leafD={};self.cost=Counter()
        def solve(node):
            h,j=node
            if h==0:
                a,b=self.range(node)
                self.cost[h]+=1
                est={a:oracle(node,a)}
                T=self.leaf(list(range(a,b)),est);self.leafD[j]=est
            else:
                parts=[solve(k) for k in self.children(node)]
                active=sorted({self.rep[x] for t in parts for _,v in t.values() for x in v})
                assert len(active)<=20
                est={x:oracle(node,x) for x in active}
                self.cost[h]+=len(active)
                f=self.score(est)
                if len(parts)==1:
                    T={(a,b):(f(a,x),x) for (a,b),(cost,x) in parts[0].items()}
                else:T=join(*parts,f)
            self.cache[node]=T
            return T
        solve(self.root)
    def cover(self,J):
        a=set(J);ps=[0]
        for i in range(self.n):ps.append(ps[-1]+int(i in a))
        def rec(node):
            l,r=self.range(node);size=ps[r]-ps[l]
            if not size:return
            if size==r-l:yield node,None
            elif node[0]:
                for ch in self.children(node):yield from rec(ch)
            else:yield node,[i for i in range(l,r) if i in a]
        return list(rec(self.root))
    def query(self,J):
        t=None
        for node,subset in self.cover(J):
            b=self.cache[node] if subset is None else self.leaf(subset,self.leafD[node[1]])
            t=join(t,b) if t else b
        value,idx=winner(t)
        return min(1,max(0,value)),idx
    def protect(self,J,idx):
        # Used ONLY by the adversarial estimator test; never by the algorithm.
        nodes={v for v,k in self.cover(J)}
        for v in self.cache:
            l,r=self.range(v)
            if any(l<=i<r for i in idx):nodes.add(v)
        return nodes

def runs(J):
    return 1+sum(x+1!=y for x,y in zip(J,J[1:]))
def check(p,q,queries,e,rng):
    t=Trial(p,q,e)
    d=[a[2]-b[2] for a,b in zip(p,q)]
    t.build(lambda node,i:d[i])
    jobs=[]
    for J in queries:
        u=eta([p[i] for i in J],[q[i] for i in J])
        val,idx=t.query(J)
        assert abs(u-val)<=e/4
        protect=t.protect(J,idx)
        assert all(c<=4*min(runs(J),t.M)+3 for c in Counter(v[0] for v in protect).values())
        jobs.append((J,u,protect))
    bad=0;worst=0
    for J,u,protect in jobs:
        def corrupt(node,i):
            nonlocal bad
            if node not in protect:
                bad+=1
                return Q(rng.choice([-3,3]))
            return d[i]+rng.choice([-1,1])*bound(e,node[0])
        t.build(corrupt)
        v,_=t.query(J)
        worst=max(worst,abs(u-v)/e)
        assert abs(u-v)<=e
    return len(jobs),bad,worst

def adaptive_ratios(m,horizon,L):
    """Exact stopped likelihood identities under outcome-dependent sampling.
    All spikes change only one Bernoulli coordinate. Compare mixtures by
    summing over full transcripts for a binary tree, including early stops."""
    e=Q(1,128*m)
    p,_=family(m,m,[0]*m)
    base=[x[2] for x in p];alt=[x+3*e for x in base]
    U=[Q(0)]*m
    V=[[Q(0)]*m for _ in range(m)]
    tv=total=branches=0
    def dfs(a,prob,n,ratio,z):
        nonlocal tv,total,branches
        if len(a)==horizon or (len(a)>=4 and a.endswith('111')):
            branches+=1;total+=prob
            tv+=prob*abs(1-sum(ratio)/m)/2
            for j,u in enumerate(ratio):
                U[j]+=prob*u
                for k,v in enumerate(ratio):V[j][k]+=prob*u*v
            return
        j=z%m
        for obs in (0,1):
            b=base[j] if obs else 1-base[j]
            q=alt[j] if obs else 1-alt[j]
            w=ratio[:];nxt=n[:];nxt[j]+=1
            if n[j]<L:w[j]*=q/b
            dfs(a+str(obs),prob*b,nxt,w,2*z+obs+len(a)+1)
    dfs('',Q(1),[0]*m,[Q(1)]*m,0)
    assert total==1 and all(v==1 for v in U)
    cap=0
    for j in range(m):
        k=1+(3*e)**2/(base[j]*(1-base[j]))
        for i in range(m):
            if i!=j:assert V[i][j]==1
            else:assert V[i][i]<=k**L
        cap=max(cap,k**L)
    assert 4*tv*tv<=(cap-1)/m
    return dict(bits=m,horizon=horizon,cap=L,leaves=branches,
         TV=str(tv),mixtureChi2=str(sum(V[j][j]-1 for j in range(m))/(m*m)))

def sampling_demo(seed,M,qmax,eps=Q(1,512),delta=Q(1,12)):
    # Binomial sums simulate independent fresh cases; constants not optimized.
    rng=Random(seed);p,q=family(M,M,[3*eps*(i%3==0) for i in range(M)])
    t=Trial(p,q,eps);s=min(qmax,t.M);pulls=Counter()
    def observe(node,i):
        k=node[0];a=bound(eps,k);delta_node=delta/(128*(s+1)*2**k)
        B=ceil(2*log(80/float(delta_node))/float(a*a))
        pulls[k]+=2*B
        return Q(rng.binomialvariate(B,float(p[i][2]))-rng.binomialvariate(B,float(q[i][2])),B)
    t.build(observe);checks=0
    for a,b in combinations(range(M+1),2):
        J=list(range(a,b))
        assert abs(t.query(J)[0]-eta(p[a:b],q[a:b]))<=eps;checks+=1
    return dict(M=M,h=qmax,epsilon=str(eps),delta=str(delta),byLevel=dict(pulls),
            blocks=t.M,count=sum(pulls.values()),intervals=checks)

def audit():
    rng=Random(3141592)
    total=corrupt=0;ratio=0
    for n in (1,2,3,4,6,8,17,40):
        for k in range(3):
            N=9+k*3
            p,q=[real(tables([(rng.randrange(n+1),rng.randrange(3)) for t in range(N)],n),N)
                for _ in (0,1)]
            J=menus(n) if n<=6 else [sorted(rng.sample(range(n),rng.randrange(1,n+1))) for i in range(35)]
            count,bad,worst=check(p,q,J,Q(1,128),rng)
            total+=count;corrupt+=bad;ratio=max(ratio,worst)
    # Repeated positions, compressed blocks with nonconstant d, partial leaves.
    m=7;n=65;e=Q(1,896)
    p,q=family(n,m,[3*e*(i%2) for i in range(m)])
    # Within-plateau movements in C are constrained. Spread each apparent
    # transition over very small public steps in both S columns.
    p=[(s+i*e/1000,f,c-i*e/1000) for i,(s,f,c) in enumerate(p)]
    q=[(s+i*e/1000,f,c) for i,(s,f,c) in enumerate(q)]
    from ownership import legal
    legal(p);legal(q)
    J=[sorted(rng.sample(range(n),rng.randrange(1,n+1))) for i in range(32)]
    count,bad,worst=check(p,q,J,e,rng)
    return dict(adversarialAnswers=total+count,offPathCorruptions=corrupt+bad,
      maxErrorInEpsilonUnits=str(max(ratio,worst)),partialLeafQueries=count,
      adaptiveMixtures=[adaptive_ratios(m,7,L) for m in (2,3,4,5) for L in (1,2,4)],
      groupedBernoulli=[sampling_demo(7273,m,h) for m in (4,8,16) for h in (1,m)])
if __name__=='__main__':print(audit())
