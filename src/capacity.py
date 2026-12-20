"""F16 and F17, offline checks only. Mixtures have a genuine zero atom.
All exact coordinates of records are first-arrival counts or survival,
never treated as estimates from live data.
"""
from fractions import Fraction as F
from math import log,log1p,log2,ceil,sqrt,fsum,exp
from random import Random
from itertools import product
from functools import lru_cache
from tailrisk import late

def survival(law,t):
    return sum(w*(1-q)**t for w,q in law)
def vec(law,n):
    p=[sum(w*q*(1-q)**t for w,q in law) for t in range(n)]
    p.append(survival(law,n))
    assert sum(p)==1
    return tuple(p)

def kl(x,y):
    # Stable near equal values for all but the tiny differences checked
    # below with exact chi-squared bounds instead.
    return fsum(float(u)*log(float(u/v)) for u,v in zip(x,y) if u and u!=v)

def rr(law1,law2,D,B):
    p,q=vec(law1,D),vec(law2,D)
    h=[sum(p[t:]) for t in range(D+1)]
    f=[sum(q[t:]) for t in range(D+1)]
    y=[p[t]/h[t] for t in range(D)]
    z=[q[t]/f[t] for t in range(D)]
    a=[kl([u,1-u],[v,1-v]) for u,v in zip(y,z)]
    top=0
    for u in range(1,D+1):
        allkl=kl(p[:u]+(h[u],),q[:u]+(f[u],))
        assert abs(allkl-sum(float(h[i])*a[i] for i in range(u)))<2e-13
        top=max(top,allkl/float(sum(h[:u])))
    # Independent maximization over adaptive policies for <=B attempts.
    # State is the sorted multiset of outstanding failure counts.
    @lru_cache(None)
    def bellman(left,state):
        if left==0:return 0.
        best=0.
        for t in {0,*state}:
            nxt=list(state)
            if t:nxt.remove(t)
            s=tuple(nxt)
            fail=s if t+1==D else tuple(sorted((*s,t+1)))
            best=max(best,a[t]+float(y[t])*bellman(left-1,s)+float(1-y[t])*bellman(left-1,fail))
        return best
    b=bellman(B,())
    assert b<=B*top+2e-12
    return [D,B,round(b,10),round(B*top,10),bellman.cache_info().currsize]
def interpolation(j,d):
    # j<=3 has rational extrema, so check the entire KL construction
    # via integer arithmetic, including monotonicity of the positive tail.
    b=F(j,64*d);a=b/(j+1)**2
    unit={1:[0,1],2:[0,F(1,2),1],3:[0,F(1,4),F(3,4),1]}[j]
    q=[a+(b-a)*t for t in unit]
    w=[]
    for y in q:
        v=F(1)
        for z in q:
            if z!=y:v*=z/(z-y)
        w.append(v)
    assert sum(w)==1 and sum(map(abs,w))<4
    for i in range(1,j+1):assert sum(c*z**i for z,c in zip(q,w))==0
    r=a/32
    p,alt=[],[]
    for z,v in zip(q,w):
        p.append((r*(abs(v)+max(v,0)),z))
        alt.append((r*(abs(v)+max(-v,0)),z))
    alt.append((r,0))
    for v in p,alt:
        v.append((1-sum(x for x,_ in v),F(1)))
        for z in q:assert sum(x for x,y in v if 0<y<=z)<=z
    x,y=vec(p,d),vec(alt,d)
    assert x[:j]==y[:j]
    bound=F(0)
    for t in range(1,d+1):
        one=x[:t]+(sum(x[t:]),);two=y[:t]+(sum(y[t:]),)
        assert all(a1<=2*b1 for a1,b1 in zip(one,two))
        tv=sum(abs(a1-b1) for a1,b1 in zip(one,two))/2
        chi=sum((a1-b1)**2/b1 for a1,b1 in zip(one,two) if b1)
        assert chi<=2*tv and tv<=r*F(t,d)/4**j
        bound=max(bound,tv/r*F(d,t))
    return [d,j,str(r),format(float(bound),'.8g')]

def capacity(B,beta,det):
    # Continuous power-law envelope. C_*(d) via successive exact beta
    # function ratios in floating point. Independent cost comparison below.
    def cost(d):
        if not det:return d
        # For beta=1 use harmonic sum. At other beta
        # C_d = [d Pr(T>d)-beta Pr(T<=d)]/(1-beta)
        from math import lgamma
        if beta==1:
            if d<2048:return fsum(1/j for j in range(1,d+1))
            return log(d)+.5772156649015329+1/(2*d)-1/(12*d*d)
        s=exp(lgamma(d+1)+lgamma(1+beta)-lgamma(d+1+beta))
        return ((d+beta)*s-beta)/(1-beta)
    # Check the closed form against direct summation.
    for d in (1,2,10,80,100,2000,3000):
        s=1.;c=0.
        for j in range(d):
            c+=s
            s*=(j+1)/(j+1+beta)
        if det:assert abs(cost(d)-c)<3e-7,(d,beta,c,cost(d))
    a=1;h=4*B+2
    while h>a+1:
        j=(a+h)//2
        if cost(j)*j**beta<=B:a=j
        else:h=j
    assert cost(a)*a**beta<=B<cost(a+1)*(a+1)**beta
    row=dict(d=a,scaleV=round(sum(2**(i*(1-beta)/2) for i in range(a.bit_length()))/sqrt(B),9) if not det else None)
    for cap in (4,16,256,10**18):
        m=min(cap,a)
        ell=min(m,max(1.,1+log(B*m**(-beta)/cost(m))))
        row[str(cap) if cap<10**18 else 'unlimited']=round((m*ell)**-beta,10)
    return row

def sparse(Q,B):
    # Q[ j ] = H(2^-j), dyadic envelope levels. B is effective budget.
    active=[i for i,x in enumerate(Q) if (1<<i)/x<=B]
    keep={int(-log2(Q[j])):j for j in active}
    idx=sorted(keep.values())
    v=sum(sqrt((1<<j)*Q[j]/B) for j in active)
    y=sum(sqrt((1<<j)*Q[j]/B) for j in idx)
    assert 0<y<=v+1e-12 and v<=5*y
    base=[(Q[j]/16,2.**(-j)) for j in idx]
    assert all(sum(w for w,x in base if x<=2.**(-j))<=Q[j]+1e-15 for j in active)
    def make(z):
        p=[(w-z*sqrt(w/(q*B))/64,q) for w,q in base]
        assert all(u>=v/2 for (u,x),(v,t) in zip(p,base))
        return p+[(1-sum(w for w,q in p),0)]
    x,z=make(0),make(1)
    assert abs((z[-1][0]-x[-1][0])*256-y)<1e-12
    maxp=0.
    for a in [0]+[1<<j for j in range(len(active)+2)]:
        def hazard(p):
            return fsum(w*q*(1-q)**a for w,q in p)/fsum(w*(1-q)**a for w,q in p)
        p=hazard(x);q=hazard(z)
        if q==0:assert p==0;continue
        chi=(p-q)**2/(q*(1-q))
        maxp=max(maxp,B*chi)
    assert maxp<=.1
    return maxp

def audit():
    rng=Random(1922116);rows=[]
    for _ in range(12):
        laws=[]
        for t in range(2):
            z=[rng.randint(1,14) for _ in range(4)]
            laws.append([(F(v,sum(z)),q) for v,q in zip(z,[F(0),F(1,9),F(1,3),F(1)])])
        for cap in (2,4,8):rows.append(rr(*laws,cap,12))
    pairs=[interpolation(j,n) for j in (1,2,3) for n in (j,2*j,8*j,20*j)]
    kls=[];grid=[]
    for B in [128,4096,65536,1048576]:
        for beta in [.25,.5,1.,1.5,2.,3.]:
            grid.append(dict(B=B,beta=beta,testing=capacity(B,beta,True),
                        estimating=capacity(B,beta,False)))
            kls.append(sparse([2**(-beta*j) for j in range(28)],B))
        for _ in range(32):
            v=[1.]
            for i in range(30):v.append(v[-1]*rng.choice([1,.95,.5,.375,.25,.05]))
            kls.append(sparse(v,B))
    return dict(fullyAdaptiveKLTable=rows,columns=['D','B','maxKL','ratioBound','DPstates'],
                matchedLaws=pairs,matchColumns=['D','j','atomMass','maxTVoverAtomTimesRatio'],
                sparseTests=len(kls),maxScaledChiSquared=round(max(kls),9),
                scales=grid,warning='Scales only, no test calibration. B is the effective budget.')
if __name__=='__main__':print(audit())
