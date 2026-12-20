"""F13: Budgeted delay, Y correlated with delay; no record = no observation.
The simulation takes independent fresh draws from specified synthetic laws.
The law is a list of (T, Y, mass); T=None means no arrival at any cost.
"""
from random import Random
from math import sqrt,exp,log,ceil,inf,fsum
from fractions import Fraction as F
from statistics import median
from itertools import product
from functools import lru_cache

def clip(z):return max(0.,min(1.,z))
def threshold(m,D):return min(m,D) if D is not None else m
def one_group(m,D,new,rng):
    assert m>=1
    h=threshold(m,D)
    n=cost=hits=0;z=j=0.
    while cost<m:
        v=rng.random();k=h if v==0 else min(h,int(1/(v*v)))
        t,y=new(rng)
        w=k if t is None else min(k,t)
        if cost+w>m:cost=m;break
        cost+=w;n+=1
        if t is not None and t<=k:
            z+=sqrt(t)*y;hits+=1
        elif k==h:j+=sqrt(h)
    lo=clip(z/n) if n else 0.
    gap=clip(j/n) if n else 1.
    r=33280*sqrt(m)/(n+1)
    return dict(estimate=lo,tail=gap,interval=(clip(lo-r),clip(lo+gap+2*r)),
                rounds=n,revealed=hits,cost=cost)

def estimate(B,D,new,rng,delta=None):
    g=5 if delta is None else 2*ceil((8*log(1/delta)-1)/2)+1
    if B<g:return .5,(0,1)
    a=[one_group(B//g,D,new,rng) for _ in range(g)]
    assert sum(x['cost'] for x in a)<=B
    intvl=tuple(median(x['interval'][j] for x in a) for j in range(2))
    return (median(x['estimate'] for x in a) if delta is None else sum(intvl)/2),intvl

def branch(law,h):
    for t,y,p in law:
        for k in range(1,h+1):
            mass=p*(1/sqrt(k)-(1/sqrt(k+1) if k<h else 0))
            cost=min(k,t) if t else k
            hit=t is not None and t<=k
            z=sqrt(t)*y if hit else 0
            j=sqrt(h) if k==h and not hit else 0
            yield mass,cost,z,j

def moments(law,h):
    values=list(branch(law,h))
    got=[fsum(p*x[i] for p,*x in values) for i in range(3)]
    ref=[fsum(p*fsum(1/sqrt(s) for s in range(1,(min(t,h) if t else h)+1)) for t,y,p in law),
         fsum(p*y for t,y,p in law if t and t<=h),
         fsum(p for t,y,p in law if not t or t>h)]
    a=fsum(p*sqrt(min(h,t) if t else h) for t,y,p in law)
    assert all(abs(x-y)<=1e-11 for x,y in zip(got,ref))
    assert a-1e-12<=got[0]<=2*a+1e-12
    assert max(fsum(p*x[i]**2 for p,*x in values) for i in [1,2])<=a+1e-12
    assert abs(sum(p for p,*x in values)-1)<1e-12
    return ref

def renewal(law,m,D):
    h=threshold(m,D)
    zero=(0.,0.,0.)
    v={0:1.}
    trans={}
    for p,x,z,j in branch(law,h):
        w,t,s=trans.get(x,zero)
        trans[x]=(w+p,t+p*z,s+p*j)
    # DP for N and sums. This includes the first over-budget round as
    # a censoring event and does not condition on N being independent.
    @lru_cache(None)
    def roll(b):
        if b==0:return {0:(1.,0.,0.)}
        u={}
        for x,(px,mz,mj) in trans.items():
            if x>b:
                a=u.get(0,zero)
                u[0]=(a[0]+px,0.,0.)
            else:
                for n,(p,z,j) in roll(b-x).items():
                    a=u.get(n+1,zero)
                    u[n+1]=(a[0]+p*px,a[1]+z*px+p*mz,a[2]+j*px+p*mj)
        return u
    rr=roll(m)
    assert abs(sum(p for p,_,_ in rr.values())-1)<1e-10
    # Distinct check using the probability that the nth cost sum fits.
    conf={}
    for n in range(m+1):
        conf[n]=sum(v.values())
        w={}
        for old,u in v.items():
            for x,(p,*_) in trans.items():
                if old+x<=m:w[old+x]=w.get(old+x,0)+u*p
        v=w
    assert all(abs(conf[i]-conf.get(i+1,0.)-rr.get(i,zero)[0])<1e-11 for i in range(m+1))
    return tuple(round(sum(row[i]/n for n,row in rr.items() if n),8) for i in (1,2))

def power(beta,B):
    if B<=1:return 1.
    return B**(-beta)+beta/sqrt(B)*(log(B) if beta==.5 else
                 (1-B**(.5-beta))/(beta-.5))

def stable(beta):
    def draw(rng):
        q=rng.random()**(1/beta)
        if q==0:return None,1
        if q>=1:t=1
        else:t=1+int(log(1-rng.random())/log(1-q)) if 1-q!=1 else 10**35
        return t,int(q**beta<.5)
    return draw

def exact_run(law,m):
    # Finite-support renewal law of (cost, reward, probability).
    # DP stores unconditional p, p*sum, p*(sum)^2 and p*sum of squares.
    empty=(F(0),)*4
    @lru_cache(None)
    def dp(x):
        if x==0:return {0:(F(1),*empty[1:])}
        result={}
        for cost,z,r in law:
            if cost>x:
                u=result.get(0,empty)
                result[0]=(u[0]+r,*empty[1:]);continue
            for n,(p,s,ss,u) in dp(x-cost).items():
                a=result.get(n+1,empty)
                b=(p,s+p*z,ss+2*s*z+p*z*z,u+p*z*z)
                result[n+1]=tuple(x+r*y for x,y in zip(a,b))
        return result
    dist=dp(m)
    assert sum(t[0] for t in dist.values())==1
    mean=sum(r*z for _,z,r in law)
    h=max(c for c,z,r in law)
    assert min(dist)>=2 and sum(v[1]/n for n,v in dist.items())==mean
    var=sum(v[2]/n**2 for n,v in dist.items())-mean**2
    observed=sum((w-u/n)/(n*(n-1)) for n,(p,s,u,w) in dist.items())
    assert observed==var
    prod=sum((z-mean)**2*r for _,z,r in law)*sum(c*r for c,_,r in law)
    if m>3*h:
        assert prod/(m+2*h)<=var<=prod/(m-3*h)
    return var,prod

def variance_tests():
    count=0;crit=0;ratios=[]
    for h,mx in [(1,7),(2,11),(3,15),(4,20),(8,33)]:
        for k in range(1,6):
            for y in [-2,1,4]:
                law=[(1,0,F(k,8)),(h,y,F(6-k,8)),((1+h)//2,3,F(1,4))]
                for m in (2*h,3*h+1,mx):
                    var,prod=exact_run(law,m);count+=1
                    if m>3*h:
                        ratios.append(float(m*var/prod));crit+=1
    # A reward/cost example where the raw mean is unbiased but clipping
    # the final estimate is biased. Cost may fill the whole budget.
    p=F(1,4);mu=p*2
    raw=p*2+(1-p)*0
    capped=p*1+(1-p)*0
    assert mu==raw!=capped
    return dict(exactIdentities=count,ratioTests=crit,
                rangeObserved=list(map(lambda z:round(z,8),[min(ratios),max(ratios)])),
                clippedExample=dict(raw=str(raw),clipped=str(capped)))

def audit():
    base=[[(1,0,.6),(4,1,.2),(11,1,.1),(None,1,.1)],
          [(1,1,.2),(3,0,.5),(14,1,.3)],[(None,1,1.)],[(1,0,1.)],
          [(2,1,.5),(4,0,.5)]]
    count=exact=0;bias=[]
    for i,law in enumerate(base):
        for h in range(1,66):
            moments(law,h);count+=1
        for m,D in product(range(1,28),[None,3,5,11]):
            got=renewal(law,m,D);exact+=1
            l=moments(law,threshold(m,D))[1]
            assert abs(got[0]-l)<1e-7 and abs(got[1]-moments(law,threshold(m,D))[2])<1e-7
            if i==4 and m in (4,8,16,24) and D is None:
                bias.append(dict(groupBudget=m,meanRawZbar=got[0],fixedRound=l))
    empirical=variance_tests()
    # Check independent operation costs and estimators. Conditional means
    # vary with q, unconditional at 1/2. This is not a claim on constants.
    rng=Random(873129)
    out=[]
    for beta,B in product([.25,.5,1.,2.],[100,500,2000]):
        new=stable(beta)
        err=[estimate(B,None,new,rng)[0]-.5 for _ in range(160)]
        rmse=sqrt(fsum(x*x for x in err)/len(err))
        out.append(dict(beta=beta,budget=B,repetitions=len(err),RMSE=round(rmse,7),
                        mean=round(.5+fsum(err)/len(err),7),A=round(power(beta,B),7)))
    for beta in [.25,.5,1.,2.]:
        # Positive formula checked against a separate change of variables.
        for B in [2,5,100,100000]:
            steps=4096
            ys=fsum(beta*exp(-beta*t)*min(1.,exp(.5*(t-log(B)))) for t in
                    [(i+.5)*log(B)/steps for i in range(steps)])*log(B)/steps+B**(-beta)
            assert abs(ys-power(beta,B))<3e-7
        for _ in range(5):
            x,(lo,hi)=estimate(1234,8,stable(beta),rng,.05)
            assert 0<=lo<=x<=hi<=1
    return dict(momentTests=count,renewalDP=exact,rawMeanAtRandomStop=bias,varianceDP=empirical,
                independentSyntheticOnly=out,
                warning='A is a scale up to constants. Small B confidence formula is deliberately conservative.')
if __name__=='__main__':print(audit())
