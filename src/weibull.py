"""E11. Capped counters followed by an optional negative-binomial timer.
All probability and transition checks use integers or Fractions.  Use 1/beta
integer so no timer lengths have rounding ambiguity in the audit."""
from fractions import Fraction as F
from math import comb,log2,log1p
from itertools import product

def params(j,b,m,B):
    # b = 1/beta, B is a nominal scale in experiment units
    assert j>0 and b>=1 and m>=1 and B>=1
    gam=0;v=[]
    for i in range(j):
        gam=1+b*gam
        v.append(B**gam)
    return v,[min(m,t) for t in v[:-1]]+[min(v[-1],B*m**b)],gam

def stats(j,b,m,B):
    v,ks,g=params(j,b,m,B)
    for t,s in zip(ks,[1]+ks[:-1]):
        assert t<=B*s**b
    assert ks[-1]>=m or ks[-1]==v[-1]
    assert max(ks[:-1] or [0])<=m
    t=ks[-1]
    log_inv=t if t<=m else m*log2(1+F(t,m))
    x=m*log1p(v[-1]/m)
    assert log_inv*g+1e-7>=x
    L=log_inv+sum(ks[i] for i in range(j-1) if (j-1-i)%2==0)
    assert L<=2*j*x+1e-6
    return dict(levels=j,inverseBeta=b,statesPerTimer=m,B=B,times=ks,
                idealTarget=str(v[-1]),bottomRandom=t>m,nominalStates=sum(min(k,m) for k in ks),
                log2InverseError=round(L,7),phi=round(x,7))

def nb(m,t):
    p=F(m,t);q=1-p
    # Recursion after each trial, with the absorbing state omitted.
    v=[F(1)]+[F(0)]*(m-1)
    h=0
    for n in range(5*t+1):
        if n in {0,m-1,m,t,2*t,4*t,5*t}:
            r=sum(v)
            assert r==sum(comb(n,x)*p**x*q**(n-x) for x in range(min(m,n+1)))
            if n>=4*t:assert r*2**(n*m//(8*t))<=1
            h+=1
        v=[v[i]*q+(v[i-1]*p if i else 0) for i in range(m)]
    # Independently solve one-state Bellman recursions for mean and
    # probability of no confirmation at the exit of the m-th phase.
    mean=0;none=1
    for _ in range(m):
        mean=(1+p*mean)/p;none=(p*none/2)/(1-q/2)
    assert mean==t and none==F(m,m+t)**m
    return h

def law(j,b,m,B,world,H):
    v,ks,g=params(j,b,m,B)
    def start(i):return (i,min(ks[i],m))
    # r=0 is a separate switch. At the bottom there is no paid switch.
    live={start(0):F(1)}
    done=wrong=F(0);tail=[]
    for n in range(H+1):
        z={}
        def put(key,mass):
            if mass:z[key]=z.get(key,F(0))+mass
        alive=sum(live.values());assert alive+done==1
        tail.append(alive)
        if n==H:break
        for (i,r),mass in live.items():
            if not r:
                put(start(i+1),mass);continue
            if (j-1-i)%2==world:
                mass/=2;done+=mass
            p=F(min(m,ks[i]),ks[i])
            put((i,r),mass*(1-p))
            if i==j-1 and r==1:
                done+=mass*p
                if world==0:wrong+=mass*p
            else:put((i,r-1),mass*p)
        live=z
    # Independent convolution. Only the final timer can be random.
    pref_none=F(1)
    for i,t in enumerate(ks):
        if (j-1-i)%2!=world:continue
        pref_none*=F(1,2**t) if t<=m else F(m,m+t)**m
    err=pref_none if world==0 else 0
    assert wrong<=err<=wrong+tail[-1]
    n0=sum(ks[:-1])+j-1
    a=F(1,2**sum(t for i,t in enumerate(ks[:-1]) if (j-1-i)%2==world))
    p=F(min(m,ks[-1]),ks[-1])
    for n in (n0,n0+1,n0+ks[-1],H):
        if n>H or n<n0:continue
        u=n-n0
        r=sum(comb(u,x)*p**x*(1-p)**(u-x) for x in range(min(u+1,m,ks[-1])))
        assert tail[n]==a*r*(F(1,2**u) if not world else 1)
    if H>=n0+ks[-1] and ks[-1]<=m:assert not tail[-1] and err==wrong
    return dict(error=str(err),tails={str(u):str(tail[u]) for u in [4,8,16,32,H] if u<=H})

def audit():
    cfg=list(product(range(1,5),[1,2,3],[1,2,3,5,10,32,128],range(1,9)))
    grid=[stats(*c) for c in cfg]
    nbcounts=[nb(m,t) for m in range(1,9) for t in range(m,31)]
    examples=[]
    for j,b,m,B in product(range(1,5),[1,2],[1,3,6],[1,2,3]):
        v=stats(j,b,m,B)
        v['laws']=[law(j,b,m,B,w,64) for w in (0,1)]
        if m==3 and B==2:examples.append(v)
    return dict(schedules=len(grid),randomBottom=sum(z['bottomRandom'] for z in grid),
                timerCases=len(nbcounts),binomialComparisons=sum(nbcounts),
                fullLaws=4*2*3*3*2,examples=examples)

if __name__=='__main__':print(audit())
