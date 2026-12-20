"""F12 and F14, exact power coefficients, quadrature pairs and late readouts.
q is normalized to [0,1] unless a support is specified.
No use of experimental project data or solver libraries.
"""
from fractions import Fraction as F
from math import cos,sin,pi,asin,exp,log,sqrt,ceil,fsum
from decimal import Decimal as Dec,localcontext
from itertools import product
from functools import lru_cache

def mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):
            a[i+j]+=u*v
    return tuple(a)

def add(p,q):
    a=[0]*max(len(p),len(q))
    for i,u in enumerate(p):a[i]+=u
    for i,u in enumerate(q):a[i]+=u
    return tuple(a)

def scal(p,a):
    return tuple(a*u for u in p)
def value(p,x):
    a=0
    for u in p[::-1]:a=a*x+u
    return a

@lru_cache(None)
def fejer(m):
    t,v=(1,),(1,-2)
    f=(m,)
    for h in range(1,m):
        f=add(f,scal(v,2*(m-h)))
        t,v=v,add(mul((2,-4),v),scal(t,-1))
    return scal(f,F(1,m*m))

def groups(j):
    j//=2
    while j>=2:
        yield j
        j//=2

@lru_cache(None)
def residual(j):
    p=(F(1),)
    for m in groups(j):p=mul(p,fejer(m))
    assert len(p)<=j+1 and p[0]==1 and sum(map(abs,p))<=7**j
    return p

def trig(j,q):
    if q==0:return 1.
    z=asin(sqrt(q));r=1.
    for m in groups(j):
        r*=(sin(m*z)/(m*sin(z)))**2
    return r

def late(D,j):
    assert 1<=j<=D-D//2 and D>=2
    h=D//2;r=(D-h)//j
    # P_j(1-y) in ascending powers of y, then y=s^r, s=1-q.
    poly=()
    for c in residual(j)[::-1]:
        poly=add(mul(poly,(1,-1)) if poly else (), (c,))
    last=h+(len(poly)-1)*r
    assert last<=D
    err=[0]*(D+1)
    for i,x in enumerate(poly):
        err[h+i*r]=x
    # (1-err(s))/(1-s).
    out=[]
    x=1
    for u in err[:-1]:
        x-=u
        out.append(x)
    assert x-err[-1]==0 and out[:h]==[1]*h
    assert sum(map(abs,err))<=14**j
    return tuple(out)

def pair(l,d):
    # Exact algebraic nodes rounded only after evaluating large sums at
    # 100-decimal-digit precision. l is a power of 2. b0=l/(64d).
    assert l>0 and l&(l-1)==0 and d>=l
    with localcontext() as ctx:
        ctx.prec=100
        b=Dec(l)/(64*d);a=b/(l+1)**2
        cs=[Dec(1),Dec(-1)]
        while len(cs)<=l:
            n=len(cs)-1
            cs=[cs[i//2] if i%2==0 else
                ((1+cs[min(i,2*n-i)])/2).sqrt()*(1 if i<=n else -1)
                for i in range(2*n+1)]
        q=[(a+b-(b-a)*c)/2 for c in cs]
        w=[]
        for i,u in enumerate(q):
            val=Dec(1)
            for k,z in enumerate(q):
                if i!=k:val*=z/(z-u)
            w.append(val)
        total=sum(map(abs,w))
        ratio=(b.sqrt()+a.sqrt())/(b.sqrt()-a.sqrt())
        delta=2/(ratio**l+ratio**-l)
        assert abs(total*delta-1)<Dec('1e-78')
        assert delta>Dec('.26')
        assert abs(sum(w)-1)<Dec('1e-80')
        for k in range(1,l+1):assert abs(sum(u*v**k for u,v in zip(w,q)))<Dec('1e-80')
        worst=0;first=0
        for t in range(1,d+1):
            nom=sum(u*z*(1-z)**(t-1) for u,z in zip(w,q))
            den=sum(abs(u)*(1-z)**(t-1) for u,z in zip(w,q))
            diff=abs(nom)/den
            if t<=l:first=max(first,diff)
            worst=max(worst,diff)
        assert first<Dec('1e-80')
        assert worst<=b*Dec(4)**(-l)+Dec('1e-80')
        return dict(momentDepth=l,attempts=d,a=str(F(l,64*d*(l+1)**2)),b=str(F(l,64*d)),
                    maxConditionalGap='0' if worst<Dec('1e-70') else f'{worst:.9E}',
                    gapWithoutTailFactor=f'{delta:.12f}')

def audit():
    polys=readouts=0
    for j in [1,2,4,7,8,16,19,28,32,42,64,80]:
        p=residual(j)
        for i in range(61):
            q=F(i,60);v=value(p,q)
            assert 0<=v<=1 and abs(float(v)-trig(j,float(q)))<1e-12
            polys+=1
    for d in [3,7,11,16,31,48,63,128]:
        for l in sorted(set([1,2,d//2,d//3+1,d-d//2])):
            h=d//2;r=max(1,(d-h)//l)
            out=late(d,l)
            for i in range(17):
                q=F(i,16);s=1-q
                target=s**h*value(residual(l),1-s**r)
                assert 0<=target<=1 and target==1-q*value(out,s)
                readouts+=1
    # Endpoint upper bounds averaged against H(x)=x^beta, integrated on
    # dyadic intervals in the scaled variable. Midpoints are display only.
    refs=[]
    for beta in [.25,.5,1.,2.]:
        for j in [16,64,256,1024]:
            samples=[]
            for z in range(70):
                for i in range(32):
                    a=(1+i/32)*2**(-1-z);b=(1+(i+1)/32)*2**(-1-z)
                    samples.append((b**beta-a**beta)*trig(j,(a+b)/2))
            err=fsum(samples)
            low=(.5/(j+1)**2)**beta/((1+2/j)**j+(1+2/j)**(-j))*2
            refs.append(dict(beta=beta,j=j,gridMeanApprox=f'{err:.8g}',
                             unattainableBelowWidth=f'{low:.8g}'))
    return dict(exactPolynomialSamples=polys,exactTimingEstimators=readouts,
                jointMomentPairs=[pair(k,d) for k in [1,2,4,8,16,32] for d in (k,2*k,16*k)],
                exampleIntegrals=refs,
                late16x8=[str(x) for x in late(16,8)])
if __name__=='__main__':print(audit())
