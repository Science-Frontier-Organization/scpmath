"""F7-F8. Exact moment calculations, two observationally identical populations,
near-endpoint finite differences, and finite-L sharp witnesses."""
from fractions import Fraction as Q
from math import cos,pi,exp,comb,log
from random import Random
from itertools import product
from recur import g

def T(n,x):
    a,b=1,x
    for _ in range(n):a,b=b,2*x*b-a
    return a

def witnessed(a,b,d):
    # Evaluation functional at 0 on the d+1 shifted Chebyshev extrema.
    x=[(b+a-(b-a)*cos(pi*i/d))/2 for i in range(d+1)]
    z=[1 if j==0 or j==d else 2 for j in range(d+1)]
    mass=[v/t for t,v in zip(x,z)]
    mass=[s/sum(mass) for s in mass]
    P=[(w,t,float(i%2==0)) for i,(w,t) in enumerate(zip(mass,x))]
    Qp=[(w,t,1-r) for w,t,r in P]
    err=max(abs(m(P,j,k)-m(Qp,j,k)) for j in range(d+1) for k in range(j+1))
    gap=sum((2*r-1)*w for w,t,r in P)
    exact=1/T(d,(a+b)/(b-a))
    assert err<1e-12 and abs(gap-exact)<2e-12,(d,gap,exact)
    return dict(depth=d,low=a,high=b,diameter=exact,recovered=gap,error=err)

def m(P,k,j):
    return sum(w*q**k*r**j for w,q,r in P)

def counter():
    A=[(Q(1,2),Q(1,2),Q(1,4)),(Q(1,2),Q(3,4),Q(1,3))]
    B=[(Q(1,2),Q(1,2),Q(1,2)),(Q(1,2),Q(3,4),Q(1,6))]
    for k in range(65):assert m(A,k,0)==m(B,k,0) and m(A,k,k)==m(B,k,k)
    assert m(A,2,1)!=m(B,2,1)
    return [dict(mean=str(m(z,0,1)),mixed=str(m(z,2,1)),pure=str(m(z,2,2))) for z in [A,B]]

def grouped(a=Q(1,5),b=Q(4,5),d=3):
    # Rational Chebyshev extrema when d=1,2,3.
    c={1:[-1,1],2:[-1,0,1],3:[-1,Q(-1,2),Q(1,2),1]}[d]
    nodes=[(a+b+t*(b-a))/2 for t in c]
    lag=[]
    for i,q in enumerate(nodes):
        v=Q(1)
        for j,x in enumerate(nodes):
            if i!=j:v*=x/(x-q)
        lag.append(v)
    TV=sum(map(abs,lag));assert sum(lag)==1 and TV==T(d,(a+b)/(b-a))
    A=[(abs(w)/TV,q,int(w>0)) for w,q in zip(lag,nodes)]
    B=[(w,q,1-y) for w,q,y in A]
    assert m(A,0,1)-m(B,0,1)==1/TV
    assert all(m(A,k,j)==m(B,k,j) for k in range(d+1) for j in range(k+1))
    return dict(d=d,diameter=str(1/TV),worlds=[[str(w),str(q),r,1-r] for w,q,r in A])

def surfaces():
    # H=t+t^2/2. Analytic derivatives of the observable response surface.
    errors=[];limits=[];count=0
    for q,R in [(.5,2.),(.4,3.),(.65,1.6)]:
        h=lambda t:1+t
        H=lambda t:t+t*t/2
        base=lambda t:g(q,R,H(t))
        S=lambda u,t:q*g(q,R,H(u)+(H(t)-H(u))/R)
        def D(u,t):
            d=q*g(q,R,H(u)+(H(t)-H(u))/R,1)
            pu=d*(1-1/R)*h(u);pt=d/R*h(t)
            return pu/pt/(R-1)
        for t in [0,1,3,6]:
            for z in [1e-2,1e-4,1e-6]:
                val=(S(t,t+z)-S(t,t))/((base(t+z)-base(t))*q)
                if z==1e-6:errors.append(abs(val-1/R))
                limits.append([q,R,t,z,val])
            for s,u in product([0,1,3,6],repeat=2):
                if s<=u<=t:
                    assert abs(D(s,u)*D(u,t)-D(s,t))<2e-14
                    count+=1
    assert max(errors)<2e-6
    return dict(cocycle=count,endpoint=limits,largest_error=max(errors))

def heterogeneity():
    # Special post-check experiment with exponential background. Right derivative
    # of survival is lambda_i r_i^m times the remaining mass.
    P=[(Q(1,2),Q(1,3),Q(1,5),Q(1,3)),(Q(1,3),Q(1,2),Q(3,4),Q(3)),
       (Q(1,6),Q(4,5),Q(1),Q(1,2))]
    v=[]
    for t in (0,1,3,10):
        mu=[(float(w*rate)*exp(-float(rate)*t),q,r) for w,q,r,rate in P]
        z=sum(w for w,q,r in mu)
        A=[(w/z,float(q),float(r)) for w,q,r in mu]
        for k in range(5):
            for j in range(k+1):
                moment=m(A,k,j)
                dh=1e-7
                diff=sum(float(w*q**k)*exp(-float(rate)*t)*(1-exp(-float(rate*r**j)*dh))
                            for w,q,r,rate in P)/dh/z
                assert abs(moment-diff)<5e-7
                v.append(round(abs(moment-diff),13))
    # Check nonnegative monomials in the three simplex coordinates
    # z=q*r, q-z, 1-q. Apply exact finite differences.
    A=[(w,q,r) for w,q,r,rate in P]
    n=0
    for i,j,k in product(range(6),repeat=3):
        if i+j+k>9:continue
        val=sum((-1)**(u+v)*comb(j,u)*comb(k,v)*m(A,i+j+v,i+u)
                for u in range(j+1) for v in range(k+1))
        true=sum(w*(q*r)**i*(q-q*r)**j*(1-q)**k for w,q,r in A)
        assert val==true and val>=0;n+=1
    return dict(derivatives=len(v),worst=max(v),monomials=n)

def audit():
    trials=[witnessed(a,b,d) for a,b in [(0.01,.99),(.1,.7),(.25,.75),(.2,.8)]
            for d in [1,2,3,4,5,8,12,16,24,32,48,64]]
    return dict(populations=[grouped(d=i) for i in [1,2,3]],
                unpaired=counter(),witnesses=trials,derivatives=surfaces(),
                moments=heterogeneity())
if __name__=="__main__":print(audit()['populations'])
