"""F7/F9 probabilities. A missed check multiplies future sampling intensity by 1/R.
The first success is absorbing. All processes are synthetic, deterministic integration.
"""
import math
from functools import lru_cache
from itertools import product
from fractions import Fraction as Q
from random import Random

@lru_cache(None)
def series(q,R,n=576):
    # Normalized weights of exponentials in E q^N(t) for the autonomous clock.
    a=[1.0]
    for j in range(1,n+1):a.append(a[-1]*q/(1.-R**(-j)))
    h=math.fsum(a)
    assert a[-1]/h<1e-25
    return [v/h for v in a]
def g(q,R,t,order=0):
    return math.fsum(w*((-R**(-j))**order)*math.exp(-t*R**(-j))
                     for j,w in enumerate(series(q,R)))
def uniformize(q,R,t):
    # Alternate calculation by a Poisson clock and thinning, including failed events.
    assert 0<=t<=32
    res=0.0;mass=[1.0];w=math.exp(-t);s=0.
    for i in range(150):
        res+=w*sum(mass);s+=w;w*=t/(i+1)
        v=[0.]*(len(mass)+1)
        for j,x in enumerate(mass):
            rate=R**(-j)
            v[j]+=x*(1-rate)
            v[j+1]+=q*rate*x
        mass=v
    assert abs(1.-s)<4e-15
    return res

def exact_ticks(q,R,forces,nu=1):
    """True-world failure after len(forces) intervals of length R^i-R^(i-1).
    Force count at the START of each interval. Direct enumeration over schedules."""
    f=z=0
    for i,a in enumerate(forces):
        f+=a
        z+=nu*(R-1.)*R**(i-f)
    return q**f*g(q,R,z)

def law(q,R,weights,nu=1,horizon=120):
    # Survival weighed by shifted coefficient index j+F_k-k.
    v=dict(enumerate(series(q,R)))
    out=[]
    c=nu*(R-1.)/R
    for _ in range(horizon):
        nxt={}
        for n,b in enumerate(weights):
            if b==0:continue
            for x,p in v.items():
                y=x+n-1
                u=p*b*q**n*math.exp(-c*R**(-y))
                if u>0:nxt[y]=nxt.get(y,0.)+u
        v=nxt
        out.append(math.fsum(v.values()))
    return out

def tilted_exponent(q,p):
    if p<.5:return q,0
    if p==.5:return q,.5
    a=1/(1+q*q)
    if p<a:return 2*q*math.sqrt(p*(1-p)),1.5
    if p==a:return 2*q*math.sqrt(p*(1-p)),.5
    return 1-p+p*q*q,0

def walk_moment(k,p,z):
    # Reflection formula exactly, k small. m attained maximum, d drawdown.
    a=Q(0)
    for b in range(k%2,k+1,2):
        paths=math.comb(k,(k+b)//2)-math.comb(k,(k+b+2)//2)
        for m in range(b+1):
            u=(k+2*m-b)//2
            a+=paths*(p**u)*(1-p)**(k-u)*z**m
    return a

def audit():
    errors=[];cross=[];cycles=0
    for q,R in [(.5,2.),(.4,3.),(.65,1.6)]:
        for t in [0,.001,.1,.5,1.,3.,5.,8.,16.,32.]:
            errors.append(abs(uniformize(q,R,t)-g(q,R,t)))
            errors.append(abs(g(q,R,t,1)-q*g(q,R,t/R)+g(q,R,t)))
        for p in [0,.3,.5,.7,1/(1+q*q),.94,1]:
            theo=law(q,R,[1-p,0,p],horizon=9)
            for k,y in enumerate(theo,1):
                x=math.fsum(p**sum(seq)*(1-p)**(k-sum(seq))*
                        exact_ticks(q,R,[2*x for x in seq]) for seq in product([0,1],repeat=k))
                errors.append(abs(y-x))
        T=6.
        samples=[0,2,4,6]
        z=[q*g(q,R,u+(T-u)/R) for u in samples]
        assert min(z)>g(q,R,T)*q-1e-14 and max(z)<g(q,R,T)
        assert all(z[i]>z[i+1] for i in range(3))
        cross.append(dict(q=q,R=R,no_external=g(q,R,T),
                        times=samples,terminal_failure=z,hidden_outcome=q*g(q,R,T)))
    assert max(errors)<1e-12
    for p in [Q(1,3),Q(1,2),Q(2,3),Q(4,5),Q(6,7)]:
        z=Q(1,2);masses={(0,0):Q(1)}
        for k in range(1,32):
            v={}
            for (m,x),prob in masses.items():
                for d,rate in ((1,p),(-1,1-p)):
                    key=max(m,x+d),x+d
                    v[key]=v.get(key,0)+rate*prob
            masses=v
            val=sum(prob*z**m for (m,x),prob in v.items())
            assert val==walk_moment(k,p,z)
            cycles+=1
    rows=[];q=.5;R=2.;K=240
    for p in [0,.25,.5,.65,.7,.8,.9,1.]:
        beta,d=tilted_exponent(q,p)
        vals=law(q,R,[1-p,0,p],horizon=K)
        obs=[]
        for k in [4,8,16,32,64,120,240]:
            num=vals[k-1]
            neg=(1-p+p*q*q)**k*g(q,R,2.**k-1)
            obs.append(dict(k=k,failure=num,ratio=num/(beta**k)*k**d,
                        no_feedback_failure=neg))
            assert num>0 and neg>0 and num>=neg*(1-2e-13)
        rows.append(dict(probability_two=p,beta=beta,power=d,points=obs))
    fixed=[]
    for alpha in (1.,2.,3.):
        R=q**(-alpha)
        b=law(q,R,[.5,0,.5],horizon=K)
        u=law(q,R,[0,1],horizon=K)
        for k in [8,32,120,240]:
            assert math.isclose(u[k-1],q**k*g(q,R,(R-1.)*k/R),rel_tol=1e-12)
            fixed.append(dict(alpha=alpha,k=k,burst_over_fixed=b[k-1]/u[k-1],
                            burst_scaled=b[k-1]/q**k*k**.5,fixed_scaled=u[k-1]/q**k*k**(1/alpha)))
    return dict(cross=cross,walk_checks=cycles,checks=len(errors),
                worst_abs=max(errors),q=q,R_random=2.,series_tolerance=1e-12,
                random=rows,matched_mean=fixed)
if __name__=="__main__":
    z=audit();print(z['worst_abs'],z['cross'],z['matched_mean'])
