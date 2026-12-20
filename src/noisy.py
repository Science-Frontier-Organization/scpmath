"""Two-world irreversible experiment ladder with noise. Bit-valued log likelihoods.
Exact upper certificate by rational first-passage recurrences.
Independent lower certificate by finite Bellman iteration with free tails.
No simulation, third-party packages, or private data.
"""
from fractions import Fraction as Q
from math import log2, ceil
from functools import lru_cache

def params(m):
    # If the current orientation is correct a hit has likelihood ratio 2**m,
    # an empty result 1/2. Both outcomes are possible in either world.
    assert isinstance(m,int) and m>=2
    d=2**(m+1)-1
    p=Q(2**m,d)
    q=Q(1,d)
    k=p*m-(1-p)
    b=(1-q)-q*m
    assert k>=b>0 and p/q==2**m and (1-p)/(1-q)==Q(1,2)
    return p,q,k,b

@lru_cache(None)
def walk(m,preferred,start,lo,hi):
    """Probability of hitting lo before overshooting hi, and mean steps.
    Downward increments -1 are skip-free. Work backwards from the top.
    """
    assert lo<start<hi
    p=params(m)[0 if preferred else 1]
    # f is the homogeneous solution. g is one particular time solution.
    f={hi-1:Q(1)}
    g={hi-1:Q(0)}
    for y in range(hi-1,lo,-1):
        f[y-1]=(f[y]-p*f.get(y+m,0))/(1-p)
        g[y-1]=(g[y]-1-p*g.get(y+m,0))/(1-p)
    prob=f[start]/f[lo]
    t=g[start]-prob*g[lo]
    assert 0<prob<1 and t>=1
    return prob,t

def direct(m,preferred,start,lo,hi):
    """Independent Gaussian elimination for two absorbing-walk rewards."""
    p=params(m)[0 if preferred else 1]
    n=hi-lo-1
    a=[[Q(int(i==j)) for j in range(n)]+[Q(0),Q(1)] for i in range(n)]
    for i in range(n):
        if i+m<n:a[i][i+m]-=p
        if i>0:a[i][i-1]-=1-p
        else:a[i][-2]=1-p
    for i in range(n):
        pivot=a[i][i]
        a[i]=[v/pivot for v in a[i]]
        for j in range(n):
            if i!=j and a[j][i]:
                r=a[j][i]
                a[j]=[u-r*v for u,v in zip(a[j],a[i])]
    return tuple(a[start-lo-1][-2:])

def cuts(L,j):
    # Finite-epsilon choice. The clamping at 2 is only for small examples.
    ls=[None,L]
    for _ in range(2,j+1):ls.append(max(2,log2(ls[-1])))
    t=[None,None]
    for i in range(2,j+1):
        t.append(ceil(ls[i]-(log2(ls[i])-1 if i==j else 0)))
    return t

def test(m,j,L,c=None):
    """The SAME global LR tests the world. A local LR determines switch times."""
    t=c or cuts(L,j)
    eps=Q(1,2**L)
    def problem(i,z,preferred):
        lo=-L if i==1 else max(-L,z-t[i])
        fall,steps=walk(m,preferred,z,lo,L)
        # loss probability, all experiments, adverse orientation, switches
        if lo==-L:
            return fall if preferred else 1-fall,steps,0 if preferred else steps,Q(0)
        ex,all_,wrong,sw=problem(i-1,-lo,not preferred)
        return (fall*ex+(0 if preferred else 1-fall),
                steps+fall*all_,(0 if preferred else steps)+fall*wrong,fall*(1+sw))
    pair=[problem(j,0,pref) for pref in [False,True]]
    p,q,k,b=params(m)
    for err,s,w,switch in pair:
        assert err<=eps and 0<=w<=s and 0<=switch<=j-1
        info=k*(s-w)+b*w
        assert L-(2*L+m)*eps<=info<=L+m
    return max(s+l for err,s,w,l in pair),max(w for err,s,w,l in pair),pair

def bellman(m,j,L,weights,iters=140,margin=5):
    """Certified lower bound. Prior weights for worlds 0 and 1 are positive.
    Ultimate error price 2**L. Outside the LR grid: free correct guess.
    Every division is rounded down. Finite iteration only improves the lower bound.
    """
    a0,a1=weights
    h=L+margin
    u=1<<m
    d=2*u-1
    fixed=1<<26
    act=[]
    zero=[0]*(2*h+1)
    for i in range(1,j+1):
        row=[]
        step=1 if i%2 else -1
        p0,p1=(u,1) if step==1 else (1,u)
        for k,z in enumerate(range(-h,h+1)):
            a,b=a0<<max(z,0),a1<<max(-z,0)
            den=d*(a+b)
            hit=a*p0+b*p1
            ih=k+step*m
            ie=k-step
            row.append((fixed*(1<<L)*min(a,b)//(a+b),hit,den-hit,den,
                        ih if 0<=ih<=2*h else 2*h+1,
                        ie if 0<=ie<=2*h else 2*h+1))
        act.append(row)
    a=[zero+[0] for _ in range(j)]
    for _ in range(iters):
        c=[]
        for i,row in enumerate(act):
            prev=a[i]
            lower=a[i-1] if i>0 else None
            dst=[]
            for z,(pay,y,n,den,ih,ie) in enumerate(row):
                val=min(pay, fixed+(y*prev[ih]+n*prev[ie])//den)
                if lower is not None:val=min(val,fixed+lower[z])
                assert val>=prev[z]
                dst.append(val)
            c.append(dst+[0])
        a=c
    return max(Q(0),Q(a[j-1][h],fixed)-1)

def first_terms(m,j,L):
    _,_,k,b=params(m)
    if j==1:return float(L/b)
    x=L
    for _ in range(j-1):x=log2(x)
    assert x>0
    return L/float(k)+(1/float(b)-1/float(k))*(x-log2(x))

def summary(v):return round(float(v),7)

def audit():
    count=0
    for m in [2,3,5,9]:
        for favored in (False,True):
            for h in range(2,7):
                for z in range(1,h):
                    assert walk(m,favored,z,0,h)==direct(m,favored,z,0,h)
                    count+=1
    rows=[]
    for L in [8,16,32,64]:
        for m in [2,5,16,64]:
            for j in range(1,4):
                t,r,pair=test(m,j,L)
                scores=[bellman(m,j,L,w,iters=4*L+80) for w in [(1,4),(1,1),(4,1)]]
                _,_,k,b=params(m)
                # kl(1-e,e) >= L - (2L+2)e, using log2(1-e)>= -2e
                kl_lb=(L-Q(2*L+2,2**L))/(b if j==1 else k)
                low=max(max(scores),Q(int(kl_lb*(1<<26)),1<<26))
                assert low<=t
                # Compare another family of valid upper-bound policies as well.
                if j>=2:
                    for h in [1,3,7]:
                        ts=[None,None]+[h]*(j-1)
                        assert low<=test(m,j,L,ts)[0]
                rows.append(dict(L=L,m=m,levels=j,
                        lower_multiple_of_2_pow_minus26=int(low*(1<<26)),
                        lower=summary(low),bellman_lower=summary(max(scores)),achieved=summary(t),adverse=summary(r),
                        asymptotic_without_O1=summary(first_terms(m,j,L)),
                        cuts=cuts(L,j)[2:],
                        rel_errors=[summary(e*2**L) for e,_,_,_ in pair]))
    walk.cache_clear()
    return dict(model='hit preferred 2^m/(2^(m+1)-1), hit other 1/(2^(m+1)-1)',
                guarantee='each error <= 2^-L, tests and switches cost 1',
                direct_walks=count,lower_bound_runs=len(rows)*3,
                rows=rows, gap_min=summary(min(z['achieved']-z['lower'] for z in rows)),
                gap_max=summary(max(z['achieved']-z['lower'] for z in rows)))
if __name__=="__main__":
    import json
    print(json.dumps(audit(),indent=1))
