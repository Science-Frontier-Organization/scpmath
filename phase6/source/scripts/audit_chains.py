"""Small exact tests for the interval recurrence, cut decomposition, and coupling.
The last experiment reports fixed-seed descriptive summaries only.
"""
from itertools import combinations,product
from math import comb, exp, log, sqrt, factorial
from fractions import Fraction as F
from random import Random
import json
if not __debug__:
    raise SystemExit("enable assertions")

SEED=202612221233


def z(a):
    right=sorted(a,key=lambda p:p[1])
    dp={-1:1}
    for u,v in right:
        extra=dp[max(y for y in dp if y<=u)]
        dp[v]=dp[max(dp)]+extra
    return dp[max(dp)]


def brute(a):
    res=0
    for k in range(len(a)+1):
        for S in combinations(a,k):
            if all(v<=x or y<=u for (u,v),(x,y) in combinations(S,2)):
                res+=1
    return res


def check_cuts():
    U=list(combinations(range(5),2))
    cuts=cost=0
    for flags in product([0,1],repeat=len(U)):
        e=[a for a,f in zip(U,flags) if f]
        zz=brute(e)
        assert z(e)==zz
        for t in range(5):
            left=[(x,y) for x,y in e if y<=t]
            right=[(x,y) for x,y in e if x>=t]
            cross=[(x,y) for x,y in e if x<t<y]
            assert z(left)*z(right)+sum(z([(u,v) for u,v in left if v<=x])*
                     z([(u,v) for u,v in right if u>=y]) for x,y in cross)==zz
            cuts+=1
        for x,y in e:
            options=[(u,v) for u,v in e if x<u<v<y]
            base=z([(u,v) for u,v in e if (u,v)!=(x,y)])
            assert zz-base>0 and (zz-base)*z(options)<=base
            cost+=1
    return dict(cuts=cuts,omissions=cost,graphs=2**len(U))


def check_discrete(b,n):
    hist={}
    trials=0
    for slots in product(*(range(i) for i in range(1,n+1) for _ in range(b))):
        row=[1]
        e=[]
        for i in range(n):
            p=slots[i*b:(i+1)*b]
            row.append(row[-1]+sum(row[x] for x in p))
            e.extend((x,i+1) for x in p)
        assert z(e)==row[-1]
        if len(e)<=6:
            assert brute(e)==row[-1]
        hist[row[-1]]=hist.get(row[-1],0)+1
        trials+=1
    assert trials==factorial(n)**b
    raw=[sum((v**p)*a for v,a in hist.items()) for p in (1,2,3)]
    expected=sum(F(comb(n,j)*b**j,factorial(j)) for j in range(n+1))
    assert expected==F(raw[0],trials)
    return dict(b=b,n=n,trials=trials,raw=raw,distinct=len(hist))


def endpoint_coloring():
    data=[(0,2),(0,2),(1,2),(2,4),(0,1),(1,3),(3,4),(2,3),(1,4)]
    d=[sum(t in e for e in data) for t in range(5)]
    J=sum(comb(a,2) for a in d)
    total=0
    for flags in product([0,1],repeat=len(data)):
        n=0
        for a,b in product([0,1],repeat=2):
            for t in range(5):
                r=sum(f and p[a]==t for f,p in zip(flags,data))
                s=sum(not f and p[b]==t for f,p in zip(flags,data))
                n+=r*s
        total+=n
    assert total*2==2**len(data)*J
    return dict(J=J,colorings=2**len(data),sum_cross=total)


def simulation(seed,b,sizes,samples):
    rng=Random(seed)
    record={n:[] for n in sizes}
    for it in range(samples):
        hist=[1]
        for i in range(1,max(sizes)+1):
            v=hist[-1]
            for j in range(b):
                v+=hist[rng.randrange(i)]
            hist.append(v)
            if i in record:
                record[i].append(log(v))
    out=[]
    for n,x in record.items():
        mean=sum(x)/len(x)
        v=sum((s-mean)**2 for s in x)/(len(x)-1)
        out.append(dict(n=n,lambda_est=round(mean/(2*sqrt(b*n)),6),
                        v_est=round(v/(2*sqrt(b*n)),6),replications=samples))
    return dict(b=b,seed=seed,estimates=out)


if __name__=='__main__':
    print(json.dumps(dict(cuts=check_cuts(),coloring=endpoint_coloring(),
       discrete=[check_discrete(*t) for t in [(1,6),(1,7),(2,3),(2,4),(3,3)]],
       samples=[simulation(SEED+b,b,(128,1024,4096,16384),256) for b in (1,2)]),
       indent=2,sort_keys=True))
