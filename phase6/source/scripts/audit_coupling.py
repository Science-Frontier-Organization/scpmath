"""Finite check of the coupled construction, including all tied endpoints.
The small cutoffs deliberately exercise long/short and thinning boundaries.
Counts and all prefix checks are exact once the random sample has been drawn.
"""
from bisect import bisect_right
from collections import Counter
from itertools import accumulate
import json
from math import exp, sqrt
from random import Random

SEED = 202612221734
rng = Random(SEED)
totals = Counter()


def poisson(mean):
    assert 0 <= mean < 25
    limit = exp(-mean)
    prod = 1.0
    n = 0
    while True:
        prod *= rng.random()
        if prod <= limit:
            return n
        n += 1


def prefixes(events, n):
    # Events are (left, right, right-cell). The sorted DP allows equality
    # between a previous right endpoint and the next left endpoint.
    end = []
    dp = [1]
    sizes = [0]*(n+1)
    for left, right, cell in sorted(events,key=lambda p:p[1]):
        assert left < right
        idx = bisect_right(end,left)
        dp.append(dp[-1]+dp[idx])
        end.append(right)
        sizes[cell] += 1
    return [dp[i] for i in accumulate(sizes)], list(accumulate(sizes))


def trial(n,b,R):
    t = [2*sqrt(b*i) for i in range(n+2)]
    d = [y-x for x,y in zip(t,t[1:])]
    discrete = []
    cont = []
    common = []
    degree = Counter()
    pointers = [[] for _ in range(n+1)]
    for i in range(n+1):
        for _ in range(poisson(d[i]*d[i]/2)):
            x,y = sorted([rng.uniform(t[i],t[i+1]),rng.uniform(t[i],t[i+1])])
            cont.append((x,y,i))
            totals["diagonal"]+=1
        if i==0:
            continue
        cols = [j for j in range(i) if t[i]-t[j]<=R]
        q = len(cols)/i
        p0 = exp(-q)
        correction = (q-1+p0)/p0
        assert -1e-14 <= correction <= 1+1e-14
        rect=[[] for _ in range(i)]
        for _ in range(b):
            count=poisson(q)
            totals["poisson_excess"] += max(0,count-1)
            if count:
                marks = [rng.choice(cols) for _ in range(count)]
                pointer=marks[0]
                for k,j in enumerate(marks):
                    rect[j].append(k==0)
            elif rng.random()<correction:
                pointer=rng.choice(cols)
                totals["bernoulli_only"]+=1
            else:
                pointer=rng.choice([j for j in range(i) if j not in cols])
                totals["discrete_long"]+=1
            pointers[i].append(pointer)
            discrete.append((pointer,i,i))
        for j in range(i):
            desired=d[i]*d[j]
            short=t[i]-t[j]<=R
            rate=b/i if short else 0
            assert desired >= rate
            kept=[x for x in rect[j] if rng.random() < min(desired/rate,1)]
            totals["thinned"]+=len(rect[j])-len(kept)
            extras=poisson(max(0,desired-rate))
            totals["added_short" if short else "added_long"]+=extras
            for matched in kept+[False]*extras:
                x,y=rng.uniform(t[j],t[j+1]),rng.uniform(t[i],t[i+1])
                cont.append((x,y,i))
                if short:
                    degree[i]+=1
                    degree[j]+=1
                    if matched:
                        common.append((x,y,j,i))
    simple=[e for e in common if degree[e[2]]<2 and degree[e[3]]<2]
    J=sum(a*(a-1)//2 for a in degree.values())
    assert len(common)-len(simple)<=2*J
    totals["tied_pairs_deleted"]+=len(common)-len(simple)
    totals["preserved"]+=len(simple)
    dc,sd=prefixes(discrete,n)
    cc,sc=prefixes(cont,n)
    a,x=prefixes([(j,i,i) for _,_,j,i in simple],n)
    c,y=prefixes([(l,r,i) for l,r,_,i in simple],n)
    assert a==c and x==y
    hist=[1]
    for i in range(1,n+1):
        hist.append(hist[-1]+sum(hist[j] for j in pointers[i]))
    assert hist==dc
    for i in range(n+1):
        assert a[i]<=dc[i]<=a[i] << (sd[i]-x[i])
        assert c[i]<=cc[i]<=c[i] << (sc[i]-y[i])
        totals["prefixes"]+=1
    totals["samples"]+=1


if __name__=="__main__":
    for b in (1,2,4):
        for R in (0.3,2.5,20):
            for n in (4,21,75):
                for _ in range(12):
                    trial(n,b,R)
    assert totals["thinned"]==0
    assert all(totals[k]>0 for k in ("preserved","added_long","added_short",
                                          "bernoulli_only","poisson_excess","tied_pairs_deleted"))
    print(json.dumps(dict(seed=SEED,statistics=totals),indent=2,sort_keys=True))
