"""Factorial potential outcomes and bounded observational selection.
All populations are constructed; no human data. Rational computations for
sharp regions and enumerations. Independent labelled Bernoulli probes.
"""
from itertools import product,combinations_with_replacement
from fractions import Fraction as F
from math import log,ceil,sqrt
from random import Random
from statistics import mean

# Order [00,10,01,11]. c = content repair; o = independent opportunity.
def model(r,u,v,c,o):
    return int(bool(r and (c or not u) and (o or not v)))

ARMS=((0,0),(1,0),(0,1),(1,1))
def potential(r,u,v):
    return tuple(model(r,u,v,c,o) for c,o in ARMS)

def feasible(x,n):
    c,b,a,r,C,B,A,R=x
    return (a==A and r==R and 0<=r<=n and
            min(c,b-c,a-c,r-a-b+c,C,B-C,A-C,R-A-B+C,c-C,(b-c)-(B-C))>=0)

def cone(n=4):
    patterns={(0,)*8}
    for u,(v0,v1) in product((0,1),((0,0),(0,1),(1,1))):
        patterns.add(potential(1,u,v0)+potential(1,u,v1))
    real={tuple(map(sum,zip(*c))) for c in combinations_with_replacement(sorted(patterns),n)}
    tests=0
    for p in product(range(n+1),repeat=8):
        assert feasible(p,n)==(p in real)
        tests+=1
    return dict(n=n,patterns=len(patterns),tested=tests,feasible=len(real))

def population(name):
    # each row is (count, readiness, epistemic barrier, V0, V1).
    parts=[(20,1,0,0,0),(20,1,0,0,1),(10,1,0,1,1),
           (5,1,1,0,0),(15,1,1,0,1),(10,1,1,1,1),
           (15,0,0,0,0),(5,0,0,0,1)]
    if name=='selected_reversal':
        parts=[(10,1,0,0,0),(30,1,0,0,1),(10,1,0,1,1),
               (20,1,1,0,0),(10,1,1,1,1),(20,0,0,0,0)]
    rows=[v for k,*v in parts for _ in range(k)]
    assert len(rows)==100
    return rows

def table(name):
    rows=population(name)
    data=[]
    for s in (0,1):
        y=[]
        for i,(r,u,v0,v1) in enumerate(rows):
            v=(v0,v1)[s]
            if name=='meaning_changes' and s and i<40:u=1
            if name=='willingness_changes' and s and v:r=0
            out=potential(r,u,v)
            if name=='text_also_opens':
                out=tuple(model(r,u,v,c,int(o or c)) for c,o in ARMS)
            y.append((v,out))
        allcells=[sum(v[j] for _,v in y) for j in range(4)]
        visible=[sum(v[j] for k,v in y if not k) for j in range(4)]
        m=sum(v for v,_ in y)
        d=allcells[2]-allcells[1]
        i=allcells[3]+allcells[0]-allcells[2]-allcells[1]
        data.append(dict(y=allcells,blocked=m,D=d,I=i,visibleCells=visible,
            visibleD=F(visible[2]-visible[1],100-m)))
    p0,p1=data
    bounds=[]
    for rho in map(F,('0','1/2','3/4','1')):
        def interval(p):
            v=p['visibleCells'][2]-p['visibleCells'][1]
            z=(v*(1-rho)+p['D']*rho)/100
            u=p['blocked']*(1-rho)/100
            return z-u,z+u
        l0,h0=interval(p0);l1,h1=interval(p1)
        bounds.append(dict(recovered=str(rho),sharp=[float(l1-h0),float(h1-l0)]))
    means=p0['y']+p1['y']
    diff=p1['D']-p0['D']
    visibleDiff=p1['visibleD']-p0['visibleD']
    if name=='reference':
        assert diff==35 and (p1['I']-p0['I'])==15 and feasible(means,100)
        assert p1['blocked']-p0['blocked']==40
    if name=='meaning_changes':assert diff<0 and not feasible(means,100)
    if name=='text_also_opens':assert diff==0
    if name=='selected_reversal':assert diff>0>visibleDiff
    for g in data:g['visibleD']=float(g['visibleD'])
    return dict(s0=p0,s1=p1,diff=diff,absoluteDiff=abs(p1['D'])-abs(p0['D']),
                interactionDiff=p1['I']-p0['I'],visibleDiff=float(visibleDiff),
                compatible=feasible(means,100),auditBounds=bounds)

def feedback():
    # Before first contrary example all records match those under the null.
    # Sampling with replacement, false positives impossible in this toy design.
    out=[]
    for numerator in (1,5,10,20,50):
        p=F(numerator,100)
        eps=F(1,20)
        k=0
        while (1-p)**k>eps/(1-eps):k+=1
        assert (1-p)**(k-1)>eps/(1-eps)>=(1-p)**k
        q=(1-p)**k
        out.append(dict(rate=float(p),minProbes=k,noDetection=float(q),
                          minimaxError=float(q/(1+q)),equalPriorError=float(q/2)))
    return out

def monte_carlo():
    # Illustrative independent Bernoulli outcomes with equal size per cell.
    # Conservative simultaneous per-contrast radius from Hoeffding + union bound.
    rng=Random(20261220)
    rows=[]
    for name in ('reference','text_also_opens','meaning_changes','selected_reversal'):
        t=table(name)
        ps=[t['s1']['y'][2],t['s1']['y'][1],t['s0']['y'][2],t['s0']['y'][1]]
        for n in (100,500,2000):
            estimates=[]
            for _ in range(250):
                z=[sum(rng.random()<p/100 for _ in range(n))/n for p in ps]
                estimates.append(z[0]-z[1]-z[2]+z[3])
            # one contrast of four independent means with n trials per mean
            eps=sqrt(2*log(40)/n)
            rows.append(dict(scenario=name,perCell=n,true=t['diff']/100,runs=len(estimates),
                        avg=round(mean(estimates),6),radius95=round(eps,6),
                        excludesZero=sum(abs(x)>eps for x in estimates),
                        trueCovered=sum(abs(x-t['diff']/100)<=eps for x in estimates)))
    return rows
def audit():
    t={name:table(name) for name in ('reference','meaning_changes','text_also_opens','willingness_changes','selected_reversal')}
    return dict(arms=['00','10','01','11'],unit='counts of 100 unless rate, visibleD, visibleDiff, bounds or Monte Carlo',
                scenarios=t,cone=cone(),probes=feedback(),simulation=monte_carlo())
if __name__=='__main__':
    r=audit()
    print(r['cone'],r['probes'])
    for k,v in r['scenarios'].items():print(k,v)
