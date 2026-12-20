"""E7: tests of the simple-path time change and the alternating ladder
controller. Independent computations use rational probabilities.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import comb,ceil,log2,gcd

def simple(P,E):
    # sum of masses of paths ending by choosing the designated exit
    # action, visiting no internal state twice, starting at 0
    def walk(s,S):
        return E[s]+sum(x*walk(i,S|{i}) for i,x in enumerate(P[s]) if i not in S)
    return walk(0,{0})
def within(P,E,H):
    v=list(E)
    for _ in range(H):
        v=[e+sum(x*y for x,y in zip(row,v)) for row,e in zip(P,E)]
    return v[0]
def erase():
    count=0;worst=F(0);noLoops=0
    rng=Random(288)
    for d in range(1,6):
        for _ in range(100):
            # P and Q have common positive internal transitions with
            # arbitrary tiny controller randomization, and 1/8 thinning.
            P=[];Q=[];E=[]
            for i in range(d):
                v=[rng.randrange(8) for j in range(d)]+[rng.randrange(2)]
                if i==d-1:v[-1]=1
                k=sum(v)+rng.randrange(1,5)
                row=[F(t,k) for t in v[:-1]]
                P.append(row);Q.append([x*F(rng.randrange(1,9),8) for x in row])
                E.append(F(v[-1],k))
            a=simple(P,E);b=simple(Q,E)
            assert b*8**(d-1)>=a
            for H in (0,1,2,4,8,20):
                r=within(P,E,H);f=sum(comb(H+1,s+1) for s in range(min(d-1,H)+1))
                assert r<=f*a and f<=F(H+1+d,d)**d*3**min(H+1,d)
                if a:
                    worst=max(worst,r/a);noLoops+=r==a
                count+=1
    return dict(tests=count,maxInflation=str(worst),unchanged=noLoops)

def phase(m,t):
    # Number of failures before exit in a counter with m successes.
    # One sample is taken first, then with probability m/t the counter
    # advances. A revealing sample terminates before the random update.
    assert m>=1 and t>=1
    if t<m:
        k=ceil(2*t)
        return F(k),F(1,2**k),2*(1-F(1,2**k)),k
    p=F(m,t)
    E=F(0);R=F(1);C=F(0)
    for _ in range(m):
        E=(1+p*E)/p
        C=(2+p*C)/(1+p)
        R=p*R/(1+p)
    assert E==t and C==2*(1-R) and R==F(m,m+t)**m
    return E,R,C,m

def game(j,m,t):
    # Integer ceilings avoid unmanageably long rational tables. At each
    # phase ceil(P_m(t)) is the next exposure. Relative overhead <= 2.
    cost=[F(0),F(0)];reach=[F(1),F(1)]
    table=[]
    for level in range(j,0,-1):
        e,q,c,sz=phase(m,t)
        assert q<=F(m,m+t)**m
        for world in (0,1):
            confirms=world==(level-1)%2
            cost[world]+=reach[world]*(c if confirms else e)
            reach[world]*=q if confirms else 1
            if level>1:cost[world]+=reach[world]
        table.append(dict(level=level,meanGoal=t,states=sz,log2Pass=log2(q.denominator)-log2(q.numerator)))
        t=ceil(F(m+t,m)**m)
    assert max(cost)<=2*table[0]['meanGoal']+6*j
    assert reach[0]*t<=2
    return dict(levels=j,perStage=m,topTarget=table[0]['meanGoal'],
                details=[dict(h,meanGoal=str(h['meanGoal'])) for h in table],
                log2InverseError=log2(reach[0].denominator)-log2(reach[0].numerator),
                expected=[float(y) for y in cost],nominalStateSum=sum(z['states'] for z in table))

def audit():
    cnt=0
    for m in range(1,17):
        for t in range(1,85):
            a,q,c,n=phase(m,t)
            assert a<=2*t and n<=2*m and q<=F(m,m+t)**m and c==2*(1-q)
            cnt+=1
    cases=[game(j,m,t) for j in range(1,5) for m in (1,2,4,8) for t in (2,8,32)]
    return dict(loopErasure=erase(),phaseChecks=cnt,controllers=cases)
if __name__=='__main__':
    y=audit()
    print(y['loopErasure'],y['phaseChecks'])
    for t in y['controllers'][11::12]:print(t)
