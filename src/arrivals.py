"""F15. Exact rational bounds for split first-arrival tables. Closed [0,1].
Input y=1 and y=0 sequences must count first arrivals relative to the
ENTIRE assigned group. Strict positivity tested with a cone boundary test.
"""
from fractions import Fraction as F
from math import comb
from itertools import product
from random import Random

def eliminate(M):
    """PSD iff every pivot is positive or a zero with a zero entire row.
    Return rank or -1, via exact rational Schur complements."""
    A=[list(map(F,row)) for row in M];n=len(A)
    rank=0
    for i in range(n):
        z=A[i][i]
        if z<0:return -1
        if z==0:
            if any(A[i][j] for j in range(i+1,n)):return -1
            continue
        rank+=1
        for a in range(i+1,n):
            for b in range(a,n):
                A[b][a]=A[a][b]=A[a][b]-A[i][b]*A[i][a]/z
    return rank

def matrix(v,size,coef):
    return [[sum(c*v[i+j+k] for k,c in enumerate(coef) if c) for j in range(size)]
                 for i in range(size)]
def PSD(v):
    """All square Hankel matrices, the first contains the mass at [0,0]."""
    n=len(v)-1;r=n//2
    if n%2:
        return matrix(v,r+1,(1,-1)),matrix(v,r+1,(0,1))
    return matrix(v,r+1,(1,)),matrix(v,r,(0,1,-1))

def minimum(A):
    # Leave the [0,0] corner until the end. The remaining pivot is
    # x minus the minimum compatible mass.
    B=[list(map(F,row)) for row in A]
    while len(B)>1:
        last=B[-1];d=last[-1]
        if d<0 or d==0 and any(last):return None
        n=len(B)-1
        B=[[B[i][j]-(last[i]*last[j]/d if d else 0) for j in range(n)] for i in range(n)]
    return -B[0][0]

def column(a):
    # m[k] = E[q^k times the corresponding outcome indicator].
    d=len(a)
    assert d
    a=list(map(F,a))
    v=[F(0)]+[sum((-1)**i*comb(k-1,i)*a[i] for i in range(k)) for k in range(1,d+1)]
    A,B=PSD(v)
    if eliminate(B)<0:return None
    L=minimum(A)
    if L is None or L<0:return None
    v[0]=L
    assert all(eliminate(p)>=0 for p in PSD(v))
    flow=PSD(v[1:])
    ranks=[eliminate(p) for p in flow]
    assert min(ranks)>=0
    return L,all(r==len(p) for r,p in zip(ranks,flow))

def bounds(p1,p0):
    if len(p1)!=len(p0) or not p1:raise ValueError('same positive length required')
    if any(s<0 for s in list(p1)+list(p0)) or sum(p1)+sum(p0)>1:return None
    y=column(p1);n=column(p0)
    if not y or not n or y[0]+n[0]>1:return None
    gap=1-y[0]-n[0]
    positive=None
    if gap==0 or y[1] or n[1]:
        positive=(y[0] if n[1] else 1-n[0], 1-n[0] if y[1] else y[0])
    return {'mean':(y[0],1-n[0]),'positiveOnly':positive,'free':(y[1],n[1]),
            'never':(F(0) if y[1] or n[1] else gap,gap)}

def generate(types,d):
    return [[sum(w*q*(1-q)**j*(r if y else 1-r) for w,q,r in types)
                for j in range(d)] for y in [True,False]]
def nonnegdiff(a):
    while a:
        if min(a)<0:return False
        a=[x-y for x,y in zip(a,a[1:])]
    return True
def show(x):
    if isinstance(x,dict):return {k:show(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [show(a) for a in x]
    if isinstance(x,F):return str(x)
    return x

def audit():
    tables=positive=boundary=identified=0
    rng=Random(52117)
    for d in range(1,10):
        for k in range(1,6):
            for _ in range(36):
                x=[(F(1,k),F(rng.randint(0,9),9),F(rng.randint(0,4),4)) for i in range(k)]
                z=bounds(*generate(x,d))
                mass=sum(w*r for w,q,r in x)
                zero=sum(w for w,q,r in x if not q)
                assert z and z['mean'][0]<=mass<=z['mean'][1]
                assert z['never'][0]<=zero<=z['never'][1]
                if not zero:
                    assert z['positiveOnly'] and z['positiveOnly'][0]<=mass<=z['positiveOnly'][1]
                    positive+=1
                if not any(z['free']):boundary+=1
                if d>=2*k+1:
                    assert z['never']==(zero,zero)
                    identified+=1
                tables+=1
    depthChecks=0
    for k in range(1,7):
        for endpoint,shared,haszero in product((False,True),repeat=3):
            n=k+int(haszero)
            x=[(F(1,n),F(i+1,k+int(not endpoint)),F(1,2) if shared else int(i%2)) for i in range(k)]
            if haszero:x.append((F(1,n),0,F(1,3)))
            sizes=[]
            for y in [True,False]:
                s={q for _,q,r in x if q and (r if y else 1-r)}
                sizes.append(2*len(s)-int(1 in s))
            for d in range(1,2*k+3):
                z=bounds(*generate(x,d))
                assert bool(z)
                D0=max(sizes)
                if haszero:
                    assert bool(z['positiveOnly'])==(d<=D0)
                    assert (z['never'][0]>0)==(d>D0)
                else:
                    assert (z['never'][1]==0)==(d>=D0)
                depthChecks+=1
    tested=passed=difference=0
    for a in product(range(7),repeat=4):
        a=[F(i,12) for i in a]
        if sum(a)>1:continue
        z=bounds(a,[F(0)]*4)
        if nonnegdiff(a):difference+=1
        if z:
            assert nonnegdiff(a)
            passed+=1
        tested+=1
    x=[(F(1,4),F(1,2),1),(F(1,2),F(1,2),0),(F(1,4),0,F(1,2))]
    rows={}
    for d in (1,2,3,4):
        a,b=generate(x,d);z=bounds(a,b)
        assert z['mean']==((F(1,8),F(3,4)) if d==1 else (F(1,4),F(1,2)))
        if d>=3:assert not z['positiveOnly'] and z['never']==(F(1,4),F(1,4))
        else:assert z['positiveOnly']
        rows[d]=dict(p1=a,p0=b,remaining=1-sum(a)-sum(b),bounds=z)
    a=[F(3,10),F(3,20),F(3,50)]
    assert nonnegdiff(a) and bounds(a,[0]*3) is None
    return show(dict(validDraws=tables,depthChecks=depthChecks,strictlyPositiveTruth=positive,bothBoundary=boundary,
                     finiteSupportExactTests=identified,fourRoundsGrid=tested,
                     satisfyBasicDifferences=difference,fullCompatible=passed,
                     failureOfDifferences=a,example=rows))
if __name__=='__main__':print(audit())
