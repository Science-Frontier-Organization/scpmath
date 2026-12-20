"""Bernoulli retention with only the terminal clipped value observed.
No numerical simulation enters identification: integer probabilities scaled
by (retain + omit)^n, exact terminal distribution and exact inverse.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import log2
P,Q='-+++-+-','-++-++-'
def family(code):
    return ''.join((P,Q)[int(c)] for c in code)+P
def step(c):return 3 if c=='+' else -4

def apply(v,delta,a,b):
    nxt=[b*x for x in v]
    for i,x in enumerate(v):nxt[max(0,min(len(v)-1,i+delta))]+=a*x
    return tuple(nxt)
def morph(v,s,a,b):
    for c in s:v=apply(v,step(c),a,b)
    return v
def law(s,a=1,b=1):
    return morph(tuple(int(i==10) for i in range(17)),s,a,b)
def invert(v,d,a,b):
    n=len(v); rem=list(v);out=[0]*n
    for i in (range(n) if d>0 else reversed(range(n))):
        j=max(0,min(n-1,i+d))
        diag=a+b if i==j else b
        assert rem[i]>=0 and rem[i]%diag==0
        out[i]=rem[i]//diag
        if i!=j:rem[j]-=a*out[i]
    return tuple(out)
def peel(v,s,a,b):
    for c in reversed(s):v=invert(v,step(c),a,b)
    return v
def decode(v,m,a,b):
    v=peel(v,P,a,b)
    code=''
    for _ in range(m):
        v=peel(v,P[5:],a,b)
        test=sum((-b)**j*a**(5-j)*v[3*j] for j in range(6))
        bit=int(test<=0)
        code=str(bit)+code
        v=peel(v,(P,Q)[bit][:5],a,b)
    assert v==law('',a,b)
    return code

def symbolic():
    # Check polynomial identities coefficient by coefficient in r=b/a.
    tested=0
    for a in range(2,13):
        for b in range(a+1,2*a):
            for m in range(3,12,2):
                W=(m-1)*a+b
                def y(x,d):return min(W,max(0,x+d))
                for s in range(W+1):
                    for d,e in ((a,-b),(-b,a)):
                        q=Counter()
                        for c,f in product((0,1),repeat=2):
                            x=y(y(s,d*c),e*f)
                            if x%a==0:
                                j=x//a
                                q[j+2-c-f]+=(-1)**j
                        g=Counter()
                        if a==d:
                            if s<b:
                                g[1]+=1;g[0]+=int(s<=b-a)
                            elif s>W-a:
                                g[m-1]+=1;g[m]+=int(s==W);g[m+2]-=int(s==m*a)
                        elif s==m*a:g[m+2]-=1
                        assert g==q
                        tested+=1
    return tested

def trace_masks(s):
    cnt=Counter()
    for mask in range(1<<len(s)):
        x=10
        for i,c in enumerate(s):
            if mask>>i&1:x=min(16,max(0,x+step(c)))
        cnt[x]+=1
    return tuple(cnt[i] for i in range(17))

def audit():
    poly=symbolic()
    assert all(law(s)==trace_masks(s) for s in (P+P,Q+P))
    assert law(P+P,1,0)==law(Q+P,1,0)
    rate_tests=[];scans=[]
    for a,b,m in [(1,1,10),(2,1,7),(3,2,6),(7,1,6),(983,17,5)]:
        for x in range(1<<m):
            code=f'{x:0{m}b}'
            v=law(family(code),a,b)
            assert sum(v)==(a+b)**(7*(m+1))
            assert decode(v,m,a,b)==code
        rate_tests.append(dict(p=str(F(a,a+b)),m=m,decoded=1<<m))
    # Additional restricted probes are observations, not theorems.
    v=[law('')]
    for m in range(1,13):
        v=[morph(r,s,1,1) for r in v for s in (P,Q)]
        y=[morph(r,P,1,1) for r in v]
        cnt=[len({sum(row[k:]) for row in y}) for k in range(1,17)]
        means=len({sum(i*z for i,z in enumerate(r)) for r in y})
        scans.append(dict(m=m,words=len(y),byTailThreshold=cnt,means=means))
    decay=[]
    s,t=law(P),law(Q)
    for m in range(1,513):
        s=morph(s,P,1,1);t=morph(t,P,1,1)
        n=7*(m+1);tv=F(sum(abs(x-y) for x,y in zip(s,t)),2*(1<<n))
        assert tv>0
        if m&(m-1)==0:
            bound=(tv.denominator+3*tv.numerator-1)//(3*tv.numerator)
            # Triangular discrimination yields TV(P^N,Q^N)^2 <= N * triangular.
            tri=sum(F((x-y)**2,(x+y)*(1<<n)) for x,y in zip(s,t) if x+y)
            hbound=(tri.denominator+9*tri.numerator-1)//(9*tri.numerator)
            assert 2*tv*tv<=tri<=2*tv
            decay.append(dict(m=m,n=n,TV=f'{float(tv):.10g}',
                   triangular=f'{float(tri):.10g}',affinityLowerBound=str(hbound),
                   negLog2=round(log2(tv.denominator)-log2(tv.numerator),7),
                   sampleLowerBound=str(bound)))
    # Compute a uniform reset bound for each unedited one/two-block suffix.
    coeff=[]
    for k in (1,2):
        for codes in product('01',repeat=k):
            word=''.join([P,Q][int(i)] for i in codes)
            rows=[morph([int(i==j) for i in range(17)],word,1,1) for j in range(17)]
            delta=max(sum(abs(u-v) for u,v in zip(x,y)) for x in rows for y in rows)//2
            coeff.append(dict(blocks=''.join(codes),coefficient=str(F(delta,2**len(word)))))
    return dict(parameters='a:b = retain:omit, uniform over masks only at a=b',
       exactCoefficientCases=poly,bruteMasks=2*(1<<14),rightDecodes=rate_tests,
       halfSingleThresholdExploratory=scans,halfFirstBitVsSuffix=decay,
       dobrushin=coeff)
if __name__=='__main__':
    r=audit()
    print(r['exactCoefficientCases'],r['rightDecodes'])
    for x in r['halfFirstBitVsSuffix']:print(x)
    print(r['dobrushin'])
