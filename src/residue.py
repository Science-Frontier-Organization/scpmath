"""Finite certificates for the terminal channel, with p unrestricted in (0,1).
Outputs never represent sample counts. Residues are used to exclude equality
of exact distributions. No floating point or external algebra packages.
"""
from fractions import Fraction as F
from erasure import P,Q,law,morph,peel,family,step,decode

def prefix_closure(mod,r):
    # Reduction of the normalized law; 1+r is a unit whenever r is even.
    keep=pow(1+r,-1,mod)
    miss=(r*keep)%mod
    def act(v,s):
        return tuple(i%mod for i in morph(v,s,keep,miss))
    return act

def bitpoly(v,s):
    # F_2[r]/r^3, coefficient i in bit i. Not Z/8Z.
    for ch in s:
        n=[(x<<1)&7 for x in v]
        for i,x in enumerate(v):
            n[max(0,min(16,i+step(ch)))]^=x
        v=n
    return tuple(v)

def powers(act,kind):
    A=frozenset([law('')])
    seen={};stats=[]
    while A not in seen:
        k=len(seen)
        seen[A]=k
        S,T=[{act(x,s[:5]) for x in A} for s in (P,Q)]
        u,v=[sorted({x[15] for x in z}) for z in (S,T)]
        if kind=='coeff':
            assert u==[2] and v==([0] if k==0 else [6])
        else:
            assert S.isdisjoint(T)
        stats.append([k,len(A),len(S),len(T),len(S&T),not bool(set(u)&set(v))])
        A=frozenset(act(x,s) for x in A for s in (P,Q))
        assert len(seen)<=50
    return dict(start=seen[A],period=len(seen)-seen[A],steps=stats)

def union_closure():
    act=prefix_closure(16,2)
    A={law('')};sizes=[]
    while True:
        sizes.append(len(A))
        B=A|{act(x,s) for x in A for s in (P,Q)}
        if A==B:break
        A=B
    u,v=[sorted({act(x,s[:5])[15] for x in A}) for s in (P,Q)]
    assert u==[2,6] and v==[10,12,14] and len(A)==33
    return dict(sizes=sizes,P=u,Q=v)

def single():
    def end(y,s):
        return morph(tuple(int(i==y) for i in range(17)),s,1,0).index(1)
    result=[]
    for s in (P,Q):
        vals=[end(10,s[:j]+s[j+1:]) for j in range(7)]
        hits=[j+1 for j in range(5) if end(10,s[:j]+s[j+1:5])==15]
        back=[y for y in range(17) if end(y,s[:5])==15]
        result.append(dict(singleOmit=vals,insideHits=hits,fromState=back))
        assert end(10,s)==10 and vals.count(14)==1 and max(vals)==14
        assert all(end(y,s)<14 for y in range(17))
    assert result[0]['insideHits']==[5] and result[1]['insideHits']==[1,4]
    assert result[0]['fromState']==[] and result[1]['fromState']==[14,15,16]
    return result

def rational_decode(v,m,a,b):
    # Input a,b positive coprime. Law supplied as integer counts over (a+b)^n.
    if b<=a:return decode(v,m,a,b)
    v=peel(v,P,a,b)
    code=''
    for k in range(m,0,-1):
        v=peel(v,P[5:],a,b)
        n=7*k-2
        if b==2:
            x=(v[15]*pow((a+b)**n,-1,16))%16
            assert x in (2,6,10,12,14)
            j=int(x not in (2,6))
        else:
            assert v[15]%b==0
            x=((v[15]//b)*pow(a**(n-1),-1,b))%b
            j=int(x!=1)
            assert x==(1 if j==0 else (2 if k==1 else 3))%b
        code=str(j)+code
        v=peel(v,(P,Q)[j][:5],a,b)
    assert v==law('',a,b)
    return code

def audit():
    tests=[]
    for a,b,m in [(1,2,9),(1,3,8),(2,3,7),(3,4,7),(2,5,6),
                  (3,7,6),(1,100,6),(17,983,6)]:
        for j in range(1<<m):
            code=f'{j:0{m}b}'
            v=law(family(code),a,b)
            assert rational_decode(v,m,a,b)==code
        tests.append(dict(rate=str(F(a,a+b)),m=m,words=1<<m))
    return dict(single=single(),union16=union_closure(),coefficients=powers(bitpoly,'coeff'),
                columnOrder=['precedingBlocks','prefixes','P','Q','overlap','slot15Separates'],
                mod64={str(r):powers(prefix_closure(64,r),'mod') for r in range(6,64,8)},
                extraRationals=tests)
if __name__=='__main__':
    z=audit()
    print(z['union16'],z['single'],z['extraRationals'])
    for r,p in z['mod64'].items(): print(r,p['start'],p['period'],p['steps'][-1])
