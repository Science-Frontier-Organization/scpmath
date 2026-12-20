"""Separation experiments. Exact grid replay plus an independent Q(sqrt(2))
implementation for a family with no nonempty zero-sum positive/negative word."""
import itertools, math
from collections import Counter
from dataclasses import dataclass
from functools import total_ordering
from fractions import Fraction as F
from shocks import profile,run
P,Q='-+++-+-','-++-++-'
def word(a):
    return tuple({'+':3,'-':-4,'0':0}[s] for s in a)

def mixed(h,i):
    k=i*7
    assert h[k]=='-' and h[k+5]=='+'
    return h[:k]+'0'+h[k+1:k+5]+'0'+h[k+6:]

def arrays(h,w,z):
    t=word(h)
    return (profile(t,w,z),profile(tuple(-d for d in t),w,w-z))

def predict(w,z):
    # Both signs; upward is always identical. W<=9 precludes any mixed bit.
    return w<=8 or z<=max(4,w-5),max(4,w-8),min(w-5,z+1)

def discrete(mag):
    # Direct loop, no summaries or partial sums. Counts comparisons, not scalars.
    a,b=word(P+P),word(Q+P)
    rows=[]
    for w in (12,16,25):
        for sign in (1,-1):
            err=total=0
            seen=set()
            for z in range(4,w-5+1):
                for e in itertools.product((0,sign*mag),repeat=14):
                    x=y=z
                    for u,v,t in zip(a,b,e):
                        x+=u+t
                        y+=v+t
                        if x<0:x=0
                        elif x>w:x=w
                        if y<0:y=0
                        elif y>w:y=w
                    err+=int(x!=y)
                    total+=1
                    seen.add(x)
            rows.append(dict(w=w,sign=sign,zcount=w-8,mag=mag,pairs=total,errors=err,values=sorted(seen)))
    assert sum(r['pairs'] for r in rows)==950272 and not any(r['errors'] for r in rows)
    return rows

def boundaries():
    hits=bits=ident=valid=cases=0
    samples=[]
    # Avoid floating point even at the open lower endpoints.
    for w4 in list(range(1,57))+[64,65,72,81,100]:
        w=F(w4,4)
        for z4 in range(0,w4+1):
            z=F(z4,4)
            ss,lo,hi=predict(w,z)
            for m in (1,2,3):
                d={(r,s) for bs in itertools.product((P,Q),repeat=m)
                   for r,s in [arrays(''.join(bs)+P,w,z)]}
                up=len({t[0] for t in d})
                assert up==1 and (len(d)==1)==ss,(w,z,m,ss,up,len(d))
                pvals=set()
                qvals=set()
                for bs in itertools.product((P,Q),repeat=m):
                    h=''.join(bs)+P
                    for i,c in enumerate(bs):
                        y=run(word(mixed(h,i)),w,z)
                        (pvals if c==P else qvals).add(y)
                        bits+=1
                p,q=max(pvals),min(qvals)
                assert (p<q)==(lo<hi),(w,z,lo,hi,p,q)
                if lo<hi:
                    assert (p,q)==(lo,hi)
                    hits+=1
                if ss and lo<hi:valid+=1
                ident+=int(ss)
                cases+=1
                if (w4,z4) in [(32,32),(33,16),(33,17),(36,16),(37,16),(40,17),(48,24),(64,40),(64,45),(64,28)] and m==2:
                    samples.append(dict(w=str(w),z=str(z),classes=len(d),left=str(p),right=str(q)))
    return dict(parameters=cases,unidirectionalSingleton=ident,bitQueries=bits,readable=hits,joint=valid,selected=samples)

def encode_bits():
    m=10
    common=set()
    count=0
    for bs in itertools.product((P,Q),repeat=m):
        h=''.join(bs)+P
        common.add(arrays(h,16,10))
        for i,c in enumerate(bs):
            x=run(word(mixed(h,i)),16,10)
            assert x==(8 if c==P else 11)
            count+=1
    assert len(common)==1
    # All words using +3 and -4 of a given tail length.
    tails=[]
    for size in range(5):
        ok=[]
        for t in itertools.product('+-',repeat=size):
            u=''.join(t)
            if arrays(P+u,16,10)==arrays(Q+u,16,10):
                ok.append(u)
        tails.append(ok)
    assert tails==[[],[],[],[],['++--','-+++']]
    return dict(m=m,n=7*(m+1),answers=count,classes=len(common),shortTails=tails)

@total_ordering
@dataclass(frozen=True)
class Quad:
    """Exact quadratic real a+b sqrt(2). Coefficients are rational."""
    a:object=0
    b:object=0
    def __add__(self,v):
        v=lift(v)
        return Quad(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return Quad(-self.a,-self.b)
    def __sub__(self,v):return self+(-lift(v))
    def __rsub__(self,v):return lift(v)+(-self)
    def __mul__(self,k):
        k=lift(k)
        return Quad(self.a*k.a+2*self.b*k.b,self.a*k.b+self.b*k.a)
    __rmul__=__mul__
    def __truediv__(self,k):
        assert isinstance(k,int) and k
        return Quad(F(self.a,k),F(self.b,k))
    def sign(self):
        a,b=self.a,self.b
        if a>=0 and b>=0:return int(bool(a or b))
        if a<=0 and b<=0:return -1
        if a>0:return 1 if a*a>2*b*b else -1
        return 1 if 2*b*b>a*a else -1
    def __eq__(self,v):
        if not isinstance(v,(int,F,Quad)):return False
        w=lift(v)
        return self.a==w.a and self.b==w.b
    def __lt__(self,v):return (self-v).sign()<0
    def __hash__(self):return hash(self.a) if not self.b else hash((self.a,self.b))
    def __str__(self):
        if not self.b:return str(self.a)
        return f'{self.a}+({self.b})sqrt2'
def lift(x):
    if isinstance(x,Quad):return x
    assert isinstance(x,(int,F))
    return Quad(x,0)

def ceildiv(x,b):
    assert x>=0 and b>0
    k=0
    while k*b<x:k+=1
    return k

def design(a,b,m):
    """a>=b>0. Threshold and starting state do not depend on m or the bits."""
    a,b=map(lift,(a,b))
    assert a>=b>0
    rational=(a.a*b.b==a.b*b.a)
    W=5*(a+b)
    S=W-a+b
    y0=S if rational else S-b/4
    bits=[]
    shifts=[]
    A=[]
    B=[]
    y=y0
    def add(v):
        nonlocal y
        y+=v
        assert a<=y<=W
        A.append(v)
        B.append(v)
    def enter(last):
        nonlocal y
        times=0
        def allowed():
            if rational:return y==S
            if last:return S-b/8<y<=S
            return S-b/2<=y<=S-b/4
        while not allowed():
            k=ceildiv(y+a-S,b)
            for _ in range(k):add(-b)
            add(a)
            assert S-b<y<=S
            times+=1
            if times>10000:raise ArithmeticError('test resource bound')
        return times
    visits=[]
    for i in range(m):
        shifts.append(S-y)
        d=ceildiv(y+2*a-S,b)
        assert d>=2
        A.extend([-b,a,-b]+[-b]*(d-2)+[a])
        B.extend([-b,-b,a]+[-b]*(d-2)+[a])
        bits.append((len(A)-d-2,len(A)-1))
        y+=2*a-d*b
        assert S-b<y<=S
        visits.append(enter(i==m-1))
    r=S-y
    add(-b)
    add(a)
    assert y==W-r
    J=ceildiv(a+3*b/2,b)
    for _ in range(J):add(-b)
    assert y==W-J*b-r
    tau=W-J*b-a+3*b/4
    return A,B,bits,W,y0,tau,y,shifts,visits

def family():
    result=[]
    for a,b in [(1,1),(4,3),(9,2),(7,6),(Quad(0,1),1),(2,Quad(0,1)),(Quad(3,1),2),(Quad(5,-1),1)]:
        m=5
        A,B,I,W,x,tau,end,delta,vis=design(a,b,m)
        c=None
        for bits in itertools.product((0,1),repeat=m):
            d=A.copy()
            for v,(i,j) in zip(bits,I):
                if v:d[i:j+1]=B[i:j+1]
            assert run(d,W,x)==end
            pairs=(profile(d,W,x),profile([-v for v in d],W,W-x))
            if c is None:c=pairs
            assert c==pairs
            for h,(i,j) in enumerate(I):
                assert d[i]==-lift(b) and d[j]==lift(a)
                t=d.copy()
                t[i]=t[j]=0
                y=run(t,W,x)
                assert y==end-lift(a)+(lift(b) if bits[h] else delta[h])
                assert (y>=tau)==bool(bits[h])
                # exact reflection; reverse output convention for swapped step sizes
                assert run([-v for v in t],W,W-x)==W-y
        big=design(a,b,200)
        result.append(dict(a=str(a),b=str(b),W=str(W),x=str(x),tau=str(tau),end=str(end),
                           m=m,n=len(A),queries=m*(2**m),firstVisits=vis,n200=len(big[0]),maxVisits200=max(big[-1])))
    return result

def audit():
    return dict(discrete=[discrete(1),discrete(4)],boundary=boundaries(),bits=encode_bits(),ratios=family())
if __name__=='__main__':
    import json
    print(json.dumps(audit(),ensure_ascii=False))
