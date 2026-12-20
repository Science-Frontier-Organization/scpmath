"""Rational space exponents for one-way evaluation of fixed synchronous
partial Boolean relations. Each column is (starts-group, payload-bit).
At the bottom only the payload bit remains. At a query column the paired
flags are (starts-group, selects-group, selects-flat-cell).
Rows and queries have the SAME number of columns at every level.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random
from shocks import gamma

def route(p,q):
    assert 1<=p<=q
    if p==q:return ''
    if 2*p<=q:return 'L'+route(p,q-p)
    return 'R'+route(2*p-q,p)

def exponent(t):
    if not t:return F(1)
    x=exponent(t[1:])
    return x/(1+x) if t[0]=='L' else 1/(2-x)

def split(word):
    idx=[i for i,z in enumerate(word) if z[0][0]]
    assert idx and idx[0]==0
    return [word[i:j] for i,j in zip(idx,idx[1:]+[len(word)])]

def low(t):
    return tuple(v[1:] for v in t)

def canonical(p,q,r,bits,j):
    """m=r**p bits; query j independent of all their values."""
    assert len(bits)==r**p and 0<=j<len(bits)
    if p==q:
        return tuple((z,) for z in bits),tuple((int(i==j),) for i in range(len(bits)))
    xs=[];ys=[]
    left=2*p<=q
    count=r**(p if left else q-p)
    size=r**(q-p if left else p)
    chunk=r**(2*p-q) if not left else 1
    for h in range(count):
        if left:
            x,y=canonical(p,q-p,r,bits,j)
            selected=h==j
        else:
            x,y=canonical(2*p-q,p,r,bits[h*chunk:(h+1)*chunk],j%chunk)
            selected=h==j//chunk
        assert len(x)==len(y)==size
        for i,(u,v) in enumerate(zip(x,y)):
            xs.append(((int(i==0),bits[h] if left else bits[i]),)+u)
            ys.append(((int(i==0),int(i==0 and selected),int(not left and i==j)),)+v)
    return tuple(xs),tuple(ys)

def answer(t,x,y):
    """Recursive parsing of the same regular relation, for an independent check."""
    assert len(x)==len(y)>0
    if not t:
        out=[u[0] for u,v in zip(x,y) if v[0]]
        return out[0] if len(out)==1 else None
    if any(any(a[0]!=b[0] for a,b in zip(u[:-1],v[:-1])) or (not v[0][0] and v[0][1]) for u,v in zip(x,y)):return None
    if not x[0][0][0]:return None
    X,Y=split(x),split(y)
    got=set()
    if sum(b[0][0][1] for b in Y)!=1:return None
    for a,b in zip(X,Y):
        sel=b[0][0][1]
        reads=[u[0][1] for u,v in zip(a,b) if v[0][2]]
        if t[0]=='L':
            if reads:return None
            if sel:got.add(a[0][0][1])
            got.add(answer(t[1:],low(a),low(b)))
        else:
            if len(reads)!=1:return None
            got.add(reads[0])
            if sel:got.add(answer(t[1:],low(a),low(b)))
    return next(iter(got)) if len(got)==1 else None

class Check:
    """Deterministic streaming verifier. Registers hold flags in finite
    alphabets only. A child verifier is reused, once per group."""
    def __init__(self,t):
        self.t=t
        self.started=False
        self.bad=False
        self.chosen=False
        self.bit=None
        self.sel=False
        self.flat=None
        self.c=None
    def take(self,b):
        if b is None or (self.bit is not None and self.bit!=b):self.bad=True
        else:self.bit=b
    def end_group(self):
        if self.t[0]=='R':self.take(self.flat)
        if self.t[0]=='L' or self.sel:self.take(self.c.done())
    def push(self,x,y):
        if self.bad:return
        if not self.t:
            self.started=True
            if y[0]:
                if self.chosen:self.bad=True
                self.chosen=True
                self.take(x[0])
            return
        start,b=x[0]
        same,choose,pick=y[0]
        if start!=same or (not start and (choose or not self.started)):
            self.bad=True
            return
        if start:
            if self.started:self.end_group()
            if choose and self.chosen:self.bad=True
            self.c=Check(self.t[1:])
            self.sel=bool(choose)
            self.chosen|=self.sel
            self.started=True
            self.flat=None
            if self.sel and self.t[0]=='L':self.take(b)
        if pick:
            if self.t[0]=='L' or self.flat is not None:self.bad=True
            self.flat=b
        self.c.push(x[1:],y[1:])
    def done(self):
        if not self.started or not self.chosen:return None
        if self.t:self.end_group()
        return None if self.bad else self.bit

def stream(t,x,y):
    if len(x)!=len(y):return None
    c=Check(t)
    for a,b in zip(x,y):
        if any(u[0]!=v[0] for u,v in zip(a[:-1],b[:-1])):return None
        c.push(a,b)
    return c.done()

def encode(t,x):
    """No query at encoding time. The decoder obtains boundaries in a valid q."""
    if not t:return ''.join(str(a[0]) for a in x)
    X=split(x)
    if t[0]=='L':
        allmsg=''.join(str(a[0][0][1]) for a in X)
    else:
        allmsg=''.join(encode(t[1:],low(a)) for a in X)
    j=min(range(len(X)),key=lambda i:len(X[i]))
    short=gamma(j+1)+(encode(t[1:],low(X[j])) if t[0]=='L' else ''.join(str(u[0][1]) for u in X[j]))
    return '0'+allmsg if len(allmsg)<=len(short) else '1'+short

def decode(t,y,message):
    """A valid R-query may leave the lower markers in unselected groups
    meaningless. Parse codes there using only public boundary flags."""
    p=0
    def get(m):
        nonlocal p
        w=message[p:p+m]
        p+=m
        assert len(w)==m
        return w
    def readgamma():
        k=0
        while get(1)=='0':k+=1
        return int('1'+get(k),2)
    def read(t,y,active):
        if not t:
            w=get(len(y))
            return int(w[next(i for i,z in enumerate(y) if z[0])]) if active else None
        Y=split(y)
        if get(1)=='1':
            part=Y[readgamma()-1]
            if t[0]=='L':return read(t[1:],low(part),active)
            w=get(len(part))
            return int(w[next(i for i,z in enumerate(part) if z[0][2])]) if active else None
        if t[0]=='L':
            w=get(len(Y))
            return int(w[next(i for i,b in enumerate(Y) if b[0][0][1])]) if active else None
        out=None
        for b in Y:
            z=read(t[1:],low(b),active and bool(b[0][0][1]))
            if z is not None:out=z
        return out
    result=read(t,y,True)
    assert p==len(message)
    return result

def randomcase(t,n,rng,desired=None):
    if not t:
        payload=[rng.randrange(2) for _ in range(n)]
        p=rng.randrange(n)
        if desired is not None:payload[p]=desired
        return tuple((b,) for b in payload),tuple((int(i==p),) for i in range(n))
    starts=[0]+[k for k in range(1,n) if rng.random()<rng.choice([.1,.5,.8])]
    sel=rng.randrange(len(starts))
    if desired is None:desired=rng.randrange(2)
    xx=[];yy=[]
    for j,(k,r) in enumerate(zip(starts,starts[1:]+[n])):
        x,y=randomcase(t[1:],r-k,rng,desired if t[0]=='L' or j==sel else None)
        flat=rng.randrange(len(x)) if t[0]=='R' else -1
        for i,(u,v) in enumerate(zip(x,y)):
            payload=desired if i==flat or (t[0]=='L' and i==0 and j==sel) else rng.randrange(2)
            xx.append(((int(i==0),payload),)+u)
            if t[0]=='R' and j!=sel:v=tuple((p[0],rng.randrange(2),rng.randrange(2)) for p in v[:-1])+(rng.randrange(2),)
            yy.append(((int(i==0),int(i==0 and j==sel),int(i==flat)),)+v)
    return tuple(xx),tuple(yy)

def audit():
    rng=Random(20261220)
    samples=[]
    for p,q in [(1,1),(1,2),(1,3),(2,3),(1,4),(3,4),(2,5),(3,5),(4,5),(3,7),(4,7),(5,8)]:
        t=route(p,q)
        assert exponent(t)==F(p,q)
        r=2
        m=r**p
        n=r**q
        if m<=8 and n<=32:rows=list(product((0,1),repeat=m))
        else:rows=[tuple(rng.randrange(2) for _ in range(m)) for j in range(4)]
        queries=[None]*m
        codes=set()
        for data in rows:
            word=None
            for i,bit in enumerate(data):
                x,y=canonical(p,q,r,data,i)
                if word is None:
                    word=x
                    code=encode(t,x)
                    assert code not in codes
                    codes.add(code)
                assert len(x)==len(y)==n and word==x
                if queries[i] is None:queries[i]=y
                assert queries[i]==y and stream(t,x,y)==answer(t,x,y)==decode(t,y,code)==bit
        samples.append(dict(p=p,q=q,route=t,n=n,encodedBits=m,rows=len(rows),probes=m*len(rows),
                            maxCode=max(map(len,codes))))
    good=bad=0
    for s in ('L','R','LR','RL','LL','RR','LRL','RLR'):
        for _ in range(100):
            x,y=randomcase(s,rng.randrange(1,50),rng)
            value=answer(s,x,y)
            assert value is not None and value==stream(s,x,y)==decode(s,y,encode(s,x))
            good+=1
            k=rng.randrange(len(y));w=list(y[k]);j=rng.randrange(len(w))
            if j==len(s):w[j]=1-w[j]
            else:
                v=list(w[j]);a=rng.randrange(3);v[a]=1-v[a];w[j]=tuple(v)
            altered=y[:k]+(tuple(w),)+y[k+1:]
            answer0=answer(s,x,altered)
            assert stream(s,x,altered)==answer0
            if answer0 is not None:assert answer0==decode(s,altered,encode(s,x))
            else:bad+=1
    checks=sum(1 for q in range(1,61) for p in range(1,q+1) if gcd(p,q)==1 and exponent(route(p,q))==F(p,q))
    assert checks==sum(gcd(p,q)==1 for q in range(1,61) for p in range(1,q+1))
    return dict(samples=samples,canonicalTests=sum(s['probes'] for s in samples),
                randomLegal=good,mutants=good,mutantsIllegal=bad,checkedRoutes=checks)
if __name__=='__main__':print(audit())
