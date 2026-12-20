"""F22. Selection of ranges using a report. Information is in nats.
The matrices below are synthetic, finite channels, not population data.
The theorem also covers private fresh randomization by the final decoder.
"""
from math import log,log1p,exp,expm1,isinf,inf
from fractions import Fraction as F
from itertools import product
from random import Random

def G(t,b,d):
    if not t:return b/d
    if isinf(t):return b
    if t*b>200:return b+log(1/d+(1-1/d)*exp(-t*b))/t
    return log1p(expm1(t*b)/d)/t

def upper(t,p,k):
    if not t:return p*log(k)
    if isinf(t):return log(k)
    return log1p(p*expm1(t*log(k)))/t

def div(u,v,t):
    # Single row of the joint relative density. For order 1+t>1
    # return the power sum for aggregation across rows.
    items=[(float(a),float(b)) for a,b in zip(u,v) if a]
    if isinf(t):return max(log(a/b) for a,b in items)
    if not t:return sum(a*log(a/b) for a,b in items)
    return sum(a*(a/b)**t for a,b in items)

def relative(weights,rows,base,t):
    values=[div(r,base,t) for r in rows]
    if isinf(t):return max(values)
    z=sum(float(w)*v for w,v in zip(weights,values))
    return z if not t else log(z)/t

def bin_cost(p,q,t):
    if not t or isinf(t):return div((p,1-p),(q,1-q),t)
    A=log(float(p))+t*log(float(p/q))
    B=log(float(1-p))+t*log(float((1-p)/(1-q)))
    return (max(A,B)+log1p(exp(-abs(A-B))))/t

def channel(q,p,weights,J):
    rows=[[(1-p)/q+p*int(i==j) for j in range(q)] for i in J]
    marginal=[sum(w*r[j] for w,r in zip(weights,rows)) for j in range(q)]
    assert sum(marginal)==1
    return rows,marginal

def finite(rng):
    ds=[F(1,2**j) for j in range(3,9)]
    tests=0;orders=[0,1/8,1/2,1,2,8,inf]
    for _ in range(96):
        q=rng.randrange(2,12);k=rng.randrange(2,13)
        w=[rng.randrange(1,20) for j in range(k)];w=[F(x,sum(w)) for x in w]
        # A bad median has conditional error > 1/2. The rare selector
        # chooses such a position when available.
        margins=[[F(rng.randrange(7),8) for j in range(q)] for i in range(k)]
        bad=[[x>F(1,2) for x in row] for row in margins]
        J=[row.index(True) if any(row) else 0 for row in bad]
        d=rng.choice(ds);p=6*d
        rows,marg=channel(q,p,w,J)
        danger=sum(v for v,row in zip(w,bad) if any(row))
        err=sum(v*sum(a*b for a,b in zip(x,r)) for v,r,x in zip(w,rows,margins))
        assert err>=p*danger/2
        fixed=sum(v*sum(a*b for a,b in zip(x,marg)) for v,x in zip(w,margins))
        assert 0<fixed<1 and 0<err<1
        for t in orders:
            uniform=relative(w,rows,[F(1,q)]*q,t)
            actual=relative(w,rows,marg,t)
            cap=upper(t,float(p),q)
            assert uniform<=cap+1e-10
            assert actual<=uniform-log(1-float(p))+1e-10
            assert bin_cost(err,fixed,t)<=actual+1e-10
            tests+=1
    return tests

def grid():
    cases=0;rare=0
    for t,b,d in product((0,1/128,1/8,1,8,32,inf),
                         (0,1/256,1/32,1/4,1,4,32),
                         (1/8,1/20,1/100,1/1024,1/1_000_000)):
        gain=G(t,b,d)
        assert b-1e-9<=gain<=b/d+1e-8
        if gain<650:
            q=d*exp(-gain-1)
            assert bin_cost(d,q,t)>=b-1e-9
            cases+=1
        if b>=48*d:
            p=6*d;r=G(t,b/2,p)
            assert r>=gain/12-1e-8
            if r<40 and (isinf(t) or r*t<600):
                k=max(1,int(exp(r)))
                assert upper(t,p,k)-log(1-p)<=b+1e-7
                rare+=1
        else:assert gain<=48+1e-7
    return [cases,rare]

def translate():
    # Enumerate all Boolean tables and witness groups. The later question
    # family uses <=q queries, each a union of at most h singletons.
    pairs=sets=0
    for q,h in product((1,2,3,4),(1,2,3)):
        k=8;size=min(k,q*h)
        for z in range(0,k-size+1,size):
            for bits in product(range(2),repeat=k):
                I=[j for j in range(z,z+size) if bits[j]==0]
                if not I:continue
                rows=[I[l:l+h] for l in range(0,len(I),h)]
                assert len(rows)<=q and not any(bits[j] for r in rows for j in r)
                for i in I:
                    alt=list(bits);alt[i]=1
                    assert sum(any(alt[j] for j in r) for r in rows)==1
                    pairs+=1
                sets+=1
    return dict(lists=sets,flips=pairs)

def illustration():
    ans=[]
    # A wrong question unique to each of k equiprobable reports.
    k=64;p=F(3,64);u=[F(1,k)]*k;rows,marg=channel(k,p,u,range(k))
    assert marg==u
    for t,label in [(0,'1'),(1,'2'),(inf,'infty')]:
        ans.append([label,round(relative(u,rows,marg,t),10)])
    return dict(q=k,rare=str(p),baseline=str(u[0]),selected=str(rows[0][0]),
        relativeNats=ans)

def audit():
    return dict(channels=finite(Random(271828)),grid=grid(),table=translate(),
        example=illustration(),natsOnly=True)
if __name__=='__main__':print(audit())
