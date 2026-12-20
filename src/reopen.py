"""F23. Query-independent sampling followed by fresh measurements.
Audit the deterministic protection argument and the two-phase mixture
bound separately. The finite examples have no role in the asymptotics.
"""
from collections import Counter
from fractions import Fraction as Q
from math import ceil
from random import Random
from sampling import Trial,winner,join,runs,bound
from ownership import family,legal,real
from opportunity import eta,tables

def groups(t,J,K):
    # Partition ordered J by its cheaper description, runs or public leaves.
    bylevel=runs(J)>t.M
    units=[];last=None
    for i in J:
        key=t.rep[i] if bylevel else (0 if last is None else last+int(i!=prev+1))
        if key!=last:units.append([])
        units[-1].append(i);last=key;prev=i
    a=min(K,len(units))
    return [[i for row in units[len(units)*j//a:len(units)*(j+1)//a] for i in row]
              for j in range(a)]

def allroles(t,J):
    z=None
    for node,subset in t.cover(J):
        part=t.cache[node] if subset is None else t.leaf(subset,t.leafD[node[1]])
        z=part if z is None else join(z,part)
    return z

def candidates(t,J,K):
    out=set()
    for a in groups(t,J,K):
        for v,pos in allroles(t,a).values():out.update(pos)
    assert out<=set(J) and 1<=len(out)<=10*K
    return sorted(out)

def verify(rng,p,q,J,K,e):
    t=Trial(p,q,e/16)
    A=groups(t,J,K)
    C=ceil(min(runs(J),t.M)/K)
    assert [i for a in A for i in a]==J and len(A)<=K
    for a in A:
        assert min(runs(a),len({t.rep[i] for i in a}))<=C
    u=[x[2]-y[2] for x,y in zip(p,q)]
    def value(I):return eta([p[i] for i in I],[q[i] for i in I])
    opt=value(J)
    # Find a witness with the true d_i (no merging); not given to algorithm.
    frozen=Trial(p,q,e/16)
    frozen.rep=list(range(len(p)))
    v,ids=winner(frozen.leaf(J,dict(enumerate(u))))
    assert opt==v
    t.build(lambda node,i:u[i])
    protected=set()
    for a in A:
        wit=set(a)&set(ids)
        if wit:
            # Protect all six tasks in this particular group. Easier than
            # recovering which omitted end role attained the tied maximum.
            for _,taken in allroles(t,a).values():protected|=t.protect(a,taken)
    assert all(c<=3*(4*C+18) for c in Counter(k for k,_ in protected).values())
    damaged=0
    def test(node,i):
        nonlocal damaged
        if node in protected:return u[i]+rng.choice([-1,1])*bound(t.e,node[0])
        damaged+=1
        return Q(rng.choice([-4,4]))
    t.build(test)
    I=candidates(t,J,K);v=value(I)
    assert 0<=opt-v<=3*e/8
    post=Trial([p[i] for i in I],[q[i] for i in I],e/2)
    post.build(lambda node,i:u[I[i]]+rng.choice([-1,1])*bound(post.e,node[0]))
    got,_=post.query(list(range(len(I))))
    assert abs(got-opt)<=e
    return len(I),damaged,(opt-v)/e,abs(got-opt)/e

def finite():
    rng=Random(57721)
    cnt=out=damage=shrunk=0
    worst=loss=0
    e=Q(1,128)
    for n in [1,2,4,9,17,43,77]:
        for mode in range(2):
            if mode:
                M=min(n,5);e=Q(1,128*M)
                p,q=family(n,M,[3*e*(i%2) for i in range(M)])
                p=[(s+i*e/20000,f,c-i*e/20000) for i,(s,f,c) in enumerate(p)]
                q=[(s+i*e/20000,f,c) for i,(s,f,c) in enumerate(q)]
            else:
                e=Q(1,128)
                p,q=[real(tables([(rng.randrange(n+1),rng.randrange(3))
                             for z in range(29)],n),29) for _ in (0,1)]
            legal(p);legal(q)
            for j in range(10):
                J=sorted(rng.sample(range(n),rng.randrange(1,n+1))) if j else list(range(n))
                K=1+j%4
                length,err,bias,delta=verify(rng,p,q,J,K,e)
                cnt+=1;out+=length;damage+=err;loss=max(loss,bias)
                shrunk+=length<len(J);worst=max(worst,delta)
    return dict(items=cnt,candidates=out,corruptions=damage,reduced=shrunk,
                reductionLoss=str(loss),endError=str(worst))

def transcripts(q,N,L=None,seed=1):
    # Binary tree. Under alternative i the first L probes at i (or all of
    # them if L is None) use the changed success probability q[i]+gap.
    m=len(q);gap=Q(1,32)
    def dfs(hist,prob,counts,lr,key):
        if len(hist)==N or (len(hist)>2 and hist.endswith('11')):
            yield hist,prob,counts,lr,key
            return
        arm=(key+len(hist))%m
        for b in (0,1):
            x=q[arm] if b else 1-q[arm]
            y=x+(gap if b else -gap)
            nc=counts[:];nc[arm]+=1;r=lr[:]
            if L is None or counts[arm]<L:r[arm]*=y/x
            yield from dfs(hist+str(b),prob*x,nc,r,2*key+b)
    return list(dfs('',Q(1),[0]*m,[Q(1)]*m,seed))

def probes(m,L):
    q=[Q(1,4)+Q(i,16*m) for i in range(m)]
    pre=transcripts(q,5,L);gap=Q(1,32)
    extra=tv=weighted=0
    moments=[Q(0)]*m;vis=[Q(0)]*m
    mass=0
    for h,p,n,Z,key in pre:
        # Query is fixed. Second tree may depend on every early observation.
        after=transcripts(q,3+key%3,seed=key)
        for i,u in enumerate(Z):
            dist=sum(a*abs(V[i]-1)/2 for _,a,_,V,_ in after)
            pulls=sum(a*c[i] for _,a,c,_,_ in after)
            assert dist**2<=8*gap**2*pulls
            weighted+=p*u*dist/m
            moments[i]+=p*u*u
            vis[i]+=p*pulls
        for _,a,_,V,_ in after:
            mass+=p*a*sum(u*v for u,v in zip(Z,V))/m
            tv+=p*a*abs(sum(u*(v-1) for u,v in zip(Z,V)))/(2*m)
    extra=sum(vis);cap=(1+16*gap**2)**L
    assert mass==1 and tv<=weighted and max(moments)<=cap
    assert weighted**2<=cap*8*gap**2*extra/m
    return dict(k=m,L=L,leaves=len(pre),R=str(extra),TV=str(tv),
                averagedConditionalTV=str(weighted))
def audit():
    return dict(optimization=finite(),trees=[probes(m,L)
            for m in (2,3,5,7) for L in (0,1,3)])
if __name__=='__main__':print(audit())
