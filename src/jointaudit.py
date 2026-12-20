"""F24. Column groups, adaptive posterior, and a shared audit question.
All probabilities, likelihoods and moment checks are rational.
Numerical loops test finite ingredients, not minimax optimality.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod
from sampling import Trial,join,runs
from ownership import family,legal,real
from opportunity import eta,tables

def positions(T):
    return {i for value,row in T.values() for i in row}
def coarse(t,D,J,L,e,rng):
    # Pre-fit each chunk once, choosing near-tied paths by noisy scores.
    # Query stage concatenates full chunks. Partial leaves retain candidates
    # per role from public data only.
    chunks=[];keys=set(J)
    for j in range(0,t.M,L):
        leaves=t.blocks[j:j+L]
        idx=list(range(leaves[0][0],leaves[-1][1]))
        val={t.rep[i]:D[t.rep[i]]+rng.choice([-1,1])*e/256 for i in idx}
        chunks.append((idx,t.leaf(idx,val),leaves))
    out=set();current=None;parts=full=boundary=0
    for idx,T,leaves in chunks:
        if all(i in keys for i in idx):
            if current is None:full+=1;current=T
            else:current=join(current,T)
        else:
            if current is not None:out|=positions(current);current=None
            if any(i in keys for i in idx):parts+=1
            for l,r in leaves:
                subset=[i for i in range(l,r) if i in keys]
                if subset:
                    boundary+=1
                    out|=positions(t.leaf(subset,{l:0}))
    if current is not None:out|=positions(current)
    h=runs(J)
    assert full<=h and parts<=2*h and boundary<=2*h*L
    assert out and out<=keys and len(out)<=10*(h+2*h*L)
    return sorted(out),parts,full

def role_best(T):
    return max([(0,1,())]+[(v,a,z) for (a,b),(v,z) in T.items() if a<=1<b])

def confirm(t,pair,noise,D):
    # Witness tuple includes the omitted-role decision as well as indices.
    def fresh(entry):
        _,a,row=entry
        assert len(row)<=3
        return t.score({t.rep[i]:D[t.rep[i]]+noise(t.rep[i]) for i in row})(a,row)
    return min(1,max(0,*[fresh(x) for x in pair]))

def audit_candidates():
    rng=Random(2818);n=60
    count=shrank=checked=0;bias=worst=0
    for kind in range(4):
        e=Q(1,128)
        if kind==0:
            p,q=[real(tables([(rng.randrange(n+1),rng.randrange(3))
                           for _ in range(180)],n),180) for _ in (0,1)]
        else:
            k=(8,16,60)[kind-1]
            e=Q(1,128*k)
            p,q=family(n,k,[e*rng.randrange(300)/100 for _ in range(k)])
            p=[(s+i*e/20000,f,c-i*e/20000) for i,(s,f,c) in enumerate(p)]
            q=[(s+i*e/20000,f,c) for i,(s,f,c) in enumerate(q)]
        legal(p);legal(q)
        t=Trial(p,q,e/64);d=[x[2]-y[2] for x,y in zip(p,q)]
        ref=Trial(p,q,e/64);ref.rep=list(range(n))
        for j in range(24):
            P=sorted(rng.sample(range(n+1),2*(1+j%5)))
            J=[i for a,b in zip(P[::2],P[1::2]) for i in range(a,b)]
            I,partial,full=coarse(t,d,J,1+j%8,e,rng)
            count+=1;shrank+=len(I)<len(J)
            best=role_best(ref.leaf(J,dict(enumerate(d))))
            assert best[0]==eta([p[i] for i in J],[q[i] for i in J])
            candidate=role_best(ref.leaf(I,dict(enumerate(d))))
            assert 0<=best[0]-candidate[0]<=e/4
            bias=max(bias,(best[0]-candidate[0])/e)
            # One proposal was made with arbitrarily inflated scores.
            bad=role_best(ref.leaf(J,{i:rng.choice([-100,100]) for i in J}))
            for good in (candidate,best):
                for pair in [(good,bad),(bad,good)]:
                    value=confirm(ref,pair,lambda i:rng.choice([-1,1])*e/16,d)
                    worst=max(worst,abs(value-best[0])/e)
                    assert abs(value-best[0])<=e
                    checked+=1
    return dict(rangeQueries=count,setsReduced=shrank,invalidScores=checked,
                worstLoss=str(bias),finalError=str(worst))

def posterior(M,r,N,zero):
    # Enumerate complete binary decisions, stopping on a suffix of two 1s.
    X=list(product(range(r+1),repeat=M))
    base=[zero]+[(1-zero)/r]*r
    prior={x:prod(base[v] for v in x) for x in X}
    assert sum(prior.values())==1
    mass=0;checks=edges=filtered=leaves=0
    def recurse(trace,Qx,V,key):
        nonlocal mass,checks,edges,filtered,leaves
        if len(trace)<N and not (len(trace)>=3 and trace.endswith('11')):
            g=(key+len(trace))%M;a=1+(key//M)%r
            for bit in range(2):
                def p(y):
                    z=Q(3,4) if y==a else Q(1,4)
                    return z if bit else 1-z
                # Row-wise Bayes update and joint enumeration use
                # independent representations and independent normalization.
                z=V[:];z[g]=[v*p(i) for i,v in enumerate(V[g])]
                tot=sum(z[g]);z[g]=[v/tot for v in z[g]]
                recurse(trace+str(bit),{x:v*p(x[g]) for x,v in Qx.items()},
                        z,2*key+bit*5+1)
            return
        leaves+=1;m=sum(Qx.values());mass+=m
        law={x:v/m for x,v in Qx.items()}
        assert all(law[x]==prod(v[b] for v,b in zip(V,x)) for x in X)
        threshold2=(zero*r/(1-zero))**2*M
        live={(g,i):V[g][0]/V[g][i] for g in range(M)
                   for i in range(1,r+1) if (V[g][0]/V[g][i])**2<=threshold2}
        filtered+=M*r-len(live)
        W={x:sum((live.get(t,0) for t in enumerate(x)),Q(0))/(M*r) for x in X}
        mean=sum(law[x]*W[x] for x in X)
        var=sum(law[x]*(W[x]-mean)**2 for x in X)
        assert mean<=1 and var**2<=threshold2/(M*r)**2
        for a in (2,3,5):
            bad={x for x in X if (sum((j+1)*v for j,v in enumerate(x))+key)%a==0}
            into=sum(law[y]*W[y] for y in bad)
            left=Q(0)
            for x in X:
                for g,i in live:
                    if x[g]:continue
                    y=x[:g]+(i,)+x[g+1:]
                    if y in bad:left+=law[x]/(M*r)
                    edges+=1
            assert left==into
            b=sum((law[y] for y in bad),Q(0))
            assert (into-b*mean)**2<=var*b*(1-b)
            checks+=1
    recurse('',prior,[base for _ in range(M)],0)
    assert mass==1
    return dict(M=M,r=r,depth=N,empty=str(zero),leaves=leaves,
        identities=checks,removed=filtered,edgeTests=edges)

def lists(P,t,r):
    # Includes whole empty microblocks, and one item for each present
    # microblock. Flipping one bit preserves a common query by construction.
    def family(x,j):
        group=list(range(j*t,(j+1)*t))
        z=[g for g in group if not x[g]]
        def points(G):return tuple(sorted(i for g in G for i in range(g*r,(g+1)*r)))
        return ([points(z)] if z else [])+[points(z+[g]) for g in group if x[g]]
    tests=0
    for x in product(range(r+1),repeat=P*t):
        for j in range(P):
            A=family(x,j)
            assert len(A)<=t+1 and all(runs(J)<=t for J in A)
            for g in range(j*t,(j+1)*t):
                if x[g]:continue
                J=A[0]
                for i in range(1,r+1):
                    y=x[:g]+(i,)+x[g+1:]
                    assert J in family(y,j)
                    assert not any(x[k//r]==1+k%r for k in J)
                    assert sum(y[k//r]==1+k%r for k in J)==1
                    tests+=1
    return tests
def audit():
    return dict(posterior=[posterior(m,r,6,z) for m,r in ((2,3),(3,2),(4,1))
                for z in (Q(99,100),Q(2,3))],shared=sum(lists(*args)
                for args in [(1,3,3),(2,2,2),(3,2,1),(2,3,2)]),
                selection=audit_candidates())
if __name__=='__main__':print(audit())
