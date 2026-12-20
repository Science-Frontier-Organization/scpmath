"""F18-F19. All counts are integer masses. Compare single-pass
staircase witnesses with independent matchings of individual response types.
The first coordinate is threshold T, the second is 0,1,2 response type A.
"""
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter
from random import Random

def frechet():
    checks=0
    for n in range(10):
        rows={}
        for p in combinations_with_replacement(list(product((0,1),repeat=2)),n):
            a=sum(x for x,y in p);b=sum(y for x,y in p)
            rows.setdefault((a,b),set()).add(sum(x>y for x,y in p))
        for a,b in product(range(n+1),repeat=2):
            assert rows[a,b]==set(range(max(0,a-b),min(a,n-b)+1))
            checks+=1
        for a in range(n+1):
            assert {a-b for b in range(n+1)}==set(range(a-n,a+1))
    # All deterministic types. T_c=0 admitted everywhere, 1 in loose
    # and independently open, 2 only with reopen, 3 never admitted.
    types=0
    for t,u in product(range(4),repeat=2):
        for y in product((0,1),repeat=4):
            def value(s,c,o):
                g=(2 if o else 1-s)>=(t,u)[c]
                return y[2*c+g]
            D=[];I=[]
            for s in (0,1):
                a,b,c,d=[value(s,i,j) for i,j in [(0,0),(1,0),(0,1),(1,1)]]
                D.append(c-b);I.append(d+a-c-b)
            z0=(t==1)*(y[1]-y[0]);z1=(u==1)*(y[3]-y[2])
            assert D[1]-D[0]==z1 and I[1]-I[0]==z1-z0
            types+=1
    return dict(groupChecks=checks,individual=types)

def tables(P,n):
    return tuple((sum(t<=i and a!=0 for t,a in P),sum(t<=i and a==0 for t,a in P),
                 sum(t>i and a==2 for t,a in P)) for i in range(n))
def canonical(r,N):
    # t=n -> no opportunity. Return None iff assumptions within c fail.
    n=len(r);s,f,c=r[0];v=[(0,0)]*f+[(0,2)]*s
    for i,(x,y,z) in enumerate(r):
        if min(x,y,z,N-x-y-z)<0:return None
        if i:
            pieces=(y-f,x-s+z-c,c-z)
            if min(pieces)<0:return None
            for k,p in enumerate(pieces):v.extend([(i,k)]*p)
        s,f,c=x,y,z
    v.extend([(n,2)]*c+[(n,0)]*(N-s-f-c))
    assert len(v)==N and tables(v,n)==tuple(r)
    return v

def difference(P,Q):
    return tuple([x-u,y-v,z-w] for (x,y,z),(u,v,w) in zip(P,Q))
def allcuts(P,Q):
    A=difference(P,Q);n=len(A)
    return {(l,m,u):A[m][0]+A[m][2]+(A[l][1] if l>=0 else 0)-
            (A[u][2] if u<n else 0)
            for m in range(n) for l in range(-1,m+1) for u in range(m,n+1)}
def scan(P,Q):
    A=difference(P,Q)
    best=peak=0;left=None
    for s,f,c in A:
        peak=max(peak,f)
        # A[m][0]+A[m][2]+peak, outputting the running best start at m.
        v=s+c+peak
        left=v if left is None else max(left,v)
        best=max(best,left-c)
    return max(best,left)
def eta(P,Q,obs=True):
    if not obs:return scan([x[:2]+(0,) for x in P],[x[:2]+(0,) for x in Q])
    return scan(P,Q)
def bad(a,b):
    return a[0]<b[0] or a[1]>b[1]
def match(P,Q):
    # Unconstrained maximum matching, no probability cut formula used.
    a,b=sorted(P),sorted(Q)
    assignment={}
    def assign(i,seen):
        for j,v in enumerate(b):
            if j not in seen and not bad(a[i],v):
                seen.add(j)
                if j not in assignment or assign(assignment[j],seen):
                    assignment[j]=i
                    return True
        return False
    return sum(not assign(i,set()) for i in range(len(a)))

def exhaustive(n,N):
    alltypes=list(product(range(n+1),range(3)))
    observed={};hidden={};cc=0
    for r in combinations_with_replacement(alltypes,N):
        p=tables(r,n);u=canonical(p,N)
        # The projected order for the two unused counterfactuals.
        normal=tuple(sorted((t,2 if t==0 and a==1 else 0 if t==n and a==1 else a) for t,a in r))
        assert normal==tuple(sorted(u))
        observed[p]=normal
        m=tuple((x,y,0) for x,y,z in p)
        hidden.setdefault(m,set()).add(normal)
    compact={}
    for p,a in observed.items():
        for q,b in observed.items():
            over=min(sum(bad(u,v) for u,v in zip(a,perm)) for perm in permutations(b))
            z=eta(p,q)
            assert z==over==max(0,max(allcuts(p,q).values()))
            if n<=2:assert z==match(a,b)
            k=tuple(tuple((x,y,0) for x,y,z in r) for r in [p,q])
            compact[k]=min(over,compact.get(k,N))
            cc+=1
    for (p,q),v in compact.items():
        assert v==eta(p,q,False)
        if n<=3:assert v==match(canonical(p,N),canonical(q,N))
    assert len(compact)==len(hidden)**2
    return dict(levels=n,units=N,fullLaws=len(observed),fullPairs=cc,
       acceptedOnlyPairs=len(compact))

def example():
    A=((0,0),(1,1),(2,0),(2,2),(3,1))
    B=((0,2),(0,2),(1,0),(2,1),(3,2))
    p,q=tables(A,3),tables(B,3)
    z=allcuts(p,q)
    assert [i for i,t in z.items() if t>0]==[(0,1,2)] and len(z)==25
    assert match(A,B)==eta(p,q)==1 and eta(p,q,False)==0
    for j in combinations(range(3),2):
        a,b=[tuple(r[i] for i in j) for r in (p,q)]
        assert not match(canonical(a,5),canonical(b,5))
    s,t=((0,1,0),(1,1,0)),((1,0,0),(1,1,0))
    assert eta(s,t,False)==1 and all(eta([x],[y],False)==0 for x,y in zip(s,t))
    return dict(full=[p,q],levels3=[(k,v) for k,v in z.items()],units=5,hidden=[s,t],
                hiddenUnits=2)
def feasibleCounts():
    # Enumerate all 3-level tables for two equal-mass units. Every table
    # satisfying the inequalities is regenerated by its computed types.
    vals=[r for r in product(range(3),repeat=3) if sum(r)<=2]
    complete={tables(r,3) for r in combinations_with_replacement(list(product(range(4),range(3))),2)}
    count=0
    for p in product(vals,repeat=3):
        assert (canonical(p,2)!=None)==(p in complete);count+=1
    return dict(total=count,valid=len(complete))
def audit():
    rng=Random(4912);freq=Counter();dims=0
    for n in [2,3,5,8,15,35]:
        for _ in range(240):
            N=rng.randrange(1,20)
            a,b=[[(rng.randrange(n+1),rng.randrange(3)) for i in range(N)] for j in range(2)]
            p,q=tables(a,n),tables(b,n)
            u,v=canonical(p,N),canonical(q,N)
            f=eta(p,q);g=eta(p,q,False)
            assert g<=f==match(u,v)<=match(a,b)
            assert g==match(canonical([(x,y,0) for x,y,z in p],N),canonical([(x,y,0) for x,y,z in q],N))
            freq['strict' if g<f else 'tied']+=1;dims+=n
    return dict(IV=frechet(),small=[exhaustive(*e) for e in [(2,3),(3,2),(4,2)]],
          within=feasibleCounts(),random=dict(freq),totalLevels=dims,example=example())

if __name__=='__main__':print(audit())
