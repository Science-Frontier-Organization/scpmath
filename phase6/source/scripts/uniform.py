"""Exact unranking of labelled prime implicants, no rejection of sampled structures.
Conventions for output vertices:
 RELGEN 1..N, fixed source 1 and sink N.
 Odd ordinary 1..2n. Odd bipartite 1..n and n+1..2n.
The given seed controls reproducible experiments. Mathematical uniformity refers to
a uniform integer rank, not to choosing a finite PRNG seed.
"""
from functools import cache
from math import comb, perm
from random import Random
from collections import Counter, deque
import argparse, json


def pick(parts,rank):
    if rank<0:
        raise ValueError("negative rank")
    for key,count in parts:
        if rank<count:
            return key,rank
        rank-=count
    raise ValueError("rank outside family")


def choose(xs,k,rank):
    # The selected set is returned in original order.
    if not 0<=rank<comb(len(xs),k):
        raise ValueError("bad subset rank")
    out,rest=[],[]
    for j,x in enumerate(xs):
        ways=comb(len(xs)-j-1,k-1) if k else 0
        if rank<ways:
            out.append(x)
            k-=1
        else:
            rest.append(x)
            rank-=ways
    return out,rest


def ordered(xs,k,rank):
    if not 0<=rank<perm(len(xs),k):
        raise ValueError("bad injection rank")
    pool=list(xs)
    for i in range(k):
        j,rank=divmod(rank,perm(len(pool)-1,k-i-1))
        yield pool.pop(j)


@cache
def tree_count(i,c):
    # i new internal nodes and c previously completed vertices.
    if i==0:
        return c
    return sum(tree_count(j,c)*tree_count(i-1-j,c+j) for j in range(i))


def rel_sizes(N):
    if N<2:
        raise ValueError("require N>=2")
    return [(i,perm(N-2,i-1)*tree_count(i,1)) for i in range(1,N)]


def rel_total(N):
    return sum(v for _,v in rel_sizes(N))


def rel_unrank(N,rank):
    i,r=pick(rel_sizes(N),rank)
    names,r=divmod(r,tree_count(i,1))
    it=iter([N]+list(ordered(range(2,N),i-1,names)))
    done=[1]
    rules=[]
    def go(n,code):
        c=len(done)
        if not n:
            return done[code]
        v=next(it)
        j,code=pick(((j,tree_count(j,c)*tree_count(n-1-j,c+j)) for j in range(n)),code)
        a,b=divmod(code,tree_count(n-1-j,c+j))
        x=go(j,a)
        y=go(n-1-j,b)
        rules.append((x,y,v))
        done.append(v)
        return v
    result=go(i,r)
    assert result==N
    return tuple(sorted(rules))


def rel_rank(N,rules):
    rows={v:(x,y) for x,y,v in rules}
    if len(rows)!=len(rules) or not (set(rows)<={*range(2,N+1)}):
        raise ValueError("bad heads")
    done=[1]
    visited=[]
    def walk(x):
        if x in done:
            return 0,done.index(x)
        if x in visited or x not in rows:
            raise ValueError("cycle or missing producer")
        c=len(done)
        visited.append(x)
        i,a=walk(rows[x][0])
        j,b=walk(rows[x][1])
        n=i+j+1
        offset=sum(tree_count(k,c)*tree_count(n-k-1,c+k) for k in range(i))
        done.append(x)
        return n,offset+a*tree_count(j,c+i)+b
    n,code=walk(N)
    if len(rows)!=n:
        raise ValueError("extraneous rule")
    names=0
    pool=list(range(2,N))
    for p,x in enumerate(visited[1:]):
        names+=pool.index(x)*perm(len(pool)-1,n-2-p)
        pool.remove(x)
    return sum(t for s,t in rel_sizes(N) if s<n)+names*tree_count(n,1)+code


@cache
def even_words(m,k):
    if k%2:
        return 0
    if m==0 or k==0:
        return int(k==0)
    return sum(comb(k,t)*even_words(m-1,k-t) for t in range(0,k+1,2))


def word(xs,k,r):
    ans=[None]*k
    free=list(range(k))
    for i,x in enumerate(xs):
        if not free:
            break
        m=len(xs)-1-i
        j=len(free)
        t,r=pick(((t,comb(j,t)*even_words(m,j-t)) for t in range(0,j+1,2)),r)
        q,r=divmod(r,even_words(m,j-t))
        used,free=choose(free,t,q)
        for y in used:
            ans[y]=x
    if free or r:
        raise ValueError("bad word rank")
    return ans


def decode(X,Y,a,b):
    # Remove the smallest current leaf. a stores neighbours in X, b in Y.
    sides={x:0 for x in X}
    sides.update({y:1 for y in Y})
    occ=Counter(a+b)
    queues=[deque(a),deque(b)]
    edges=[]
    while len(sides)>2:
        leaf=min(x for x in sides if not occ[x])
        which=1-sides[leaf] if Y else 0
        p=queues[which].popleft()
        assert p in sides and occ[p]>0
        edges.append(tuple(sorted((p,leaf))))
        occ[p]-=1
        del sides[leaf]
    assert not any(queues)
    edges.append(tuple(sorted(sides)))
    return edges


@cache
def plain(m):
    if not m:
        return 1
    return sum(x for _,x in plain_sizes(m))


def plain_sizes(m):
    for a in range(2,m+1,2):
        yield a,comb(m-1,a-1)*even_words(a,a-2)*plain(m-a)


def plain_unrank(n,rank):
    if n<1:
        raise ValueError("require n>=1")
    X=list(range(1,2*n+1))
    edges=[]
    while X:
        a,rank=pick(plain_sizes(len(X)),rank)
        z,rank=divmod(rank,plain(len(X)-a))
        s,c=divmod(z,even_words(a,a-2))
        A,rest=choose(X[1:],a-1,s)
        A=[X[0]]+A
        edges+=decode(A,[],word(A,a-2,c),[])
        X=rest
    return tuple(sorted(edges))


@cache
def bip(l,h):
    if not l or not h:
        return int(l==h==0)
    if (l+h)%2:
        return 0
    return sum(v for _,v in bip_sizes(l,h))


def bip_sizes(l,h):
    for a in range(1,l+1,2):
        for b in range(1,h+1,2):
            yield (a,b),comb(l-1,a-1)*comb(h,b)*even_words(a,b-1)*even_words(b,a-1)*bip(l-a,h-b)


def bip_unrank(n,rank):
    if n<1:
        raise ValueError("require n>=1")
    X,Y=list(range(1,n+1)),list(range(n+1,2*n+1))
    edges=[]
    while X:
        l,h=len(X),len(Y)
        (a,b),rank=pick(bip_sizes(l,h),rank)
        z,rank=divmod(rank,bip(l-a,h-b))
        z,d=divmod(z,even_words(b,a-1))
        z,c=divmod(z,even_words(a,b-1))
        u,v=divmod(z,comb(h,b))
        A,X2=choose(X[1:],a-1,u)
        A=[X[0]]+A
        B,Y2=choose(Y,b,v)
        edges+=decode(A,B,word(A,b-1,c),word(B,a-1,d))
        X,Y=X2,Y2
    assert not Y
    return tuple(sorted(edges))


def draw(mode,n,count,seed):
    if not __debug__:
        raise ValueError("do not disable assertions")
    if n<=0 or count<0:
        raise ValueError("require a positive size and nonnegative sample count")
    if mode=='gen':
        tot=rel_total(n)
        fn=rel_unrank
    elif mode=='odd':
        tot=plain(2*n)
        fn=plain_unrank
    elif mode=='bip':
        tot=bip(n,n)
        fn=bip_unrank
    else:
        raise ValueError(mode)
    rng=Random(seed)
    samples=[]
    for _ in range(count):
        i=rng.randrange(tot)
        samples.append(dict(rank=i,positive=fn(n,i)))
    return dict(family=mode,n=n,total=tot,seed=seed,samples=samples)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['gen','odd','bip'])
    p.add_argument('n',type=int)
    p.add_argument('--count',type=int,default=1)
    p.add_argument('--seed',type=int,default=202612221203)
    o=p.parse_args()
    print(json.dumps(draw(o.mode,o.n,o.count,o.seed),indent=2))
