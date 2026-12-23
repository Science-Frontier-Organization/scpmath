"""Small independent checks for PROFILES.md. No asymptotic parameter sizes simulated."""
import json
from math import comb
from random import Random
from collections import defaultdict
from itertools import combinations,product
from functools import reduce
from operator import xor

def rem(x,f):
    while x.bit_length()>=f.bit_length():
        x^=f<<(x.bit_length()-f.bit_length())
    return x

def mul(x,y):
    z=0
    while x:
        if x&1:z^=y
        y<<=1
        x>>=1
    return z

def binary_mod(m):
    return next(f for f in range(1<<m,2<<m)
        if all(rem(f,t) for t in range(2,2<<(m//2))))

def interpolation(g):
    checks=0
    for n in (2,6,18):
        for d in (1,2,5,9,16):
            m=(n*d+1).bit_length()
            q=2**m
            f=binary_mod(m)
            trin=(1<<n)|(1<<(n//2))|1
            def val(A,t):
                z=0
                for i in reversed(range(n)):
                    z=rem(mul(z,t),f)^((A>>i)&1)
                return z
            for _ in range(4):
                a=[g.randrange(1<<n) for _ in range(d)]
                x=g.randrange(1<<n)
                p=0
                for k in reversed(a):
                    p=mul(p,x)^k
                acc=[0]*(n*d)
                for u in range(1,q):
                    y=val(x,u)
                    v=0
                    for b in reversed(a):v=rem(mul(v,y),f)^val(b,u)
                    # Starting at exponent -(q-2), then walking down to zero.
                    z=rem(mul(v,u),f)
                    for j in reversed(range(q-1)):
                        if j<len(acc):acc[j]^=z
                        z=rem(mul(z,u),f)
                assert all(t in (0,1) for t in acc)
                assert sum(b<<j for j,b in enumerate(acc))==p
                red=0
                for j,b in enumerate(acc):
                    if b:
                        h=j%(3*n//2)
                        red^=(1<<h) if h<n else ((1<<(h-n))^(1<<(h-n//2)))
                assert red==rem(p,trin)
                checks+=1
    return checks

def incidence(g):
    checks=0
    for n in range(1,9):
        N=1<<n
        for _ in range(36):
            remaining=set(range(N))
            m=g.randint(1,n)
            cubes=[]
            for i in range(g.randint(1,N)):
                if not remaining:break
                x=g.choice(sorted(remaining))
                F=sum(1<<j for j in g.sample(range(n),g.randint(m,n)))
                cube={y for y in range(N) if not (y^x)&~F}
                choices=sorted((cube&remaining)-{x})
                D={x}|set(g.sample(choices,g.randint(0,min(len(choices),5))))
                remaining-=D
                cubes.append((cube,D))
            count=sum(len(D) for _,D in cubes)
            M=[sum(y in cube for cube,_ in cubes) for y in range(N)]
            for t in {0,m,g.randint(0,m)}:
                incoming=[0]*N
                r=0
                for cube,D in cubes:
                    for y in cube:
                        c=sum((y^x).bit_count()==t for x in D)
                        incoming[y]+=c
                        r=max(r,c)
                assert sum(incoming)>=count*comb(m,t)
                for y,v in enumerate(incoming):
                    assert v<=min(comb(n,t),r*M[y])
                    for p in [1,2,5,13]:
                        assert v**p<=comb(n,t)**(p-1)*r*M[y]
                        checks+=1
    return checks

def recovery():
    checks=0
    for p in range(1,7):
        for w in product(range(3),repeat=p):
            if not sum(w): continue
            for A in product(range(2),repeat=p):
                b=sum(a for a,c in zip(w,A) if not c)
                assert (b==0)==all(c for a,c in zip(w,A) if a)
                assert (sum(w)-b==0)==all(not c for a,c in zip(w,A) if a)
                checks+=1
    return checks

if __name__=='__main__':
    seed=202612222149
    g=Random(seed)
    print(json.dumps(dict(seed=seed,unreduced_polynomials=interpolation(g),
                     incidence_inequalities=incidence(g),recovered=recovery()),sort_keys=True,indent=2))
