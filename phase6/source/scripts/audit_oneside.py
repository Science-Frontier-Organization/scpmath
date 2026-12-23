"""Independently compare F3 frequency barriers, primal F2 degree and table searches."""
from itertools import product, combinations
from random import Random
from collections import Counter
import json

SEED=202612221932
R=Random(SEED)


def barrier(rows):
    # Work in residual coordinates directly; enumerate the full connected component.
    n=len(rows)
    zero=(0,)*n
    target=zero[:-1]+(1,)
    moves=[]
    for v,l in enumerate(rows):
        moves.extend([tuple(((int(i==v)-c)*a)%3 for i,c in enumerate(l+(0,)*(n-v)))
                      for a in (1,2)])
    for k in range(1,n+1):
        q=[zero]
        found=set(q)
        for p in q:
            if p==target:
                return k
            for move in moves:
                r=tuple((a+b)%3 for a,b in zip(p,move))
                if sum(a!=0 for a in r)<=k and r not in found:
                    found.add(r)
                    q.append(r)
    raise AssertionError


def degree(rows):
    # Primal truth-table Gaussian elimination. Neither characters nor moves are used.
    n=len(rows)
    space=list(product(range(3),repeat=n))
    const=(1<<len(space))-1
    raw=[]
    for v,l in enumerate(rows):
        coord={i for i,a in enumerate(l) if a}|{v}
        bad=[j for j,z in enumerate(space) if z[v]!=sum(a*b for a,b in zip(z,l))%3]
        raw.append((coord,bad))
    raw.append(({n-1},[j for j,z in enumerate(space) if z[-1]!=1]))
    piv={}
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            for coord,bad in raw:
                if not coord.issubset(S):
                    continue
                f={}
                for j in bad:
                    key=tuple(space[j][u] for u in S)
                    f[key]=f.get(key,0)|(1<<j)
                for a in f.values():
                    while a:
                        p=a.bit_length()
                        if p not in piv:
                            piv[p]=a
                            break
                        a^=piv[p]
        a=const
        while a and a.bit_length() in piv:
            a^=piv[a.bit_length()]
        if not a:
            return k
    raise AssertionError


def systems():
    data=Counter()
    terminal_one=False
    for n in range(1,7):
        systems=(product(*(product(range(3),repeat=i) for i in range(n))) if n<=4 else
                 (tuple(tuple(R.randrange(3) for j in range(i)) for i in range(n))
                  for _ in range(64 if n==5 else 20)))
        for rows in systems:
            b=barrier(rows)
            d=degree(rows)
            assert d>=b-1
            if d==b-1:
                terminal_one=True
            data[n,b,d]+=1
    return dict(n=len(list(data)), instances=sum(data.values()), attained_plus_one=terminal_one,
                histogram={str(k):v for k,v in sorted(data.items())})


def table(Ps,fs,y):
    a={}
    for v,par in enumerate(Ps):
        for row in product(range(2),repeat=len(par)):
            key=sum((x^y[u])<<j for j,(x,u) in enumerate(zip(row,par)))
            a[v,row]=y[v]^(fs[v]>>key&1)
    return a


def active(Ps,label):
    return {(v,tuple(label[i] for i in p)):label[v] for v,p in enumerate(Ps)}


def evaluate(Ps,data):
    x=[]
    for v,p in enumerate(Ps):
        x.append(data[v,tuple(x[i] for i in p)])
    return tuple(x)


def protocol():
    total=0
    mismatch=0
    joint_failures=0
    Ps=[(),(),(0,1),(1,2)]
    it=list(product(range(2),repeat=3))
    for a,b in product(range(0,16,2),repeat=2):
        fs=(0,0,a,b)
        for x0,y0 in product(it,it):
            x,y=x0+(1,),y0+(0,)
            X,Y=table(Ps,fs,x),table(Ps,fs,y)
            assert evaluate(Ps,X)==x and evaluate(Ps,Y)==y
            s=tuple(a^b for a,b in zip(x,y))
            bad={v for v,p in enumerate(Ps) if s[v]!=(fs[v]>>sum(s[i]<<j for j,i in enumerate(p))&1)}
            assert bad
            A=Y|active(Ps,x)
            B=X|active(Ps,y)
            assert evaluate(Ps,A)==x and evaluate(Ps,B)==y
            for pos,neg in [(A,Y),(X,B)]:
                actual={v for v,p in pos if pos[v,p]!=neg[v,p]}
                assert bad==actual
                mismatch+=len(actual)
                total+=1
            for v,p in X:
                if X[v,p]!=Y[v,p] and v not in bad:
                    joint_failures+=1
    assert joint_failures>0
    return dict(coordinated=total, differing_actual_cells=mismatch,
                two_independent_reference_bad_cells=joint_failures)


def examples():
    # 2 copies with independent off-table completions and one corrupted copy.
    Ps=[(),(),(0,1)]
    f=(0,0,8)
    pairs=0
    counter=0
    for x0 in product(range(2),repeat=2):
        x=x0+(1,)
        for y0 in product(range(2),repeat=2):
            y=y0+(0,)
            neg=table(Ps,f,y)
            on=active(Ps,x)
            free=[i for i in neg if i not in on]
            for vals in product(range(2), repeat=len(free)):
                changes=dict(zip(free,vals))
                first=neg|changes
                assert evaluate(Ps,first|on)==x
                assert evaluate(Ps,neg)==y
                assert not (evaluate(Ps,first)[-1] and evaluate(Ps,neg)[-1])
                if evaluate(Ps,first)[-1]:
                    counter+=1
                assert all(i in on for i in (first|on) if first[i]!=(first|on)[i])
                pairs+=1
    assert counter
    return dict(pairs=pairs, both_copies_patched_positive=counter)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(seed=SEED, min_width=systems(), local=protocol(), repair=examples()),indent=2))
