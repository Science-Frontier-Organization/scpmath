"""Exhaustion and independent verification of the marked trajectory argument.
No asymptotic inference from finite data. All graphs ordered; no randomness.
"""
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod
from functools import cache
import json

if not __debug__:
    raise SystemExit('enable assertions')


def words(k,n):
    last=k*n+1
    for downs in combinations(range(1,last+1),n):
        d=set(downs)
        w=[1-k if i in d else 1 for i in range(1,last+1)]
        h=0
        for x in w:
            h+=x
            if h<1:
                break
        else:
            assert h==1
            yield tuple(w)


def skeleton(k,w):
    # Stack trees store child positions, descendant leaf slots with distances,
    # starting position, and the currently available options at each leaf.
    before=[0]
    stack=[]
    parents={}
    leaves={}
    opts={}
    start={}
    for t,x in enumerate(w,1):
        if x>0:
            opts[t]=tuple(before)
            start[t]=t
            leaves[t]=[(t,0)]
        else:
            p=stack[-k:]
            del stack[-k:]
            before.append(t)
            parents[t]=tuple(p)
            leaves[t]=[(s,1+d) for u in p for s,d in leaves[u]]
            start[t]=start[p[0]]
        stack.append(t)
    assert len(stack)==1
    return parents,leaves,opts,start


def traj(v,leaves,opts):
    if v==0:
        yield (),0
        return
    for s,h in leaves[v]:
        for prev in opts[s]:
            for earlier,d in traj(prev,leaves,opts):
                yield earlier+(s,v),d+h


def merged(p,lists,opts,start,last,w):
    # Sum over all formal tuples, independently of graphs.
    count=overlap=rejected=tuples=0
    dyad=[1]
    while dyad[-1]*2<=last:
        dyad.append(dyad[-1]*2)
    for chosen in product(lists,repeat=p):
        tuples+=1
        targets={}
        marks=set()
        n=0
        for times,dep in chosen:
            prev=0
            for s,v in zip(times[::2],times[1::2]):
                if targets.setdefault(s,prev)!=prev:
                    break
                marks.update((s,v))
                prev=v
                n+=1
            else:
                continue
            rejected+=1
            break
        else:
            overlap+=int(n!=len(targets))
            count+=prod(len(c) for t,c in opts.items() if t not in targets)
            for a in dyad:
                s=v=0
                old=a-1
                for t in sorted(i for i in marks if a<=i<2*a):
                    if t in targets:
                        s+=1
                    else:
                        v+=1
                        assert start[t]<=old
                        need=1
                        for j in range(t,old,-1):
                            need-=w[j-1]
                            assert need>0
                    old=t
                assert v<=s+p
    return (count,tuples,overlap,rejected)


def colorings(k,parents,opts,ptr):
    # Check minimality of a complete colored DFA by direct residual sets.
    # Child order is the fixed alphabet. Also compute count and max word length.
    m=0
    for marks in product([0,1],repeat=len(parents)):
        residual={0:frozenset()}
        seen={residual[0]}
        for v,flag in zip(parents,marks):
            a={()} if flag else set()
            for i,t in enumerate(parents[v]):
                a.update((i,)+u for u in residual[ptr.get(t,t)])
            R=frozenset(a)
            if R in seen:
                break
            residual[v]=R
            seen.add(R)
        else:
            m+=1
            yield len(R),max(map(len,R))


def exact(k,n,pmax,dfa=False):
    stat=Counter()
    graph_mom=[0]*(pmax+1)
    list_mom=[0]*(pmax+1)
    for w in words(k,n):
        last=len(w)
        pa,ls,opts,start=skeleton(k,w)
        m=prod(map(len,opts.values()))
        assert m<=factorial(n)**(k-1)
        lists=list(traj(last,ls,opts))
        assert len({row[0] for row in lists})==len(lists)
        total=comp=local_weight=0
        for ptrs in product(*opts.values()):
            total+=1
            ptr=dict(zip(opts,ptrs))
            shape={0:()}
            count={0:1}
            height={0:0}
            rank={0:0}
            code=set()
            tilts={0:1}
            for v,ch in pa.items():
                kids=tuple(ptr.get(s,s) for s in ch)
                shape[v]=tuple(shape[t] for t in kids)
                code.add(kids)
                count[v]=sum(count[t] for t in kids)
                height[v]=1+max(height[t] for t in kids)
                a,b=sorted((rank[t] for t in kids),reverse=True)[:2]
                rank[v]=a+int(a==b)
                tilts[v]=2*sum(tilts[t] for t in kids)
                assert 2**rank[v]<=count[v] and height[v]<=n
            L=count[last]
            local_weight+=tilts[last]
            unique=(len(set(shape.values()))==n+1)
            assert unique==(len(code)==n)
            comp+=int(unique)
            stat['expanded_leaves']+=L
            stat['compacted_expanded_leaves']+=L*int(unique)
            stat['height']+=height[last]
            stat['HS']+=rank[last]
            for p in range(1,pmax+1):
                graph_mom[p]+=L**p
            if dfa:
                accepted=list(colorings(k,pa,opts,ptr))
                if unique:
                    assert len(accepted)==2**(n-1)
                stat['minimal_DFAs']+=len(accepted)
                for z,h in accepted:
                    assert n*z*(k-1)>=L-1>=(k-1)*z
                    assert h==height[last]-1
        assert m==total and comp*n>=total
        assert local_weight==sum((2**dep)*prod(len(c) for t,c in opts.items()
                                               if t not in row[::2]) for row,dep in lists)
        stat['skeletons']+=1
        stat['relaxed']+=total
        stat['compacted']+=comp
        for p in range(1,pmax+1):
            v,t,bad,reject=merged(p,lists,opts,start,last,w)
            list_mom[p]+=v
            stat['tuples']+=t
            stat['shared_leaf']+=bad
            stat['incompatible']+=reject
    assert graph_mom==list_mom
    return dict(k=k,n=n,moments=graph_mom[1:],statistics=dict(stat))


def record_test(k,n):
    checks=0
    for w in words(k,n):
        last=len(w)
        pa,ls,opts,start=skeleton(k,w)
        y=[0]
        for j in w:
            y.append(y[-1]+j)
        for u,t in combinations(range(1,last+1),2):
            low=min(y[u-1:t+1])
            old=None
            for v in range(t+1,last+1):
                if y[v]<low:
                    low=y[v]
                    assert v in pa and start[v]<=u
                    assert old is None or start[v]<=start[old]
                    old=v
                    checks+=1
    return dict(k=k,n=n,all_record_inclusions=checks)


def suffixes(k,m):
    # Independent suffix survival and changing depths, exact multinomial values.
    from math import comb
    b=k-1
    total=checks=0
    state=Counter({1:F(1)})
    for t in range(1,m+1):
        next_state=Counter()
        for h,w in state.items():
            next_state[h-1]+=w*F(b,k)
            next_state[h+b]+=w*F(1,k)
        goal=F(0)
        if t%k==1:
            j=(t-1)//k
            goal=F(comb(t,j)*b**(t-j),t*k**t)
        assert next_state.pop(0,0)==goal
        total+=goal
        assert sum(next_state.values())==1-total
        state=next_state
        checks+=1
    return checks


if __name__=='__main__':
    cases=[(2,1,3,True),(2,2,3,True),(2,3,3,True),(2,4,3,True),
           (2,5,2,True),(2,6,2,False),(3,2,3,True),(3,3,3,True),
           (3,4,2,True),(4,2,3,True),(4,3,2,True)]
    print(json.dumps(dict(cases=[exact(*x) for x in cases],
          records=[record_test(k,n) for k,n in [(2,8),(3,5),(4,4)]],
          cyclic=[suffixes(k,100) for k in range(2,7)]),indent=2,sort_keys=True))
