"""Finite checks of H1, H5, J2, Y1, Bdy2/4, F3 and Rg2. Only Python stdlib."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import comb
from random import Random
import json
SEED=202612221152
rng=Random(SEED)
if not __debug__:
    raise SystemExit("enable assertions")


def masks(n):
    return range(1<<n)


def subsets(a):
    s=a
    while True:
        yield s
        if not s:
            return
        s=(s-1)&a


def pos_neg(p):
    plus=minus=0
    for a in p:
        if a>0:
            plus|=1<<(a-1)
        elif a<0:
            minus|=1<<(-1-a)
    return plus,minus


def accepts(terms,x,T=-1):
    return any(not p&~x and not z&T&x for p,z in terms)


def allpaths(n,E):
    def dfs(v,ids):
        if v==n-1:
            yield ids
            return
        for i,(a,b,_) in enumerate(E):
            if v==a:
                assert b>a
                yield from dfs(b,ids+(i,))
    return tuple(dfs(0,()))


def diamond():
    # s -> v on x or z ~v, then v -> t on v or w, plus z v w.
    # Letter x=1, z=2, v=3, w=4. The merged state is 2.
    E=((0,2,1),(0,1,2),(1,2,-3),(2,5,3),(2,5,4),
       (0,3,2),(3,4,3),(4,5,4))
    def f(x):
        a,b,c,d=tuple((x>>i)&1 for i in range(4))
        return bool((a and (c or d)) or (b and d))
    return 6,E,f


def check_core(n,E,f,b=4):
    allp=allpaths(n,E)
    terms=[pos_neg([E[i][2] for i in p]) for p in allp]
    assert all(accepts(terms,x)==f(x) for x in masks(b))
    H=[p&z for p,z in terms if not f(p)]
    assert all(H)
    for T in masks(b):
        ok=all(accepts(terms,x,T)==f(x) for x in masks(b))
        assert ok==all(e&T for e in H)
    essential=[]
    private=[]
    for i,e in enumerate(E):
        if any(f(x) and not accepts([t for t,p in zip(terms,allp) if i not in p],x) for x in masks(b)):
            essential.append(i)
        if e[2]<0:
            loosen=[pos_neg([E[j][2] if i!=j else 0 for j in p]) for p in allp]
            if any(accepts(loosen,x) and not f(x) for x in masks(b)):
                assert any(i in p and not f(s) and s&z==1<<(-1-e[2]) and
                           s&z2==0 for p,(s,z),(_,z2) in zip(allp,terms,loosen))
                private.append(i)
    return len(allp),len(H),len(essential),len(private)


def boundary(n,E,f,free):
    paths=allpaths(n,E)
    A=[0]*n
    D=[0]*n
    def pos(p):
        return pos_neg([E[i][2] for i in p])[0]
    def neg(p):
        return pos_neg([E[i][2] for i in p if i in free])[1]
    def steps(p):
        return (0,)+tuple(E[i][1] for i in p)
    for p in paths:
        for j,v in enumerate(steps(p)):
            A[v]|=neg(p[:j])
            D[v]|=neg(p[j:])
    actual={}
    for x in masks(4):
        if not f(x):
            continue
        pool=[]
        for p in paths:
            plus,minus=pos_neg([E[i][2] for i in p])
            if not plus&~x and not x&minus:
                pool.append(p)
        actual[x]=rng.choice(pool)
    dictL=[set() for _ in range(n)]
    dictR=[set() for _ in range(n)]
    pairs=[[] for _ in range(n)]
    for p in actual.values():
        for j,v in enumerate(steps(p)):
            u,w=p[:j],p[j:]
            dictL[v].add(pos(u)&D[v])
            dictR[v].add(pos(w)&A[v])
            pairs[v].append((set(u),set(w)))
    byedge=0
    for x in masks(4):
        reached={(0,0,r) for r in dictR[0]}
        for i,(v,w,a) in sorted(enumerate(E),key=lambda p:p[1][0]):
            z=pos((i,))
            if not accepts([pos_neg((a if i not in free else 0,))],x):
                continue
            for L,R2 in product(dictL[v],dictR[w]):
                L2=(L|z)&D[w]
                R=(R2|z)&A[v]
                if L2 not in dictL[w] or (v,L,R) not in reached or neg((i,))&(L|R2):
                    continue
                reached.add((w,L2,R2))
                byedge+=1
        assert any(w==n-1 and R==0 for w,L,R in reached)==f(x)
    # Greedy nonintersecting rectangles, then formula products of allowed edge sets.
    rect=[]
    for row in pairs:
        classes=[]
        for left,right in row:
            for l,r in classes:
                if not ((pos(l|left)&neg(r|right)) or (pos(r|right)&neg(l|left))):
                    l.update(left)
                    r.update(right)
                    break
            else:
                classes.append([left.copy(),right.copy()])
        rect.append([(frozenset(l),frozenset(r)) for l,r in classes])
    @lru_cache(None)
    def strings(u,v,allowed,h):
        S={(i,) for i in allowed if E[i][:2]==(u,v)}
        if u==v:
            S.add(())
        if h:
            for w in range(n):
                for R1,R2 in rect[w]:
                    if not (R1&allowed and R2&allowed):
                        continue
                    S.update(a+b for a in strings(u,w,R1&allowed,h-1)
                             for b in strings(w,v,R2&allowed,h-1))
        return S
    final=strings(0,n-1,frozenset(range(len(E))),(n-1).bit_length())
    assert set(actual.values())<=final<=set(paths)
    assert all(not pos(p)&neg(p) for p in final)
    out=[pos_neg([E[i][2] for i in p if i not in free]) for p in final]
    assert all(accepts(out,x)==f(x) for x in masks(4))
    return byedge,len(final),max(map(len,rect))


def paths():
    n,E,f=diamond()
    assert check_core(n,E,f)==(5,1,8,1)
    cnt=Counter()
    for _ in range(120):
        # Subdivide each edge with a repeated literal, a constant, or skip.
        e=[]
        trans={v:20*v for v in range(n)}
        for i,(a,b,l) in enumerate(E):
            if rng.randrange(2):
                v=trans[a]+i+1
                e.extend([(trans[a],v,l),(v,trans[b],rng.choice([0,l]))])
            else:
                e.append((trans[a],trans[b],l))
        nums=sorted({x for s,t,_ in e for x in (s,t)})
        e=tuple((nums.index(s),nums.index(t),a) for s,t,a in e)
        m=len(nums)
        p,h,t,z=check_core(m,e,f)
        free={i for i,row in enumerate(e) if row[2]<0 and rng.randrange(2)}
        edges,words,colors=boundary(m,e,f,free)
        cnt.update(dict(graphs=1,global_release_tests=16,paths=p,conflicts=h,
                        indispensable=t,private_guards=z,accepted_word_checks=words,
                        dictionary_steps=edges,rectangular_colors=colors))
    return cnt


def splice():
    n,E,f=diamond()
    out={}
    for t in range(4):
        d=t+1
        edges=[]
        for i in range(d):
            shift=i*(n-1)
            edges.extend((a+shift,b+shift,l) for a,b,l in E)
            edges.append((shift,shift+n-1,5+i))
        G=lambda x:f(x&15) or (x>>4)==(1<<d)-1
        p,h,ess,prv=check_core(d*(n-1)+1,edges,G,4+d)
        assert ess==len(edges) and prv==d
        # For a chosen path in every block, every safe unbroken factor
        # contains a true certificate. To test arbitrary changes, mark a
        # block by 1 if its projected x-support is false.
        blocks=[(pos_neg([E[e][2] for e in path])[0]) for path in allpaths(n,E)]
        seen=0
        for codes in product(blocks,repeat=d):
            if sum(not f(c) for c in codes)<=t:
                x=0
                for c in codes:
                    x|=c
                assert f(x)
                seen+=1
        out[t]=dict(paths=p,danger=h,necessary_edges=ess,private=prv,splice_checks=seen)
    return out


def j2():
    # Small 2-OR lifts of diamond. Check T(y) independent of representatives.
    n,E,f=diamond()
    base=[tuple(E[i][2] for i in p) for p in allpaths(n,E)]
    paths=[]
    for p in base:
        choices=[[(2*x-1,),(2*x,)] if x>0 else [(2*x+1,2*x)] for x in p]
        paths.extend(tuple(q for piece in union for q in piece) for union in product(*choices))
    stats=Counter()
    for y in masks(4):
        if f(y):
            continue
        family=set()
        def select(js):
            return sum(1<<(2*i+js[i]) for i in range(4))
        for js in product(range(2),repeat=4):
            J=select(js)
            Y=sum(3<<(2*i) for i in range(4) if y>>i&1)
            for path in paths:
                plus,minus=pos_neg(path)
                if not plus&~(Y&J):
                    assert plus&minus
                    family.add(plus&minus)
        for T in subsets(Y):
            if not all(e&T for e in family):
                continue
            stats['hitters']+=1
            for js in product(range(2),repeat=4):
                J=select(js)
                raised=T&J
                enabled=[(p,0) for p,z in map(pos_neg,paths) if not p&~J and not z&raised]
                assert not accepts(enabled,(Y&J)|raised)
                for v in masks(4):
                    lifted=sum(1<<(2*i+js[i]) for i in range(4) if v>>i&1)
                    assert not f(v) or accepts(enabled,lifted|raised)
                    stats['upper_checks']+=1
    return stats


def tables():
    # GEN3: other cells cannot influence first generation of 2 (source=0).
    addr=[(0,0),(0,1),(1,0),(1,1)]
    def gen(t):
        return t[0]==2 or (t[0]==1 and 2 in t[1:])
    universe=list(product(range(3),repeat=4))
    terms=[((0,2),)]+[((0,1),(i,2)) for i in (1,2,3)]
    totals=Counter()
    for _ in range(60):
        extra=[]
        for j in range(25):
            i=rng.randrange(4)
            k=rng.randrange(3)
            extra.append(((i,k),(i,(k+rng.choice([1,2]))%3))+
                         tuple((rng.randrange(4),rng.randrange(3)) for _ in range(2)))
        paths=terms+extra
        H=[]
        for p in paths:
            plus={(i,v) for i,v in p if v}
            M=dict(plus)
            if len(M)!=len(plus) or gen(tuple(M.get(i,0) for i in range(4))):
                continue
            C=set(M)&{i for i,v in p if v==0}
            assert C
            H.append(C)
        for h in masks(4):
            T={i for i in range(4) if h>>i&1}
            hit=all(C&T for C in H)
            bad=any(not gen(t) and any(all((not v and i not in T) or t[i]==v for i,v in p)
                                             for p in paths) for t in universe)
            assert hit!=bad
            totals['release_checks']+=1
        totals['families']+=1
    return totals


def marks():
    stats=Counter()
    for _ in range(280):
        n,k=rng.randrange(2,7),rng.randrange(1,6)
        E=[(rng.randrange(n),rng.randrange(n),rng.randrange(-1,k)) for _ in range(rng.randrange(1,16))]
        @lru_cache(None)
        def gate(u,v,W):
            if not W:
                reachable={u}
                for _ in range(n):
                    reachable.update([j for i,j,d in E if i in reachable])
                return v in reachable
            j=W.bit_count()
            for x,y,d in E:
                if d<0 or not W>>d&1:
                    continue
                rest=W^(1<<d)
                for A in subsets(rest):
                    if A.bit_count()==(j-1)//2 and gate(u,x,A) and gate(y,v,rest^A):
                        return True
            return False
        for u in range(n):
            seen,Q={(u,0)},[(u,0)]
            for x,Z in Q:
                for i,j,d in E:
                    if x!=i:
                        continue
                    U=Z|(1<<d if d>=0 else 0)
                    if (j,U) not in seen:
                        seen.add((j,U)); Q.append((j,U))
            for v,W in product(range(n),masks(k)):
                assert gate(u,v,W)==any(j==v and Z&W==W for j,Z in seen)
                stats['comparisons']+=1
                if u==v and W and gate(u,v,W):
                    stats['requires_walk']+=1
        stats['graphs']+=1
    return stats


if __name__=='__main__':
    print(json.dumps(dict(seed=SEED,global_and_local=paths(),marked=marks(),dual=j2(),
                          tables=tables(),splices=splice()),sort_keys=True,indent=2))
