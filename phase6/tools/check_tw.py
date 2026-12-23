"""Independent finite checks for TW. All arithmetic here is exact. CPython 3.12."""
from collections import Counter, deque
from itertools import permutations,combinations,product
from math import comb
from random import Random
import json

assert __debug__
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def scripts(N,d):
    """All choices allowed by W-b without knowing the chosen matching."""
    def walk(active,needed,hist):
        if needed&~active: return
        count=0
        earlier=0
        for v in bits(active):
            H=N[v]&active
            if H.bit_count()<=d: continue
            for u in bits(H):
                pair=(1<<u)|(1<<v)
                rest=active&~(earlier|(H&~(1<<u)))
                assert rest.bit_count()<=active.bit_count()-d
                yield from walk(rest,needed|pair,hist+((v,u),))
            earlier|=1<<v
            count+=1
        final=active&~earlier
        if needed&~final: return
        assert all((N[v]&final).bit_count()<=d for v in bits(final))
        yield (final,needed,hist)
    return list(walk((1<<len(N))-1,0,()))

def graph(k,mask):
    g=[0]*(2*k)
    for e in bits(mask):
        x,y=divmod(e,k)
        g[x]|=1<<(k+y);g[k+y]|=1<<x
    return g

def transcript_tests():
    out=[]
    for k in (2,3):
        count=Counter()
        for mask in range(1<<(k*k)):
            g=graph(k,mask)
            valid=[a for a in range(1<<(2*k)) if all((g[v]&a).bit_count()==1 for v in bits(a))]
            for d in range(1,k+1):
                sc=scripts(g,d)
                count['graph_threshold']+=1
                count['transcripts']+=len(sc)
                for a in valid:
                    fits=0
                    val=0
                    for c,t,h in sc:
                        if a&~c: continue
                        if not t&~a: fits+=1
                        u=t
                        while True:
                            if not a&u: val+=(-1)**u.bit_count()
                            if not u: break
                            u=(u-1)&t
                    assert fits==val==1
                    count['matched_terminal_sets']+=1
        out.append(dict(side=k,**count))
    return out

def segment_table(n,w,trans):
    """Compute all first-exit multiplicities, truncated at 2, by length iteration.
    Each edge of a configuration graph goes to an adjacent cell or to an exterior."""
    m=n*w
    ext=2*n
    exits=[[0]*ext for _ in range(m)]
    for rounds in range(2*m+3):
        nxt=[]
        for src in range(m):
            row=[0]*ext
            for v in trans[src]:
                if v>=m: row[v-m]+=1
                else:
                    for target,num in enumerate(exits[v]): row[target]+=num
            nxt.append([min(x,2) for x in row])
        if nxt==exits:break
        exits=nxt
    else: raise AssertionError('multiplicity fixed point failed')
    ans=[]
    unique={}
    for x in range(2*n):
        src=x if x<n else m-n+x-n
        row=exits[src];ans.append(row)
        for y,ways in enumerate(row):
            if ways!=1 or (x<n)==(y<n):continue
            at=src
            path=[]
            while at<m:
                assert at not in path
                path.append(at)
                choices=[v for v in trans[at] if (v==m+y if v>=m else exits[v][y])]
                assert len(choices)==1
                at=choices[0]
            assert at==m+y
            first={}
            for v in path:first.setdefault(v//n,v%n)
            assert len(first)==w
            unique[x,y]=first
    return ans,unique

def marks_test():
    rng=Random(202612222341)
    count=Counter()
    for n,w,trials in ((1,3,4**3),(2,2,16**4),(2,5,2500),(3,7,2500)):
        m=n*w
        for trial in range(trials):
            if w<=3:
                masks=[(trial>>(i*2*n))&((1<<(2*n))-1) for i in range(m)]
            else:
                masks=[sum((1<<i) for i in range(2*n) if rng.randrange(100)<rng.choice((15,22,35))) for _ in range(m)]
            trans=[]
            for i,mask in enumerate(masks):
                j=i//n
                left=(j-1)*n if j else m
                right=(j+1)*n if j<w-1 else m+n
                trans.append([left+v if v<n else right+v-n for v in bits(mask)])
            table,points=segment_table(n,w,trans)
            edges=sum(1<<(i*2*n+j) for i,row in enumerate(table) for j,v in enumerate(row) if v)
            N=graph(2*n,edges)
            r=[p for p in points if p[0]<n]
            l=[p for p in points if p[0]>=n]
            count['windows']+=1
            count['crossing_pairs']+=len(r)*len(l)
            for p,q in product(r,l):
                hits=[j for j in range(w) if points[p][j]==points[q][j]]
                assert len(hits)<=1
                if hits:
                    assert table[p[0]][q[1]] and table[q[0]][p[1]]
                    count['shared_marks']+=1
            if not (r and l):continue
            for d in (1,2):
                for active,_,_ in scripts(N,d):
                    keep=lambda p: (active>>p[0])&1 and (active>>(2*n+p[1]))&1
                    R=[p for p in r if keep(p)];L=[p for p in l if keep(p)]
                    tot=sum(len({points[p][j] for p in R}&{points[q][j] for q in L}) for j in range(w))
                    assert tot<=len(R)*d*d<=2*n*d**3
                    count['restricted_transcripts']+=1
    return dict(seed=202612222341,**count)

def rank(A,p):
    a=[list(r) for r in A]
    k=0
    for j in range(len(a[0])):
        i=next((s for s in range(k,len(a)) if a[s][j]%p),None)
        if i is None: continue
        a[k],a[i]=a[i],a[k]
        c=pow(a[k][j],-1,p)
        a[k]=[(x*c)%p for x in a[k]]
        for i in range(k+1,len(a)):
            if a[i][j]%p:
                a[i]=[(x-y*a[i][j])%p for x,y in zip(a[i],a[k])]
        k+=1
    return k

def cycle_matrix(k):
    def ok(x,y):
        z=0
        for i in range(k):
            z=y[x[z]]
            if not z:return int(i+1==k)
        raise AssertionError
    return [[ok(x,y) for x in permutations(range(k))] for y in permutations(range(k))]

def code_set(m):
    A=tuple((i+1)%m for i in range(m))+(m+1,m+2,m)
    B=[m,2,3,1]+list(range(4,m))+[0,None,None]
    def move(t,word):
        for b in word:
            if t is None: return None
            t=(A if b=='A' else B)[t]
        return t
    generators=['A','BB','B'+'A'*m+'B'*5]
    e=tuple(range(m))
    reps={e:''}
    todo=deque([e])
    while todo:
        t=todo.popleft()
        for w in generators:
            u=tuple(move(k,w) for k in t)
            assert all(i is None or i<m for i in u)
            assert len({i for i in u if i is not None})==sum(i is not None for i in u)
            if u not in reps:
                reps[u]=reps[t]+w
                todo.append(u)
    assert len(reps)==sum(comb(m,k)**2*__import__('math').factorial(k) for k in range(m+1))
    return move,reps

def sweep(m):
    move,reps=code_set(m)
    left=[f for f in reps if f[0] is not None]
    right=[f for f in reps if 0 in f]
    def accept(f,g):
        # Execute individual transitions on the whole word. A reverse pass
        # transports the reflected index without testing any other condition.
        word=reps[f]+reps[g]
        z=0
        seen=set()
        while z not in seen:
            seen.add(z)
            z=move(z,word)
            if z is None: return 0
            if z==0:return 1
            assert 0<z<m
        return 0
    assert len(left)==len(right)
    if m>4: return dict(m=m,all_partial_injections=len(reps))
    H=[[accept(f,g) for g in right] for f in left]
    ranks={}
    for p in [2,3,101]:
        r=sum(comb(m,k)*comb(m-1,k-1)*rank(cycle_matrix(k),p) for k in range(1,m+1))
        assert rank(H,p)==r
        ranks[str(p)]=r
    return dict(m=m,all_partial_injections=len(reps),table_side=len(H),table_ranks=ranks)

def full(n):
    states=set(range(n))
    left=[];right=[]
    for k in range(1,n+1):
        for V in combinations(range(n),k-1):
            for U in combinations(range(n),k):
                a=min(states-set(V))
                for u in permutations(U):
                    left.append((a,dict(zip((a,)+V,u))))
                for v in permutations(V+(n,)):
                    right.append(dict(zip(U,v)))
    def ok(F,G):
        x,F=F;seen=set()
        while x in F and x not in seen:
            seen.add(x)
            x=G.get(F[x])
            if x==n:return 1
        return 0
    H=[[ok(f,g) for g in right] for f in left]
    ranks={}
    for p in (2,3,101):
        r=sum(comb(n,k)*comb(n,k-1)*rank(cycle_matrix(k),p) for k in range(1,n+1))
        assert rank(H,p)==r
        ranks[str(p)]=r
    return dict(n=n,table_side=len(H),table_ranks=ranks)

if __name__=='__main__':
    print(json.dumps(dict(transcripts=transcript_tests(),marks=marks_test(),
        binary=[sweep(4)],full=[full(n) for n in range(1,5)]),indent=2,sort_keys=True))
