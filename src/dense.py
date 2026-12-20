"""C11. Dense total one-way problems. Independent finite tests:
attainable pair profiles in the minimal monoid, and the anchored graph
on states. Alphabets are columnwise. The empty word is not a block.
"""
from itertools import product
from functools import lru_cache
from collections import deque,Counter
from random import Random

@lru_cache(None)
def dot(l,r):
    return tuple(r[v] for v in l)
def multiply(u,v):
    if u is None:return v
    if v is None:return u
    return dot(u,v)
def power(t):
    p=t
    while dot(p,p)!=p:p=dot(p,t)
    return p

class Table:
    def __init__(self,d,start=0,out=None):
        self.d=d;self.start=start;self.s=len(next(iter(d.values())))
        self.out=tuple(range(self.s)) if out is None else tuple(out)
        self.X,self.A,self.Y=(sorted(set(v)) for v in zip(*d))
        assert set(product(self.X,self.A,self.Y))==set(d)
        self.ident=tuple(range(self.s))
    def value(self,word):
        t=self.ident
        for col in word:t=dot(t,self.d[col])
        return t
    def answer(self,word):
        return self.out[self.value(word)[self.start]]
    def minimize(self):
        states=[self.start]
        for i in states:
            for t in self.d.values():
                if t[i] not in states:states.append(t[i])
        def split(key):
            keys={};return {v:keys.setdefault(key(v),len(keys)) for v in states}
        c=split(lambda v:self.out[v])
        while True:
            z=split(lambda v:(c[v],tuple(c[t[v]] for t in self.d.values())))
            if z==c:break
            c=z
        reps=[next(v for v in states if c[v]==i) for i in range(len(set(c.values())))]
        return Table({k:tuple(c[t[v]] for v in reps) for k,t in self.d.items()},
                     c[self.start],tuple(self.out[v] for v in reps))

@lru_cache(None)
def ideal(H,m):
    K=tuple(H)+(None,)
    return frozenset(multiply(multiply(a,m),b) for a,b in product(K,repeat=2))
@lru_cache(None)
def served(H,m):
    return frozenset(h for e in ideal(H,m) if dot(e,e)==e for h in ideal(H,e))
@lru_cache(None)
def stable(H):
    return frozenset(dot(t,v) for t,v in product(H,repeat=2))==H

def classify(T):
    # Check all attainable profile sets, remembering one word pair for each.
    C={}
    for a,x,z in product(T.A,T.X,T.X):
        g=frozenset((T.d[x,a,q],T.d[z,a,q]) for q in T.Y)
        if g not in C:C[g]=((x,z,a),)
    allwords=dict(C);pending=deque(C)
    while pending:
        D=pending.popleft()
        for g,word in C.items():
            E=frozenset((dot(p,r),dot(q,s)) for p,q in D for r,s in g)
            if E not in allwords:
                allwords[E]=allwords[D]+word;pending.append(E)
    sides=set();tests=0;first=None
    for D,w in allwords.items():
        H=frozenset(x for x,y in D)
        if H!=frozenset(y for x,y in D) or not stable(H):continue
        for m in sorted(H):
            if (m,m) not in D:continue
            K=served(H,m)
            for l,r in product(sorted(H),repeat=2):
                if l not in K and r not in K:continue
                for u,v in sorted(D):
                    tests+=1
                    a=dot(dot(l,u),r);b=dot(dot(l,v),r)
                    if a!=b:
                        if l in K:sides.add('suffix')
                        if r in K:sides.add('prefix')
                        if first is None:first=dict(w=w,H=sorted(H),m=m,l=l,r=r,u=u,v=v)
    return sides,len(allwords),tests,first

def columns(T,kind):
    opts={}
    for a,x,y in product(T.A,T.X,T.X):
        for l0,l1,r0,r1 in product(T.Y,repeat=4):
            if (kind!='prefix' and l0!=l1) or (kind!='suffix' and r0!=r1):continue
            vals=(T.d[x,a,l0],T.d[x,a,r0],T.d[y,a,l1],T.d[y,a,r1])
            opts.setdefault(vals,{})
            for z in T.Y:
                opts[vals].setdefault((T.d[x,a,z],T.d[y,a,z]),(x,y,a,l0,l1,z,r0,r1))
    return opts

def anchor(T,kind):
    """Six background coordinates and two reads for a deterministic table."""
    queue=deque([T.start]);pre={T.start:()}
    while queue:
        u=queue.popleft()
        for c,f in T.d.items():
            if f[u] not in pre:
                pre[f[u]]=pre[u]+(c,);queue.append(f[u])
    suff={}
    for u,v in product(range(T.s),repeat=2):
        if T.out[u]!=T.out[v]:suff[u,v]=()
    while True:
        size=len(suff)
        for u,v in product(range(T.s),repeat=2):
            if (u,v) in suff:continue
            for c,f in T.d.items():
                if (f[u],f[v]) in suff:
                    suff[u,v]=(c,)+suff[f[u],f[v]];break
        if size==len(suff):break
    opts=columns(T,kind)
    for i in pre:
        for p,q in suff:
            u=(i,p,q)*2
            start=u+(i,i)
            goal=u+(p,q)
            seen={start:()};queue=deque([start])
            while queue:
                node=queue.popleft()
                if node==goal:
                    return pre[i],seen[node],suff[p,q]
                for (xl,xr,yl,yr),pairs in opts.items():
                    a,b,c,d,e,f,g,h=node
                    mid=(xl[a],xr[b],xr[c],yl[d],yr[e],yr[f])
                    for (z,t),col in pairs.items():
                        v=mid+(z[g],t[h])
                        if v not in seen:
                            seen[v]=seen[node]+(col,)
                            queue.append(v)
    return None

def reread(T,proof,kind,m=4):
    pre,block,suf=proof
    data={};outs={};inputs=set();sides=set();total=0
    for bits in product(range(2),repeat=m):
        word=None
        for j,b in enumerate(bits):
            seq=list(pre)
            for i,k in enumerate(bits):
                for c in block:
                    # A query before j may depend on known earlier bits
                    # in prefix mode; in suffix mode the dual rule holds.
                    seq.append((c[k],c[2],c[3+k if i<j else 6+k if i>j else 5]))
            seq.extend(suf)
            x,a,q=map(tuple,zip(*seq))
            if word is not None:assert word==x
            word=x;inputs.add(x);sides.add(a)
            ctx=bits[:j] if kind=='prefix' else bits[j+1:] if kind=='suffix' else ()
            assert data.setdefault((j,ctx),q)==q
            ans=T.answer(seq)
            assert outs.setdefault(b,ans)==ans
            total+=1
    assert len(set(outs.values()))==2 and len(inputs)==1<<m and len(sides)==1
    return total
def draw(T,kind):
    w=anchor(T,kind)
    if w is None:return None
    return dict(context=(w[0],w[2]),block=w[1],reads=reread(T,w,kind))
def binary(h):
    return Table({(x,0,y):tuple(h[4*x+2*y:4*x+2*y+2]) for x,y in product(range(2),repeat=2)})
def examples():
    D={}
    for name in ('equal','compare','reverse','xor','intersection','first','mark','duplex'):
        d={}
        for x,y in product(range(2),repeat=2):
            gt=0 if x==y else 1 if x>y else 2
            d[x,0,y]={'equal':(int(x!=y),1),'compare':(gt,1,2),
                    'reverse':(gt,1,2) if x==y else (gt,gt,gt),
                    'xor':(x^y,1^(x^y)),'intersection':(x*y,1),
                    'first':(x+1,1,2),'mark':(0,1) if y==0 else (x,x),
                    'duplex':(x,1-x) if y==0 else (0,0)}[name]
        D[name]=Table(d,out=(0,1,0) if name in ('compare','reverse') else None)
    return D
def audit():
    results={};totals=Counter();cases=Counter()
    def check(T,full=False):
        U=T.minimize()
        types,rows,tests,cert=classify(U)
        witnesses={kind:draw(T,kind) for kind in ('common','prefix','suffix')}
        assert ('prefix' in types)==bool(witnesses['prefix']),(T.d,types,witnesses)
        assert ('suffix' in types)==bool(witnesses['suffix']),(T.d,types,witnesses)
        if witnesses['common']:assert len(types)==2
        tag='shared' if witnesses['common'] else ('+'.join(sorted(types)) if types else 'none')
        cases[tag]+=1;totals.update(machines=1,profiles=rows,comparisons=tests,
             reads=sum(v['reads'] for v in witnesses.values() if v))
        if full:return dict(kind=tag,tests=tests,profiles=rows,witness=witnesses,obstruction=cert)
    for name,T in examples().items():results[name]=check(T,True)
    assert results['equal']['kind']=='none' and results['compare']['kind']=='prefix'
    assert results['reverse']['kind']=='suffix' and results['xor']['kind']=='none'
    for h in product((0,1),repeat=8):check(binary(h))
    rng=Random(20261220)
    for _ in range(32):
        q={(x,a,z):tuple(rng.randrange(2) for _ in range(2))
             for x,a,z in product(range(2),repeat=3)}
        check(Table(q))
    return dict(totals=dict(totals),count=dict(cases),examples=results)
if __name__=='__main__':print(audit())
