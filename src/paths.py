"""C5. Explicit sparse/dense algorithms on functional nondeterministic graphs.
EPSILON-FREE. Columns are (private symbol, public symbol, query symbol).
A missing transition means no path. All sample graphs below are synthetic.
"""
from collections import deque,Counter,defaultdict
from itertools import product
from functools import lru_cache
from anchors import shortest

class Graph:
    def __init__(self,s,I,O,edges):
        self.s=s;self.starts=tuple(I);self.out=dict(O)
        self.arcs=defaultdict(set)
        self.cols=set()
        for u,x,a,z,v in edges:
            self.arcs[u,x,a,z].add(v)
            self.cols.add((x,a,z))
        self.cols=sorted(self.cols)
        self.edges=sum(map(len,self.arcs.values()))
        assert all(0<=u<s for v in self.arcs.values() for u in v)
        self.lookup=self.arcs.get
    def step(self,A,col):
        return frozenset(v for u in A for v in self.lookup((u,*col),()))
    def values(self,A):
        return {self.out[i] for i in A if i in self.out}
    def observe(self,x,a,q):
        assert len(x)==len(a)==len(q)
        A=self.starts
        for col in zip(x,a,q):A=self.step(A,col)
        res=self.values(A);assert len(res)==1
        return next(iter(res))

def reachable(starts,edges):
    dist=set(starts);queue=deque(dist)
    while queue:
        for y in edges(queue.popleft()):
            if y not in dist:dist.add(y);queue.append(y)
    return dist

def functional(g):
    def edges(v):
        for c in g.cols:
            yield from product(*(g.lookup((u,*c),()) for u in v))
    return all(len(g.values(st))<2 for st in reachable(product(g.starts,repeat=2),edges))

def polynomial(g):
    arcs=defaultdict(list);inv=defaultdict(list)
    for (u,x,a,z),V in g.arcs.items():
        for v in V:
            arcs[u].append((a,z,v));inv[v].append(u)
    use=reachable(g.starts,lambda u:(v for a,z,v in arcs[u]))&reachable(g.out,inv.__getitem__)
    def edges(p):
        u,v,b=p
        for a,l,x in arcs[u]:
            for c,r,y in arcs[v]:
                if a==c:yield x,y,b or l!=r
    for i in use:
        # A pair of paths from i back to i with same a, different q
        # is equivalent to different same-end paths in one trimmed SCC.
        if (i,i,True) in reachable([(i,i,False)],edges):return False
    return True

def det(g):
    first=frozenset(g.starts)
    subsets=[first];edges=[];out={}
    for i,A in enumerate(subsets):
        if g.values(A):
            assert len(g.values(A))==1;out[i]=next(iter(g.values(A)))
        for col in g.cols:
            T=g.step(A,col)
            if T:
                if T not in subsets:subsets.append(T)
                edges.append((i,*col,subsets.index(T)))
    return Graph(len(subsets),[0],out,edges)

def options(g,dense):
    for x,a,z in g.cols:
        for y in sorted({w for w,c,t in g.cols if (c,t)==(a,z)}):
            P=sorted({t for w,c,t in g.cols if w==x and c==a and (y,c,t) in g.cols})
            if not dense:P=['.'] if '.' in P else []
            for l,r in product(P,repeat=2):yield (x,y,a,l,z,r)
def join(a):
    return tuple(''.join(t) for t in zip(*a))

def direct(g,dense):
    cols=list(options(g,dense))
    assert functional(g)
    # Precompute which states are on any nonempty cycle of the two loop
    # rails. Filtering by this weaker check only discards impossible anchors.
    anyloop=defaultdict(set)
    for (u,x,a,z),V in g.arcs.items():
        if dense or z=='.':anyloop[u].update(V)
    live=[i for i in range(g.s) if i in reachable(anyloop[i],anyloop.__getitem__)]
    seen=0
    @lru_cache(None)
    def interval(S,T):
        u=S+T+S+T+S+(False,)
        goal=S+T+S+T+T+(True,)
        dist={u:0};queue=deque([u]);back={};done=set()
        nonlocal seen
        while queue:
            p=queue.popleft()
            if p in done:continue
            done.add(p);seen+=1
            if p==goal:
                trace=[]
                while p!=u:
                    p,col=back[p];trace.append(col)
                assert len(trace)<=2*g.s**10
                return dist[goal],len(trace),join(trace[::-1])
            for c in cols:
                x,y,a,l,z,r=c
                ds=[]
                for i,(h,k) in enumerate(((x,l),(x,l),(x,r),(x,r),(y,l),(y,l),(y,r),(y,r),(x,z),(y,z))):
                    v=g.lookup((p[i],h,a,k))
                    if not v:break
                    ds.append(v)
                else:
                    fee=int(not dense and z!='.')
                    for states in product(*ds):
                        v=states+(p[-1] or dense or bool(fee),)
                        if v in dist and dist[v]<=dist[p]+fee:continue
                        dist[v]=dist[p]+fee;back[v]=p,c
                        if fee:queue.append(v)
                        else:queue.appendleft(v)
        return None
    def neighbors(S):
        if not S:
            for I in product(g.starts,repeat=2):yield I,0,0,None
            return
        for x,a,z in g.cols:
            for T in product(*(g.lookup((i,x,a,z),()) for i in S)):
                yield T,int(not dense and z!='.'),1,(False,x,x,a,z,z,z)
        if any(i not in live for i in S):return
        for T in product(live,repeat=2):
            if S[0]==S[1] and T[0]==T[1]:continue
            v=interval(S,T)
            if v:yield T,v[0],v[1],(True,*v[2])
    value=shortest((),lambda p:len(g.values(p))==2,neighbors)
    if not value:return None,[],seen
    k,n,p=value
    assert n<=2*g.s**12 and k<=n
    return k,p[1:],seen

def expand(g,path,dense,k,m=4):
    n=0;vectors=set();sides=set();queries={};labels={}
    for bits in product('01',repeat=m):
        hist=''.join(''.join((x,y)[int(i)] for i in bits) if b else x for b,x,y,a,l,z,r in path)
        side=''.join(a*m if b else a for b,x,y,a,l,z,r in path)
        vectors.add(hist);sides.add(side)
        for j,want in enumerate(bits):
            probe=''.join(l*j+z+r*(m-j-1) if b else z for b,x,y,a,l,z,r in path)
            assert queries.setdefault(j,probe)==probe
            if not dense:assert k==sum(z!='.' for z in probe)
            out=g.observe(hist,side,probe)
            assert labels.setdefault(want,out)==out
            n+=1
    assert len(sides)==1 and len(vectors)==2**m and len(set(labels.values()))==2
    return n

def build(leak,width,anchor,kind):
    # Two waiting states. In mode 1 the NFA can guess at an unmarked
    # 0 that the very next letter will be the marked 1. The test
    # after guessing cannot be delayed. The ordinary path still exists.
    # Mode 2 removes that ordinary transition, preserving just the guess.
    cols=[]
    for x in '01':
        a=x if leak else '*'
        l,r=('l','r') if width else ('.','.')
        cols.extend([(0,x,a,l,0),(2,x,a,r,2),(3,x,a,r,3)])
        if x=='0':
            cols.extend([(0,x,a,l,1),(0,x,a,'?',2)])
        else:
            cols.append((1,x,a,'?',3))
            if kind==1:cols.append((0,x,a,'?',3))
        if anchor:cols.append((4,x,a,'!',0))
    return Graph(4+int(anchor),[4 if anchor else 0],{2:0,3:1},cols)

def audit():
    rows=[];expanded=0;states=0
    for leak,width,anchor,kind in product([0,1],[0,1],[0,1],[1,2]):
        g=build(leak,width,anchor,kind);d=det(g)
        assert functional(g) and polynomial(g)
        for dense in (False,True):
            ans,path,n=direct(g,dense)
            answer,other,l=direct(d,dense)
            want=None if leak or (width and not dense) else (0 if dense else 1+anchor)
            assert ans==answer==want,(leak,width,anchor,kind,dense,ans,answer,want)
            if ans is not None:
                expanded+=expand(g,path,dense,ans)
                expanded+=expand(g,other,dense,answer)
            rows.append(dict(leak=leak,phased=width,firstMark=anchor,mode=kind,dense=dense,
               s=g.s,E=g.edges,DFA=d.s,price=ans,visited=n,detVisited=l,witness=path))
            states+=n+l
    # Untrimmed double query cycles that cannot lead to a terminal do not count.
    alt=[(0,'0','*','.',0),(1,'1','*','.',1),(1,'1','*','?',1)]
    assert polynomial(Graph(2,[0,1],{0:0},alt))
    assert not polynomial(Graph(2,[0,1],{0:0,1:0},alt))
    assert not functional(Graph(2,[0,1],{0:0,1:1},alt+[(1,'0','*','.',1)]))
    # Two roots may both accept without different answers.
    eq=Graph(2,[0,1],{0:0,1:0},[(i,'0','*','.',j) for i,j in product(range(2),repeat=2)])
    assert functional(eq) and polynomial(eq) and direct(eq,True)[0] is None
    return dict(variants=rows,checks=expanded,visitedTenfoldStates=states,
                invalidCases=2,untrimmedAndAmbiguous=2)
if __name__=='__main__':print(audit())
