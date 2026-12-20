"""C10. Price every repeatable interval of a synchronous graph by a single
multi-source search. Pure synthetic checks; no external dependencies.
Python uses dictionaries to omit states that cannot occur. Graph sizes
in the proof use indexed arrays and enumerate tuples of original arcs.
"""
from itertools import product
from collections import deque,defaultdict,Counter
from random import Random
from paths import Graph,direct,expand,options,build,join,reachable,functional
from anchors import shortest

def components(adj):
    # Iterative finishing times. Mark a node on entry, not on scheduling.
    order=[];marked=set();pred=defaultdict(list)
    for u in adj:
        for v,_ in adj[u]:pred[v].append(u)
    for u in adj:
        stack=[(u,False)]
        while stack:
            x,done=stack.pop()
            if done:order.append(x);continue
            if x in marked:continue
            marked.add(x);stack.append((x,True))
            for v,c in adj[x]:
                if v not in marked:stack.append((v,False))
    label={}
    for u in reversed(order):
        if u in label:continue
        todo=[u];label[u]=u
        while todo:
            for v in pred[todo.pop()]:
                if v not in label:label[v]=u;todo.append(v)
    assert len(label)==len(adj)
    return label

def steps(g,bg,x,y,a,l,r):
    arcs=[]
    for u,(h,k) in zip(bg,((x,l),(x,l),(x,r),(x,r),(y,l),(y,l),(y,r),(y,r))):
        A=g.lookup((u,h,a,k))
        if not A:return
        arcs.append(sorted(A))
    yield from product(*arcs)

def path(back,v):
    p=[]
    while v in back:
        v,c=back[v];p.append(c)
    return v,p[::-1]

def prices(g,dense=False,allanchors=True):
    colmap=defaultdict(set)
    for x,y,a,l,z,r in options(g,dense):colmap[x,y,a,l,r].add(z)
    adj=defaultdict(list)
    for (i,x,a,z),V in g.arcs.items():
        if dense or z=='.':adj[i].extend(V)
    live=[u for u in range(g.s) if u in reachable(adj[u],adj.__getitem__)]
    anchors=list(product(live,repeat=4))
    queue=deque(u+u for u in anchors)
    bg={p:[] for p in queue}
    while queue:
        p=queue.popleft()
        for c in colmap:
            for q in steps(g,p,*c):
                bg[p].append((q,c))
                if q not in bg:bg[q]=[];queue.append(q)
    lab=components(bg)
    roots=defaultdict(list)
    for u in anchors:roots[lab[u+u]].append(u)
    for v in bg:
        bg[v]=[(w,c) for w,c in bg[v] if lab[v]==lab[w]]
    queue=deque((u+u,u[:2],False) for u in anchors)
    best={z:0 for z in queue};back={};done=set();paid=dict()
    while queue:
        st=queue.popleft()
        if st in done:continue
        done.add(st)
        p,(i,j),used=st
        key=lab[p]
        if key in paid:continue
        if used and p[:4]==p[4:] and (i,j)==p[2:4]:
            paid[key]=st;continue
        for q,c in bg[p]:
            x,y,a,l,r=c
            for z in sorted(colmap[c]):
                fee=int(not dense and z!='.')
                for ij in product(sorted(g.lookup((i,x,a,z),())),sorted(g.lookup((j,y,a,z),()))):
                    target=(q,ij,used or dense or bool(fee))
                    cost=best[st]+fee
                    if best.get(target,cost+1)<=cost:continue
                    back[target]=st,(x,y,a,l,z,r)
                    best[target]=cost
                    (queue.append if fee else queue.appendleft)(target)

    # A tree pointing to the winning start and one from its target.
    backward=defaultdict(list)
    for p in bg:
        for q,c in bg[p]:backward[q].append((p,c))
    def parents(graph,start,follow):
        res={};seen={start};stack=[start]
        while stack:
            p=stack.pop()
            for q,(x,y,a,l,r) in graph[p]:
                if q not in seen:
                    seen.add(q);stack.append(q)
                    res[q]=p,(x,y,a,l,l if follow=='L' else r,r)
        return res

    macro={};shifted=between=0
    for key,end in paid.items():
        start,middle=path(back,end)
        into=parents(backward,start[0],'L')
        out=parents(bg,end[0],'R')
        between+=start[0]!=end[0]
        chosen=roots[key] if allanchors else [start[0][:4]]
        for u in chosen:
            r1,left=path(into,u+u);r2,right=path(out,u+u)
            assert r1==start[0] and r2==end[0]
            block=left[::-1]+middle+right
            shifted+=bool(left or right)
            assert block and (dense or sum(c[4]!='.' for c in block)==best[end]>0)
            macro[u]=best[end],join(block)
    info=dict(background=len(bg),sources=len(anchors),pieces=len(roots),
              shared=len(macro)-len(paid),moved=shifted,cross=between,visited=len(done))
    return macro,info

def confirm(g,u,tag,dense):
    fee,(x,y,a,l,z,r)=tag
    s,t=u[:2],u[2:]
    assert len(x)==len(y)==len(a)==len(l)==len(z)==len(r)>0
    def run(i,h,q):
        S={i}
        for col in zip(h,a,q):S=g.step(S,col)
        return S
    for h in (x,y):
        for k in range(2):
            assert s[k] in run(s[k],h,l)
            assert t[k] in run(t[k],h,r)
    assert t[0] in run(s[0],x,z) and t[1] in run(s[1],y,z)
    if dense:assert fee==0
    else:
        assert set(l+r)=={'.'}
        assert sum(c!='.' for c in z)==fee>0

def outer(g,dense,macro):
    def neighbors(S):
        if not S:
            for I in product(g.starts,repeat=2):yield I,0,0,None
            return
        for x,a,z in g.cols:
            for T in product(*(g.lookup((i,x,a,z),()) for i in S)):
                yield T,int(not dense and z!='.'),1,(False,x,x,a,z,z,z)
        for T in product(range(g.s),repeat=2):
            if S+T in macro:
                cost,vs=macro[S+T]
                yield T,cost,len(vs[0]),(True,*vs)
    answer=shortest((),lambda p:len(g.values(p))==2,neighbors)
    return (answer[0],answer[2][1:]) if answer else (None,[])

def reference(g,u,dense):
    """Unfiltered local cost with mandatory return to the SAME anchors."""
    source=u+u+u[:2]+(False,);target=u+u+u[2:]+(True,)
    cols=list(options(g,dense))
    def edges(p):
        for x,y,a,l,z,r in cols:
            w=int(not dense and z!='.')
            tails=list(product(g.lookup((p[8],x,a,z),()),g.lookup((p[9],y,a,z),())))
            if tails:
                for q in steps(g,p[:8],x,y,a,l,r):
                    for t in tails:
                        yield q+t+(p[-1] or dense or bool(w),),w,1,None
    value=shortest(source,lambda x:x==target,edges)
    return None if value is None else value[0]

def obstruction():
    # A trimmed, partial deterministic machine. Every state separately
    # has a blank cycle, but the two required backgrounds never return.
    edges=[(0,'b','*','.',1),(0,'c','*','.',2)]
    for x in '01':
        edges+=[(0,x,'*','.',0),(0,x,'*','?',3+int(x)),
                (1,x,'*','.',3),(2,x,'*','.',4)]
    for i in (1,2):edges.append((i,'y','*','.',i))
    for i in (3,4):edges.append((i,'z','*','.',i))
    g=Graph(5,[0],{3:0,4:1},edges)
    assert functional(g)
    V=reachable([0],lambda i:(w for u,x,a,z,w in edges if i==u))
    assert len(V)==5
    V=reachable([3,4],lambda i:(u for u,x,a,z,w in edges if i==w))
    assert len(V)==5
    for i in V:assert any(u==v==i and z=='.' for u,x,a,z,v in edges)
    p=(0,0,1,2)*2;q=(0,0,3,4)*2
    assert q in steps(g,p,'0','1','*','.','.')
    assert all(3+i in g.step([0],(str(i),'*','?')) for i in range(2))
    assert not any(list(steps(g,q,x,y,a,l,r)) for x,y,a,l,z,r in options(g,False))
    assert outer(g,False,prices(g)[0])[0] is None
    assert direct(g,False)[0] is None
    # All paths of length at most nine. A valid marked word must mark
    # the final 0/1, and a valid unmarked one records only b versus c.
    stack=[(0,'','')];n=0
    while stack:
        i,x,z=stack.pop()
        if i in g.out:
            n+=1
            if '?' in z:
                j=max(j for j,h in enumerate(x) if h in '01')
                assert z[j]=='?' and z.count('?')==1 and g.out[i]==int(x[j])
            else:assert g.out[i]==int('c' in x)
        if len(x)<9:
            for u,h,a,k,v in edges:
                if i==u:stack.append((v,x+h,z+k))
    return dict(s=5,E=len(edges),background=[p,q],boundedPaths=n,template=False)

def audit():
    counts=Counter();rows=[];stored=[];random=Random(90410)
    def check(g,dense,deep=False,testglobal=True):
        priced,stats=prices(g,dense)
        counts.update(stats);counts["graphs"]+=1
        counts["tags"]+=len(priced)
        for u,v in priced.items():confirm(g,u,v,dense)
        if deep:
            for u in product(range(g.s),repeat=4):
                actual=priced.get(u,(None,))[0]
                target=reference(g,u,dense)
                assert actual==target,(u,actual,target)
                counts["anchorComparisons"]+=1
        if testglobal:
            assert functional(g)
            first,trace=outer(g,dense,priced)
            second,_,_=direct(g,dense)
            compact,_=prices(g,dense,allanchors=False)
            optimum,short=outer(g,dense,compact)
            for u,tag in compact.items():confirm(g,u,tag,dense)
            assert first==second==optimum
            assert sum(len(t[1]) for t in short)<=2*g.s**10+g.s**8+g.s**2
            counts['retained']+=len(compact)
            counts['reduced']+=int(len(compact)<len(priced))
            counts["globalComparisons"]+=1
            counts["positive"]+=first is not None
            if first is not None:
                counts["reads"]+=expand(g,trace,dense,first,m=3)
                counts["shortReads"]+=expand(g,short,dense,first,m=3)
            if stats["cross"] and first is not None and len(stored)<3:
                stored.append(dict(dense=dense,edges=sorted((*k,v) for k,t in g.arcs.items() for v in t),
                               price=first,trace=trace,info=stats))
            return first
    for H in product(range(2),repeat=8):
        G=Graph(2,[0],{0:0,1:1},[(i,x,'*',z,v)
            for (i,x,z),v in zip(product(range(2),'01','.?'),H)])
        check(G,False,deep=True)
    rows.append(dict(family='binary',totals=dict(counts)));counts.clear()
    for w in range(20):
        T=[random.randrange(2) for _ in range(8)]
        G=Graph(2,[0],{0:0,1:1},[(i,x,'*',z,v)
            for (i,x,z),v in zip(product(range(2),'01','.?'),T)])
        check(G,True,deep=True)
    for w in range(25):
        # Local test deliberately includes nonfunctional relations.
        G=Graph(2,[0],{0:0,1:1},[(i,x,a,z,v)
              for i,x,a,z,v in product(range(2),'01','ab','.?',range(2))
              if random.randrange(7)<2])
        check(G,w%2==0,deep=True,testglobal=False)
    rows.append(dict(family='local',totals=dict(counts)));counts.clear()
    for leak,width,anchor,kind in product([0,1],[0,1],[0,1],[1,2]):
        G=build(leak,width,anchor,kind)
        for dense in (False,True):
            val=check(G,dense)
            assert val==(None if leak or (width and not dense) else (0 if dense else 1+anchor))
    rows.append(dict(family='partial',totals=dict(counts)))
    return dict(tests=rows,examples=stored,obstruction=obstruction())
if __name__=='__main__':print(audit())
