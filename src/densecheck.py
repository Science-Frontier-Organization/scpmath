"""C11. Test the one-sided closure correction using explicit runs in
deterministic and nondeterministic machines. The latter are constructed
from total tables, not tested for universality by the template search.
"""
from itertools import product
from collections import defaultdict,deque,Counter
from paths import Graph
from dense import examples,binary,anchor
from background import components,path

def lift(T,replicate=False,phase=False):
    # If phase, keep a redundant deterministic toggling factor. If
    # replicate, use two possible redundant states for output state 0.
    def states(i):
        return [i,T.s+i] if i==0 and replicate else [i]
    s=T.s*(1+int(phase))+int(replicate)
    assert not (phase and replicate)
    out={u:T.out[u%T.s] for u in range(s)}
    arcs=[]
    for (x,a,z),f in T.d.items():
        for i in range(s):
            j=f[i%T.s]
            if phase:arcs.append((i,x,a,z,j+T.s*int((i//T.s)^(x^z))))
            else:
                for k in states(j):arcs.append((i,x,a,z,k))
    return Graph(s,states(T.start),out,arcs)
def contexts(g):
    # Equal-input product for the two exterior contexts.
    def walk(roots,tr):
        dist={u:() for u in roots}
        todo=deque(dist)
        while todo:
            u=todo.popleft()
            for v,c in tr[u]:
                if v not in dist:
                    dist[v]=dist[u]+(c,);todo.append(v)
        return dist
    adj=defaultdict(list);rev=defaultdict(list)
    for u in product(range(g.s),repeat=2):
        for c in g.cols:
            for w in product(*(g.lookup((i,*c),()) for i in u)):
                adj[u].append((w,c));rev[w].append((u,c))
    pre=walk(product(g.starts,repeat=2),adj)
    after=walk([u for u in product(g.out,repeat=2) if len(g.values(u))==2],rev)
    return pre,{u:q[::-1] for u,q in after.items()}

def search(g,kind,det=True):
    # Initial state(s) followed by the two exit states for each version.
    pre,after=contexts(g)
    begin={}
    for u,w in pre.items():
        if det and u[0]!=u[1]:continue
        for v,t in after.items():
            anchor=((u[0],) if det else u)+v
            begin[2*anchor]=(u,v,w,t)
    if not begin:return None
    cols=set()
    for x,y in product(sorted({c[0] for c in g.cols}),repeat=2):
        for a in sorted({c[1] for c in g.cols}):
            Z=sorted({q for h,b,q in g.cols if h in (x,y) and b==a})
            for p,r,s in product(Z,repeat=3):
                cols.add((x,y,a,p,s,r,r) if kind=='prefix' else (x,y,a,p,p,r,s))
    adj={u:[] for u in begin}
    todo=deque(begin)
    mult=1 if det else 2
    while todo:
        u=todo.popleft()
        for c in sorted(cols):
            x,y,a,l0,l1,r0,r1=c
            v=[(x,l0)]*mult+[(x,r0)]*2+[(y,l1)]*mult+[(y,r1)]*2
            sets=[]
            for p,(h,q) in zip(u,v):
                S=g.lookup((p,h,a,q))
                if not S:break
                sets.append(sorted(S))
            else:
                for w in product(*sets):
                    adj[u].append((w,c))
                    if w not in adj:adj[w]=[];todo.append(w)
    comp=components(adj)
    queries=sorted({c[2] for c in g.cols})
    start=[(p,u,False) for p,(u,v,w,t) in begin.items()]
    todo=deque(start);seen=set(start);back={}
    while todo:
        st=todo.popleft();p,ij,used=st
        if used and p in begin and ij==begin[p][1]:
            (init,_,_),mid=path(back,st)
            # Close exactly one side. Nothing is needed on a noncommon side.
            todo2=deque([p]);reverse={};used2={p}
            while todo2:
                h=todo2.popleft()
                if h==init:break
                for nxt,c in adj[h]:
                    if nxt in used2 or comp[nxt]!=comp[init]:continue
                    x,y,a,l0,l1,r0,r1=c
                    z=r0 if kind=='prefix' else l0
                    reverse[nxt]=h,(x,y,a,l0,l1,z,r0,r1)
                    used2.add(nxt);todo2.append(nxt)
            start_node,pad=path(reverse,init)
            assert start_node==p
            u=init if kind=='prefix' else p
            block=mid+pad if kind=='prefix' else pad+mid
            return begin[u][2],tuple(block),begin[u][3],len(pad)
        for v,(x,y,a,l0,l1,r0,r1) in adj[p]:
            if comp[v]!=comp[p]:continue
            for z in queries:
                for ij2 in product(g.lookup((ij[0],x,a,z),()),g.lookup((ij[1],y,a,z),())):
                    state=v,ij2,True
                    if state in seen:continue
                    seen.add(state)
                    back[state]=st,(x,y,a,l0,l1,z,r0,r1)
                    todo.append(state)
    return None

def verify(g,w,kind):
    left,block,right,pad=w
    D={};known={};seen=set();sides=set()
    for bits in product(range(2),repeat=3):
        for j,b in enumerate(bits):
            data=list(left)
            for i,k in enumerate(bits):
                for c in block:
                    data.append((c[k],c[2],c[3+k if i<j else 6+k if i>j else 5]))
            data+=right
            x,a,q=map(tuple,zip(*data))
            ctx=(j,bits[:j] if kind=='prefix' else bits[j+1:])
            assert known.setdefault(ctx,q)==q
            val=g.observe(x,a,q)
            assert D.setdefault(b,val)==val
            seen.add(x);sides.add(a)
    assert D[0]!=D[1] and len(seen)==8 and len(sides)==1

def audit():
    tests=Counter();witness={}
    def check(T,kind,extra=False):
        expected=bool(anchor(T,kind))
        for phase,nondet in ([(False,False),(True,False),(False,True)] if extra else [(False,False)]):
            g=lift(T,nondet,phase)
            v=search(g,kind,not nondet)
            tests['ten' if nondet else 'eight']+=1
            assert bool(v)==expected
            if v:
                verify(g,v,kind)
                tests['templates']+=1;tests['reads']+=24
                if v[-1]:
                    tests['padded_'+kind]+=1
                    if kind not in witness:witness[kind]=dict(edges=T.d and sorted((a,b) for a,b in T.d.items()),phase=phase,
                         nondet=nondet,contexts=[v[0],v[2]],block=v[1],extraSteps=v[3])
    for kind in ('prefix','suffix'):
        for T in examples().values():check(T,kind,True)
        for h in product(range(2),repeat=8):check(binary(h),kind)
    return dict(summary=dict(tests),closure=witness)
if __name__=='__main__':print(audit())
