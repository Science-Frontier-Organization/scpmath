"""Independent tiny traces for La and Di. No use of the asymptotic Os result."""
from itertools import product
from random import Random
import json

SEED=202612222029
rng=Random(SEED)
R="source"
T="target"


def least(rules,seed=R):
    got={seed}
    while True:
        new={z for x,y,z in rules if x in got and y in got}
        if new<=got:
            return got
        got|=new


def plain(t):
    return {(x,y,z) for (x,y),z in t.items() if z!=R}


def put(t,x,y,z):
    assert (x,y) not in t
    t[x,y]=z


def late(n,b,back,exhaust):
    q=1<<b
    fixed={}
    z="milestone"
    zero="zero"
    def x(i,d):
        return zero if not i else ("x",i,d)
    choices={}
    old=R
    A=[]
    for i in range(1,n+1):
        for k in range(b):
            h=("h",i,k)
            put(fixed,old,R,h)
            old=h
            choices[z,h]=(("m",i,k,0),("m",i,k,1))
            for d in range(q):
                put(fixed,("m",i,k,(d>>(b-1-k))&1),x(i,d),("a",i,k))
            A.append(("a",i,k))
    put(fixed,old,R,zero)
    for i,j in enumerate(back,1):
        for d,e in product(range(q if i>1 else 1),range(q if j else 1)):
            if i-1==j and d!=e:
                continue
            p=x(i-1,d),x(j,e)
            for k in range(b):
                for a in range(1<<k):
                    cell=p if k==0 else (("p",p,k,a),R)
                    opts=tuple(("p",p,k+1,2*a+t) if k+1<b else x(i,2*a+t) for t in (0,1))
                    put(choices,*cell,opts)
    for d in range(q):
        put(fixed,x(n,d),R,z)
    u=R
    for k,h in enumerate(A):
        v=T if k+1==len(A) else ("t",k)
        put(fixed,u,h,v)
        u=v
    assert not (set(fixed)&set(choices))
    tested=accept=0
    relevant=0
    pref=plain(fixed)
    entries=list(choices)
    if exhaust:
        inputs=range(1<<len(entries))
    else:
        inputs=[rng.getrandbits(len(entries)) for _ in range(250)]
    for bits in inputs:
        tab=fixed|{cell:choices[cell][(bits>>k)&1] for k,cell in enumerate(entries)}
        cl=least(plain(tab))
        assert z in cl
        current=pref.copy()
        # This test grants all fixed rules in the prefix. It does NOT grant z.
        assert z not in least(current)
        certified=[zero]
        for i,j in enumerate(back,1):
            word=0
            for k in range(b):
                word=2*word+tab[z,("h",i,k)][-1]
            p=certified[-1],certified[j]
            for k in range(b):
                g=least(current)
                assert set(p)<=g
                out=tab[p]
                current.add((*p,out))
                p=(out,R)
            if out!=x(i,word):
                assert T not in cl
                break
            certified.append(out)
        else:
            assert T in cl and z in least(current)
        assert all(sum(x(i,t) in cl for t in range(q))==1 for i in range(1,n+1))
        tested+=1
        if T in cl:
            accept+=1
            if exhaust:
                for h,p in enumerate(entries):
                    ans=choices[p][1-((bits>>h)&1)]
                    if T not in least(plain(tab|{p:ans})):
                        relevant|=1<<h
    if exhaust:
        assert relevant.bit_count()==len(entries)
        assert accept*(q**n)==tested
    return dict(n=n,b=b,back=back,cells=len(entries),tests=tested,positive=accept,
                essential=relevant.bit_count() if exhaust else None)


def graph(parents):
    return [(i,a) for i,p in enumerate(parents) for a in product(range(2),repeat=len(p))]


def realize(P,mode="diag",width=1):
    E=graph(P)
    wires={}
    public=[R]
    def const():
        c=("c",len(public))
        put(wires,public[-1],R,c)
        public.append(c)
        return c
    def label(u,b):
        return ("x",u,b)
    def release(p,tag,t):
        ans=[]
        for j in range(t):
            y=(tag,p,j)
            put(wires,p,const(),y)
            ans.append(y)
        return ans
    def pointer(e):
        v,a=e
        p=("addr",e)
        u=R if not a else label(P[v][0],a[0])
        if len(a)==2:
            w=("w",e)
            put(wires,u,const(),w)
            put(wires,w,label(P[v][1],a[1]),p)
        else:
            put(wires,u,const(),p)
        return p
    bank=[const() for _ in range(3)] if mode=="mixed" else []
    payload={}
    for e in E:
        v,a=e
        p=pointer(e)
        I=release(p,"l",width)
        J=I if mode=="diag" else bank or release(p,"r",width)
        records=[]
        if mode=="diag":
            assert width==1
        for j in range(width if mode!="diag" else 1):
            target=[]
            for d in range(2):
                if mode=="diag":
                    q=label(v,d)
                else:
                    q=("o",e,d,j)
                    put(wires,q,q,label(v,d))
                target.append(q)
            for i,k in product(I,J):
                records.append(((i,k),tuple(target)))
        payload[e]=records
    put(wires,label(len(P)-1,1),const(),T)
    # Each tuple of physical predecessors lies in one address block only.
    pairs=set(wires)
    for e in E:
        cur={x for x,_ in payload[e]}
        assert not (cur & pairs)
        pairs|=cur
    return wires,payload


def circuit(P,tab):
    x=[]
    real=set()
    for i,pa in enumerate(P):
        e=i,tuple(x[j] for j in pa)
        x.append(tab[e])
        real.add(e)
    return x,real


def run(P,mode,width,rounds):
    wires,block=realize(P,mode,width)
    E=graph(P)
    t=both=mixed=0
    for z in (range(1<<len(E)) if rounds==0 else
              (rng.getrandbits(len(E)) for _ in range(rounds))):
        D={e:(z>>j)&1 for j,e in enumerate(E)}
        labels,actual=circuit(P,D)
        J={e:rng.randrange(len(block[e])) for e in E}
        for active in (set(E),actual):
            for rel in [False,True]:
                ops=wires.copy()
                for e in active:
                    (u,v),w=block[e][J[e]]
                    put(ops,u,v,w[D[e]] if rel else ("x",e[0],D[e]))
                closure=least(plain(ops))
                assert (T in closure)==bool(labels[-1])
                assert {p for p in closure if p[0]=="x"}=={("x",i,d) for i,d in enumerate(labels)}
                for e in E:
                    assert (("addr",e) in closure)==(e in actual)
                    for (u,v),w in block[e]:
                        assert (u in closure)==(e in actual)
                        assert (v in closure)==(mode=="mixed" or e in actual)
                        if e not in actual and mode!="diag" and rel:
                            assert not (set(w)&closure)
                            assert u!=v and len(set(w)|{u,v})==4
                        if e not in active:
                            assert (u,v) not in ops
                            if mode=="mixed":
                                mixed+=1
                            else:
                                both+=1
                t+=1
    return dict(physical_assignments=t,both=both,mixed=mixed,mode=mode,width=width,logical_bits=len(E))


def hidden():
    cases=0
    # Sum of costs at most half a block, arbitrary allocation over the three blocks.
    for D in [1,2,3,4,5,6,8]:
        for x,y,z in product(range(1+D//2),repeat=3):
            if x+y+z>D//2:
                continue
            safe=sum(i>=x and j>=y and k>=z for i,j,k in product(range(D),repeat=3))
            assert 2*safe>=D**3
            cases+=1
    return cases


if __name__=="__main__":
    P=[(),(),(0,1),(0,2)]
    H=[(),(0,),(1,0)]
    print(json.dumps(dict(seed=SEED,
        late=[late(3,1,[0,0,1],True),late(2,2,[0,0],True),late(4,2,[0,0,1,2],False)],
        projections=[run(P,"diag",1,0),run(H,"double",2,0),
                     run(H,"mixed",2,0),run(P,"double",3,256),run(P,"mixed",3,256)],
        hidden=hidden()),indent=2))
