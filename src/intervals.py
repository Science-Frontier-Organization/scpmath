"""C8. Partial interval incidence, deterministic codes, and dyadic witnesses.
All finite checks here are synthetic. Intervals are inclusive integer pairs.
"""
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
from math import floor,log2,exp
from collections import Counter


def width(x):return x[1]-x[0]+1
def sub(x,y):return y[0]<=x[0] and x[1]<=y[1]
def scale(x):return width(x).bit_length()-1
def classify(I,Y,Q,wide):
    if Q==I or (wide and sub(I,Q)):return 1
    if Q in Y:return 0


def row_scan(n,I,Y,Q,wide):
    # Each position has five truth values: in I, in Q, child start, child end,
    # in a child. Input formation uses endpoints. Control uses booleans only.
    seen_inside=False;seen_outside=False;insideQ=False
    prev_inside=False;prev_q=False;active=False
    matched=False;whole=False;early=False
    track=False;missed=False;at_end=False
    cols=[(I[0]<=i<=I[1],Q[0]<=i<=Q[1],any(j==i for j,k in Y),any(k==i for j,k in Y),
           any(j<=i<=k for j,k in Y)) for i in range(n)]
    for inside,q,begin,end,mask in cols:
        if whole:
            assert inside
            whole=False
        if begin:
            assert not active and inside
            active=True;early=not seen_inside
            # q must begin here as well.
            track=q and not prev_q
        assert mask==active and (not active or inside)
        assert not end or active
        if active:track=track and q
        if at_end:
            if not q:matched=True
            at_end=False
        if end:
            at_end=track
            whole=early
            active=False
        if not inside and prev_inside:seen_outside=True
        assert not inside or not seen_outside
        if q:insideQ=True
        if (inside and not q) or (not wide and q and not inside):missed=True
        prev_inside=inside;prev_q=q;seen_inside|=inside
    # Guard child=I via a direct extra boolean (incl. adjacent children).
    # If the first child begins with I and ends with I this is not a legal row.
    assert seen_inside and insideQ and not active
    assert not whole
    if not missed:return 1
    if matched or at_end:return 0


def eq_code(I,Y):
    p=scale(I)
    large=[y for y in Y if scale(y)==p]
    assert len(large)<=1
    # Public p and a bit distinguishing |I| from the sole long child.
    pos=((width(I)^width(large[0])).bit_length()-1 if large else 0)
    return p,pos,(width(I)>>pos)&1


def eq_read(msg,Q):
    p,pos,bit=msg
    return int(scale(Q)==p and (width(Q)>>pos)&1==bit)


def witnesses(k,t=12):
    out=[]
    for r in range(t):
        I=(t-r,t+r+1)
        if r:
            Y=[(I[0]+1,I[1]-1)]
            out.append((I,Y))
    for j in range(len(out)):
        for i in range(j):
            Q=out[j][1][0]
            assert classify(*out[i],Q,True)==1 and classify(*out[j],Q,True)==0
    shift={(i,j):(out[j][0],[out[i][0]]) for i,j in combinations(range(len(out)),2)}
    for i,j,l in combinations(range(len(out)),3):
        Q=out[j][0]
        assert classify(*shift[i,j],Q,False)==1 and classify(*shift[j,l],Q,False)==0
    return dict(clique=len(out),shift=len(shift),limit=k)


def exhaustive():
    num=cases=qcount=equal=sup=0
    for n in range(1,8):
        seg=[(l,r) for l in range(n) for r in range(l,n)]
        def partitions(I,start):
            yield ()
            for x in seg:
                if x==I or not sub(x,I) or x[0]<start:continue
                for tail in partitions(I,x[1]+1):yield (x,)+tail
        for I in seg:
            for Y in partitions(I,I[0]):
                cases+=1
                msg=eq_code(I,Y)
                for Q in seg:
                    num+=1
                    for wide in (False,True):
                        v=classify(I,Y,Q,wide)
                        assert v==row_scan(n,I,Y,Q,wide),(n,I,Y,Q,wide,v)
                        if v is None:continue
                        qcount+=1
                        if wide:
                            assert scale(Q)<=scale(I) if not v else scale(Q)>=scale(I)
                            if scale(Q)==scale(I):
                                same=[t for t in Y if scale(t)==scale(I)]
                                assert len(same)<=1 and (Q not in same)==bool(v)
                            sup+=1
                        else:
                            assert eq_read(msg,Q)==v
                            equal+=1
    return dict(rows=cases,tests=2*num,valid=qcount,exact=equal,superset=sup)


def block_bounds(r,K,z):
    # number of leaves per child, correct child, and left boundary
    for d in reversed(range(z)):
        size=K**d
        digit=(r//size)%K
        lo=(r//(size*K))*size*K
        yield size,digit,lo


def dyad(prefix,depth,last):
    n=1<<(last-depth)
    return (prefix*n,(prefix+1)*n-1)


def dyadic_instances():
    rng=Random(119028);events=outer=inner=skip=0
    samples=[]
    for K,z in ((2,3),(3,2),(4,2),(2,5),(6,2)):
        H=(4*z*z).bit_length()
        size=K**z;last=H*size
        for r in range(size):
            dep=H*r
            for _ in range(16):
                events+=1
                x=rng.getrandbits(dep);I=dyad(x,dep,last)
                Y=[];yes=[]
                for block,d,lo in block_bounds(r,K,z):
                    for i in range(d):
                        s=H*(lo+(i+1)*block)
                        assert s<=dep
                        yes.append(dyad(x>>(dep-s),s,last))
                    t=H*(lo+(d+1)*block)
                    assert t>=dep+H
                    Y.append(dyad((x<<(t-dep))+rng.getrandbits(t-dep),t,last))
                Y.sort()
                if any(p[1]>=q[0] for p,q in zip(Y,Y[1:])):
                    skip+=1;continue
                assert all(sub(q,I) and q!=I and classify(I,Y,q,True)==0 for q in Y)
                assert all(classify(I,Y,q,True)==1 for q in yes)
                outer+=len(yes);inner+=len(Y)
                if r==size//2 and len(samples)<3 and K==2 and z==3:
                    samples.append(dict(k=z,K=K,n=1<<last,r=r,I=I,Y=Y,supersets=yes))
    return dict(trees=events,overlap=skip,positiveQueries=outer,negativeQueries=inner,examples=samples)

def mean_table(event):
    """Conditional mean of a binary-tree event at every prefix, exact."""
    t=len(event)
    assert t>0 and not t&(t-1)
    a=[[F(x) for x in event]]
    while t>1:
        row=a[-1]
        a.append([(row[i]+row[i+1])/2 for i in range(0,t,2)])
        t//=2
    return a[::-1]


def martingale(K,z,mask,rng):
    Q=K**z
    ev=[[rng.randrange(2 if u%3 else 5)==0 for _ in range(1<<u)] for u in range(Q+1)]
    pr=[mean_table(a) for a in ev]
    ctx=Counter()
    def induction(lo,layer):
        width=K**(z-layer)
        if layer==z:return {lo:[F(1)]*(1<<lo)},1
        length=width//K
        output={};bound=None
        for i in range(K):
            child=lo+i*length
            W,M=induction(child,layer+1)
            if bound is None:bound=M
            assert M==bound
            if layer not in mask:
                output.update(W)
                continue
            t=child+length
            weights=[]
            for u,A in W.items():
                X=[]
                for x,val in enumerate(A):
                    before=all(not ev[v][x>>(u-v)] for v in range(lo+length,t,length))
                    X.append(val*pr[t][u][x] if before else F(0))
                output[u]=X
                weights.append(mean_table(X))
            # The key tower equality, at *all* entrance prefixes.
            C=[]
            for x in range(1<<t):
                before=all(not ev[v][x>>(t-v)] for v in range(lo+length,t,length))
                amount=sum(A[x>>(t-u)] for u,A in W.items())
                C.append(amount if before and ev[t][x] else F(0))
            target=mean_table(C)[child]
            for x in range(1<<child):
                assert sum(a[child][x] for a in weights)==target[x]
                ctx['tower']+=1
        value=bound*(32*(K-1).bit_length() if layer in mask else K)
        # Uniform bound on every conditional suffix expectation.
        tape=None
        for j in range(lo+width-1,lo-1,-1):
            if tape is None:tape=output[j]
            else:tape=[w+(tape[2*i]+tape[2*i+1])/2 for i,w in enumerate(output[j])]
            assert all(0<=x<=value for x in tape)
            ctx['suffix']+=len(tape)
        return output,value
    S,bd=induction(0,0)
    total=sum(sum(vals)/len(vals) for u,vals in S.items());assert total<=bd
    # Exact-target version, arbitrary correlated flags at different times.
    a=F(0);xs=[]
    for u in range(Q+1):
        for x in range(1<<u):
            y=F(int(ev[u][x]))
            for t in range(u+1,Q+1):y*=1-pr[t][u][x]
            a+=y/F(1<<u)
    for x in range(1<<Q):
        d=0;y=0
        for u in range(Q,-1,-1):
            if ev[u][x>>(Q-u)]:y+=exp(-d);d+=1
        xs.append(y)
    assert float(a)<=sum(xs)/len(xs)+1e-10<=1/(1-exp(-1))+1e-9
    return dict(K=K,z=z,mask=sorted(mask),observed=str(total),bound=bd,exactMass=str(a),**ctx)


def audit():
    rng=Random(920612);allrows=[]
    for K,z in ((2,2),(2,3),(3,2),(4,1)):
        for mask in range(1<<z):
            allrows.append(martingale(K,z,{i for i in range(z) if mask>>i&1},rng))
    return dict(table=exhaustive(),examples=witnesses(1),dyadic=dyadic_instances(),conditional=allrows)


if __name__=='__main__':
    v=audit();print(v['table'],v['examples'])
    print({k:sum(t.get(k,0) for t in v['conditional']) for k in ('tower','suffix')})
