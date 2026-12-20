"""C9. The blank alphabet forms a chain of idempotents.
Each terminal state absorbs all input. All binary words of columns are legal.
The external budget d counts every nonblank column, including suffix marks.
"""
from itertools import product
from random import Random
from math import prod
from functools import lru_cache

def step(v,x,z):
    # States 0,1 = bottom flag, 2..r = levels, -1,-2 = terminals 0,1.
    if v<0 or z=='!':return v
    if v>=2:
        if z=='.':return -1 if x>=v else v
        if z=='+' and x==v:return v-1 if v>2 else 0
        return -1
    if z=='+':return -1
    a=int(v==1 or x>0)
    if z=='?':return -1-a
    assert z=='.'
    return a

def machine(r,w,q):
    v=r if r>1 else 0
    for x,z in zip(w,q,strict=True):v=step(v,x,z)
    return int(v==-2)

def semigroup(r):
    ids=tuple(range(-2,r+1))
    images=[tuple(step(v,x,'.') for v in ids) for x in range(r+1)]
    assert len(set(images))==r+1 and images[0]==ids
    for a,b in product(range(r+1),repeat=2):
        assert tuple(images[b][v+2] for v in images[a])==images[max(a,b)]
    return dict(states=len(ids),blankImages=images,rho=r)

def archive(r,w,d):
    # Width-independent elementary O_r((1+d)^r log n) recording scheme
    # establishing the absence of a fixed-budget linear witness.
    def rec(j,p):
        u=[]
        for i in range(p,len(w)):
            if w[i]>=j:
                u.append((i,j==w[i],rec(j-1,i+1) if j>1 and j==w[i] else ()))
                if len(u)==d:break
        return tuple(u)
    return rec(r,0) if d else ()
def answer(a,r,q):
    j=r;k=0
    for i,c in enumerate(q):
        if k<len(a) and a[k][0]==i:
            hit,equal,B=True,a[k][1],a[k][2];k+=1
        else:hit=False
        if c=='!':continue
        if j>=2:
            if c=='.' and not hit:continue
            if c!='+' or not hit or not equal:return 0
            a=B;j-=1;k=0
        else:
            if c=='+':return 0
            # After a positive hit the flag stays one until + or ?.
            if hit or c=='?':
                if c=='?':return int(hit)
                for c in q[i+1:]:
                    if c in '+?':return int(c=='?')
                return 0
    return 0

def pack(r,n,d,bits):
    t=0
    while (t+1)*r<=d and (t+1)**r*r<=n:t+=1
    assert t
    m=t**r
    heads=sum(t**i for i in range(1,r))
    L=(n-heads)//m
    assert L>=1
    h=(L+1).bit_length()-1
    w=[];info=[]
    def build(j,prefix):
        prev=[]
        if j==1:
            for k in range(t):
                p=len(w);u=next(bits)
                assert 0<=u<1<<h
                w.extend(int(i==u) for i in range(L))
                info.append((prefix,p,prev[:],u))
                if u<L:prev.append(p+u)
        else:
            for k in range(t):
                i=len(w);w.append(j)
                path=prefix+[(l,'!') for l in prev]+[(i,'+')]
                build(j-1,path)
                prev.append(i)
    build(r,[])
    assert len(info)==m and len(w)==heads+m*L
    w.extend([0]*(n-len(w)))
    return w,info,(t,m,L,h)

def testbit(r,n,d,seed,constant=None):
    # First compute the public layout with all bits zero.
    dummy,pattern,(t,m,L,h)=pack(r,n,d,iter([0]*n))
    rng=Random(seed)
    raw=[rng.getrandbits(h) if constant is None else constant for b in range(m)]
    w,info,stats=pack(r,n,d,iter(raw));A=archive(r,w,d)
    most=0
    for k,(_,_,_,target) in enumerate(info):
        for j in range(h):
            # Rebuild query-side prefix from earlier bits only. No access
            # to the target bit or the remaining history, even for skips.
            prefix=raw[:k]+[(target>>(j+1))<<(j+1)]+[0]*(m-k-1)
            _,body,_=pack(r,n,d,iter(prefix))
            path,p,prev,upper=body[k]
            z=['.']*n
            for i,c in path:z[i]=c
            for i in prev:z[i]='!'
            z[p+upper+(1<<j)-1]='?'
            q=''.join(z)
            cost=sum(c!='.' for c in q)
            assert cost<=d
            most=max(most,cost)
            v=machine(r,w,q)
            assert v==answer(A,r,q)==1-((target>>j)&1)
    return [r,n,d,t,m,L,h,m*h,most]
def audit():
    small=total=0;coverage={}
    for r,top in [(1,5),(2,4),(3,4),(4,3)]:
        for n in range(1,top+1):
            for w in product(range(r+1),repeat=n):
                tables=[archive(r,w,d) for d in range(n+1)]
                for q in product('.!+?',repeat=n):
                    d=sum(c!='.' for c in q)
                    y=machine(r,w,q)
                    assert answer(tables[d],r,q)==y,(r,w,q,tables[d])
                    if d<r:assert y==0
                    small+=1
    rows=[]
    for n in [16,55,151,260]:
        for r in range(1,6):
            for d in [r,2*r,3*r,6*r]:
                row=testbit(r,n,d,108*n+r+d)
                total+=row[-2]
                if n==260:rows.append(row)
    return dict(blank=[semigroup(r) for r in range(1,6)],allPairs=small,
                augmentedBits=total,r_n_d_t_m_L_h_bits_maxCharge=rows)
if __name__=='__main__':print(audit())
