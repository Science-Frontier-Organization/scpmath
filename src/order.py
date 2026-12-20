"""B7. Order-sensitive mixed erasures; every probe replayed in physical units.
The counter in an ordered tuple is always in chronological order. Rational
grids use quarters; the critical irrational example uses Q(sqrt(2)).
"""
from itertools import product
from math import gcd
from random import Random
from fractions import Fraction as F
from blocks import Quad,ceildiv
from width import intpath,verify,reach
from shocks import clip,profile,run


def staircheck(w,x,a,b,th,items,pairs,flip,reverse=False):
    # The chronological first erased symbol is + in the orientation of
    # the construction, or - if reverse. Items give the cut index in order.
    for k,(_,u) in enumerate(items):
        word=tuple(a if ((d=='+')!=flip) else -b for d in u)
        for r,(i,j) in enumerate(pairs):
            truth=run(word[:i]+word[i+1:j]+word[j+1:],w,x)>=th
            assert truth==((r>=k if reverse else r<k)^flip),(k,r,truth,flip,reverse,u)


def phys(A,B,w,th,flip=False):
    """Describe the oriented machine before optional reflection."""
    a,b=(B,A) if flip else (A,B)
    j=(th+3)//4
    n=j+(w-th)//4
    return a,b,n,n+1-j if flip else j


def hard(A,B,w,th,flip=False,bits=3):
    # Hard order - then + in the construction coordinates, with a>b.
    a,b,N,J=phys(A,B,w,th,flip)
    assert a>b and N>2*a
    c=a-b
    l=N-a-b
    s=l+2*b
    q,t=divmod(a,b)
    lead='+'*ceildiv(w,4*a)+intpath(l,N,N,s,a,b)
    fall='-'*q+'+'
    ret=intpath(l,N,l+t+a,s,a,b)
    chunks=['-+-'+fall+ret,'--+'+fall+ret]
    end=intpath(l,N,s,l,a,b)+intpath(l,N,l,N,a,b)+intpath(1,N,N-c,J,a,b)
    pairs=[(i,i+len(fall)+2) for i in range(len(lead),len(lead)+bits*len(chunks[0]),len(chunks[0]))]
    items=[(code,lead+''.join(chunks[d] for d in code)+end) for code in product((0,1),repeat=bits)]
    assert all(h[i]=='-' and h[j]=='+' for _,h in items for i,j in pairs)
    row=verify(w,1,4*A,4*B,th,items,pairs,True,flip)
    return dict(row=row,order='+-' if flip else '-+',firstWord=items[0][1] if not flip else None)


def stair(A,B,w,th,flip=False,r=4):
    # Construct from the physical top down. Probe + before - (unless reflected).
    a,b,N,J=phys(A,B,w,th,flip)
    assert N>=a+b
    m=a+b
    lead='+'*ceildiv(w,4*a)
    H='';x=N
    for _ in range(m):
        if x+a<=N:x+=a;H+='+'
        else:x-=b;H+='-'
        assert x>N-m
    assert x==N and H.endswith('+')
    t=ceildiv(N,b)
    edge=w>4*t*b
    if edge:
        assert t*b==N
        S='-'*t+intpath(0,N,0,N,a,b)
        assert len(S)%m==0
        H*=len(S)//m
    else:S='+'*m
    assert len(S)==len(H)
    after='-'*t+intpath(1,N,N-(t-1)*b,J,a,b)
    items=[(str(i),lead+''.join((S if j==i else H)+H for j in range(r))+after) for i in range(r)]
    pairs=[(len(lead)+2*(j+1)*len(H)-1,len(lead)+2*r*len(H)) for j in range(r-1)]
    assert all(h[i]=='+' and h[j]=='-' for _,h in items for i,j in pairs)
    row=verify(w,1,4*A,4*B,th,items,pairs,False,flip)
    staircheck(w,1,4*A,4*B,th,items,pairs,flip)
    return dict(row=row,edge=edge,order='-+' if flip else '+-')


def tail(u,eta,w,a,b,theta):
    # Given an upper track u and lower track <=u-4*eta.
    if theta==w:
        return reach(u,4*eta,w,w-a,w-a+2*eta,a,b)[1]+'+'
    if theta<4*eta:
        return reach(u,4*eta,w,b+theta,b+4*eta,a,b)[1]+'-'
    return reach(u,4*eta,w,theta,min(w,theta+2*eta),a,b)[1]


def hard_irr(A,B,w,theta,flip=False,bits=2):
    a,b=(B,A) if flip else (A,B)
    tau=w-theta if flip else theta
    assert a>b and w>2*a
    c=a-b
    eta=min(w-2*a,b)/16
    L=w-a-b-4*eta
    q=ceildiv(a,b)-1
    u=w
    lead='+'*ceildiv(w,a)
    size=len(lead);parts=[];pairs=[]
    for _ in range(bits):
        s,mv=reach(u,L,w,w-a+b-2*eta,w-a+b-eta,a,b)
        suffix='-'*q+'+'
        parts.append((mv+'-+-'+suffix,mv+'--+'+suffix))
        pairs.append((size+len(mv),size+len(mv)+q+3))
        size+=len(parts[-1][0])
        u=s-2*b+2*a-q*b
    u,v1=reach(u,L,w,L,L+eta,a,b)
    u,v2=reach(u,L,w,w-eta/2,w,a,b)
    end=v1+v2+tail(u-c,eta,w,a,b,tau)
    items=[(code,lead+''.join(chunk[v] for v,chunk in zip(code,parts))+end)
           for code in product((0,1),repeat=bits)]
    assert all(h[i]=='-' and h[j]=='+' for _,h in items for i,j in pairs)
    return verify(w,w/3,A,B,theta,items,pairs,True,flip)


def irr_stair(A,B,w,theta,flip=False,r=4):
    # Positive earlier, negative later. Virtual path terminates at W.
    a,b=(B,A) if flip else (A,B)
    tau=w-theta if flip else theta
    m=a+b;t=ceildiv(w,b)
    high=w-(t-1)*b
    eta=min(w-m,high,a,b)/16
    z=w;sign=[''];js=[]
    for _ in range(2000):
        take='+' if z>w-m+a else '-'
        if len(sign)>=2 and sign[-1]=='+' and take=='-' and prev>w-b+4*eta:
            js.append(len(sign)-1)
        sign.append(take);prev=z
        z=z-a if take=='+' else z+b
        assert w-m<z<=w
        if len(js)==r:break
    assert len(js)==r
    n=len(sign)+ceildiv(w,a)+1
    end='-'*t+tail(high,eta,w,a,b,tau)
    items=[(str(k),'+'*(n-k)+''.join(reversed(sign[1:k+1]))+end) for k in [0]+[j+1 for j in js]]
    pairs=[(n-j,n) for j in js]
    assert all(h[i]=='+' and h[j]=='-' for _,h in items for i,j in pairs)
    staircheck(w,w/3,A,B,theta,items,pairs,flip,True)
    return verify(w,w/3,A,B,theta,items,pairs,False,flip)

def critical(a,b,th,n,top):
    """R(n) via a monotone stack and a matching staircase in the longest window."""
    w=a+b
    z=[th];sig=['']
    for _ in range(n):
        if z[-1]>a:z.append(z[-1]-a);sig.append('+')
        else:z.append(z[-1]+b);sig.append('-')
    first=ceildiv(w,b if top else a)-1
    stack=[];best=(-1,None)
    for h in range(n,first-1,-1):
        while stack and ((z[stack[-1]]<=z[h]) if top else (z[stack[-1]]>=z[h])):
            stack.pop()
        r=(stack[-1] if stack else n+1)-1-h
        best=max(best,(r,h));stack.append(h)
    R,h=best
    gap=ceildiv(w,a if top else b)+2
    c,d=('+','-') if top else ('-','+')
    assert sig[h-first+1:h+1]==[d]*first,(R,h,z[h])
    js=[j for j in range(h+1,h+R-gap-1) if sig[j]==c and sig[j+1]==d]
    assert js,(R,h)
    choices=js[:4]
    items=[(str(k),c*(n-h-k-1)+''.join(reversed(sig[h+1:h+k+1]))+d+''.join(reversed(sig[1:h+1])))
           for k in [0]+[j-h+1 for j in choices]]
    pairs=[(n-j-1,n-h-1) for j in choices]
    row=verify(w,w/3,a,b,th,items,pairs,False)
    staircheck(w,w/3,a,b,th,items,pairs,False,top)
    return dict(R=R,h=h,available=len(js),order=c+d,theta=str(th),probe=row)


def first_symbol(u,a,b,w):
    # Greedy inversion of the non-strict terminal threshold.
    if u>a:return '+',u-a
    if u<=w-b:return '-',u+b
    return None,None


def narrow_test(a,b,w,th):
    assert w<a+b
    # x'_t from saturating a negative prefix, then using a shortest walk.
    seen={0:''}
    for depth in range(2000):
        new={}
        for x,v in list(seen.items()):
            for c,z in [('+',clip(x+a,w)),('-',clip(x-b,w))]:
                if z not in seen:new[z]=v+c
        if not new:break
        seen.update(new)
    else:raise AssertionError()
    h=0;u=th;active='';found=None;used=set()
    while True:
        if u in used:return None # non-narrow projected machine
        used.add(u)
        if found is None:
            good=[x for x in seen if u<=x<=b]
            for j in range(h+1):
                end=active[:j]+'+'+active[j:]
                x=0
                for c in end:
                    x=clip(x+(a if c=='+' else -b),w)
                    if x==w and good:
                        v=seen[good[0]]
                        found=(v,end,j)
                        break
                if found:break
        s,z=first_symbol(u,a,b,w)
        if not s:break
        h+=1;active=s+active;u=z
    return h,found


def brute_pair(a,b,w,th,n,*,flip=False,top=False):
    """Find any ordered disagreement in an identical exact side profile."""
    assert n<=13
    d={}
    for h in product((a,-b),repeat=n):
        k=profile(h,w,w//2),profile(tuple(-v for v in h),w,w-w//2)
        T=d.setdefault(k,{})
        for j,x in enumerate(h):
            if (x>0)!=top:continue
            for i in range(j+1,n):
                if h[i]==x:continue
                y=run(h[:j]+h[j+1:i]+h[i+1:],w,w//2)
                bit=int(y>=th)
                if T.setdefault((i,j),bit)!=bit:return True
    return False


def small():
    yes=no=pos=neg=0;eg=[]
    for a,b in [(1,1),(3,3),(3,2),(2,3),(2,4),(4,2),(4,3),(3,4),(5,5),(6,3)]:
        for w in range(1,a+b):
            for th in range(1,w+1):
                nd=narrow_test(a,b,w,th)
                if nd is None:continue
                size,found=nd
                if found:
                    v,end,j=found
                    lead='-'*ceildiv(w,b)
                    h=lead+v+'-'+end
                    k=lead+'-'*len(v)+'-'+end
                    t=len(lead)+len(v)
                    verify(w,w//2,a,b,th,[('0',k),('1',h)],[(t,t+1+j)])
                    pos+=1
                else:neg+=1
                n=8 if not found else max(8,len(h))
                if n<=11:
                    truth=brute_pair(a,b,w,th,n)
                    assert truth==bool(found),(a,b,w,th,n,truth,found)
                    yes+=truth;no+=not truth
                if (a,b,w) in ((3,3,5),(3,4,6),(4,3,6)):
                    eg.append(dict(a=a,b=b,w=w,theta=th,last=size,example=found))
    return dict(positive=pos,zero=neg,bruteYes=yes,bruteNo=no,examples=eg)

def encode(h,a,b,w,th,x):
    # Hard order, stored integers and one bit. r=1 is the latest symbol.
    c=a-b;m=a+b
    assert c>0 and m<=w<=2*a
    u=th;p=0
    n=len(h)
    for k,v in enumerate(reversed(h),1):
        pre=u;u-=v
        if u>w:return None
        if u<=0:break
        if u>w-c:p=k
    else:k=n+1;pre=u;v=0
    pth=th-sum(h[n-p:])
    r=k-1-p
    us=[pth]
    for d in reversed(h[n-k+1:n-p]):us.append(us[-1]-d)
    assert len(us)==r+1 and us[-1]==pre
    hmin=us.index(min(us[1:]),1) if r else 0
    first=int(h[n-p-1]>0) if r else 0
    # Store #positive symbols up to p, no real numbers.
    plus=sum(t>0 for t in h[n-p:])
    # The earlier untouched prefix is queried once or not at all.
    earlier=h[:n-k] if k<=n else ()
    base=int(run(earlier,w,x)>=u+c)
    success=0
    for j,d in enumerate(reversed(earlier),k+1):
        if d==-b:
            yes=run(earlier[:n-j]+earlier[n-j+1:],w,x)>=u+a
            if yes:success=j
    return p,k,hmin,plus,first,int(v>0),base,success


def decode(info,n,a,b,w,th,i,j):
    if info is None:return False
    p,k,hmin,plus,first,last,base,success=info
    if i<=p:return False
    if i>k:return True
    m=a+b
    u=th-a*plus+b*(p-plus)
    def offset(t):
        # t inverse steps contribute -a (mod m).
        x=-(t-hmin)*a
        while x<0:x+=m
        while x>=m:x-=m
        return x
    low=u-(a if first else -b)-offset(1)
    for r in range(p+1,min(k,n)+1):
        if r<k:u=low+offset(r-p)
        else:u-=a if last else -b
        live=u+(a-b if j<=r else a if i<=r else 0)
        if live<=0:return True
        if live>w:return False
    return bool(base) if j<=k else j<=success


def check_upper():
    rng=Random(236001)
    count=words=0
    for a,b in ((2,1),(4,1),(5,3),(7,3),(7,6),(12,1),(13,8)):
        for w in sorted({a+b,2*a,a+b+1}):
            for n in range(2,13):
                sample=product((a,-b),repeat=n) if n<9 else [rng.choices((a,-b),k=n) for _ in range(220)]
                for h in sample:
                    th=rng.randint(1,w);x=rng.randint(0,w)
                    msg=encode(h,a,b,w,th,x);words+=1
                    for j in range(1,n):
                        if h[j]!=a:continue
                        for i in range(j):
                            if h[i]!=-b:continue
                            truth=run(h[:i]+h[i+1:j]+h[j+1:],w,x)>=th
                            assert decode(msg,n,a,b,w,th,n-j,n-i)==truth,(h,msg,n,a,b,w,th,x,i,j)
                            count+=1
    return dict(words=words,queries=count)


def audit():
    hardCases=stairCases=edgeCases=probeCount=0
    for A,B in product(range(1,8),repeat=2):
        if gcd(A,B)!=1:continue
        m=A+B
        for w in sorted({4*m-1,4*m,4*m+1,8*max(A,B)+1,8*max(A,B)+4,4*(m+1)+2}):
            for th in sorted({1,4,w//2,w}):
                for flip in (False,True):
                    a,b,N,J=phys(A,B,w,th,flip)
                    if N<m:continue
                    p=stair(A,B,w,th,flip)
                    stairCases+=1;edgeCases+=p['edge'];probeCount+=p['row']['probes']
                    if a>b and N>2*a:
                        v=hard(A,B,w,th,flip)
                        hardCases+=1;probeCount+=v['row']['probes']
    x=Quad(1);y=Quad(0,1)
    irr=[];win=[]
    for flip in (False,True):
        A,B=(x,y) if flip else (y,x)
        for w in (2*y+x/2,2*y+x/8):
            for th in (w,x,x/24):irr.append(hard_irr(A,B,w,th,flip))
        for a,b in ((x,y),(y,x)):
            w=a+b+x/4
            for th in (w,x,x/24):irr.append(irr_stair(a,b,w,th,flip))
        for th in (x/3,x,y,x+y):
            win.append(critical(x,y,th,130,flip))
    for q in (17,47):
        a=Quad(F((q-1)//3,q),F(1,10**8))
        for top in (False,True):
            v=critical(a,1-a,1,10*q,top)
            assert v['R']==(9*q if top else q-1)
            win.append(dict(v,a=str(a)))
    return dict(rational=dict(linearHardOrder=hardCases,staircases=stairCases,safeEdges=edgeCases,queries=probeCount),
                wideIrrational=irr,critical=win,narrow=small(),compression=check_upper())


if __name__=='__main__':
    t=audit()
    print(t['rational'],t['compression'],len(t['wideIrrational']),len(t['critical']))
    print(t['narrow'])
