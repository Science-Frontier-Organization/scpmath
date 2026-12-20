"""B5 independent forward checks. Intrinsic lengths, no plugin dependence.
Rational examples run on the real physical band using quarter units. The
irrational examples run in Q(sqrt(2)), with exact comparisons from blocks.
"""
from math import gcd
from collections import deque
from itertools import product
from random import Random
from fractions import Fraction as F
from blocks import Quad,lift,ceildiv
from shocks import profile

def intpath(lo,hi,s,t,a,b):
    seen={s:''};q=deque([s])
    assert lo<=s<=hi and lo<=t<=hi
    while t not in seen:
        u=q.popleft()
        for v,c in [(u+a,'+'),(u-b,'-')]:
            if lo<=v<=hi and v not in seen:
                seen[v]=seen[u]+c;q.append(v)
    return seen[t]

def down(h):return ''.join('+' if x=='-' else '-' for x in h)
def verify(w,z,a,b,th,items,queries,full=True,flip=False):
    ps=None;rows=[];ans=[]
    for code,u in items:
        h=down(u) if flip else u
        word=tuple(a if c=='+' else -b for c in h)
        new=profile(word,w,z),profile(tuple(-x for x in word),w,w-z)
        if ps is None:ps=new
        assert new==ps,(a,b,w,th,h)
        out=[];values=[]
        for i,j in queries:
            assert h[i]!=h[j]
            x=z
            for t,d in enumerate(word):
                if t!=i and t!=j:x=min(w,max(0,x+d))
            out.append(int(x>=th));values.append(x)
        if full:
            assert out==[int(t)^flip for t in code],(a,b,w,th,u,code,out,values,queries)
        rows.append(tuple(out));ans.append([str(v) for v in values])
    assert len(set(rows))==len(items)
    if not full:
        assert all(sum(x!=y for x,y in zip(v,u))==1 for v,u in zip(rows,rows[1:]))
    return dict(words=len(items),n=len(items[0][1]),queries=len(queries),
                probes=len(items)*len(queries),first=ans[0],last=ans[-1])

def rational(a,b,w,th,r=3,detail=False):
    # a,b are integer A,B; w and th are in quarter units.
    # The model is measured from an arbitrary initial 1/4 in physical units.
    J=(th+3)//4
    N=(w-th)//4+J
    assert a>=1 and b>=1 and gcd(a,b)==1 and 0<th<=w
    flip=a>b
    a0,b0=4*a,4*b
    m=a+b
    if flip:a,b=b,a;J=N-J+1
    pre='+'*ceildiv(w,4*a)
    items=[];queries=[]
    if N>m:
        L=N-m
        q,t=divmod(b,a)
        s=L+b+t
        lead=pre+intpath(L,N,N,s,a,b)
        f='-'+'+'*q
        v=intpath(L,N,L+2*a,s,a,b)
        A=f+'+-+'+v;B=f+'-++'+v
        end=intpath(L,N,s,L,a,b)+intpath(L,N,L,N,a,b)+intpath(1,N,N,J,a,b)
        for i in range(r):
            j=len(lead)+len(A)*i
            queries.append((j,j+len(f)+2))
        for code in product((0,1),repeat=r):
            h=lead+''.join((A,B)[bit] for bit in code)+end
            items.append((code,h))
        mode='linear'
    elif N==m:
        if a==b==1 and w>4*m:
            H,S='-+-+','--++'
        else:
            u=N;H=''
            for j in range(m):
                c='+' if u+a<=N else '-'
                u=u+a if c=='+' else u-b
                H+=c
            assert u==N and H[-1]=='+'
            S='+'*m
        t=ceildiv(m,b)
        left=m-(t-1)*b
        for i in range(r):
            h=pre+''.join((S if j==i else H)+H for j in range(r))+'-'*t+intpath(1,N,left,J,a,b)
            items.append((str(i),h))
        queries=[(len(pre)+2*(j+1)*len(H)-1,len(pre)+2*r*len(H)) for j in range(r-1)]
        mode='log'
    else:
        # Consecutive m-1 steps visit m different residues, hence reset.
        return None
    z=verify(w,1,a0,b0,th,items,queries,mode=='linear',flip)
    if detail:
        z['queriesAtZeroBased']=queries
        z['wordsEncoded']=[down(h) if flip else h for _,h in items]
    return dict(A=a0//4,B=b0//4,W=str(F(w,4)),threshold=str(F(th,4)),N=N,
                mode=mode,reflected=flip,valueUnit="1/4",**z)

def reach(x,lo,hi,t,v,a,b):
    # Move into a width-m subband containing an open piece of (t,v).
    m=a+b
    assert lo<=x<=hi and lo<=t<v<=hi and hi-lo>=m
    L=max(lo,min(t,hi-m))
    ans=''
    for _ in range(100000):
        if t<x<v:return x,ans
        if x<L or (x<L+m and x+a<L+m):
            x+=a;ans+='+'
        else:x-=b;ans+='-'
        assert lo<=x<=hi
    raise AssertionError('arc not reached')

def wide_irr(a,b,w,theta,r=3):
    a0,b0=a,b
    flip=a>b
    if flip:a,b=b,a
    t=w-theta if flip else theta
    m=a+b
    eta=min(w-m,a)/16
    L=w-m-4*eta
    u=w;pre='+'*ceildiv(w,a)
    q=ceildiv(b,a)-1
    rem=b-q*a
    pieces=[];queries=[]
    now=len(pre)
    for _ in range(r):
        center=w-m+b+rem
        s,move=reach(u,L,w,center-2*eta,center-eta,a,b)
        f=move+'-'+'+'*q
        pieces.append((f+'+-+',f+'-++'))
        u=s-b-rem+2*a
        queries.append((now+len(move),now+len(f)+2))
        now+=len(f)+3
    u,p=reach(u,L,w,L,L+eta,a,b)
    u,z=reach(u,L,w,w-eta/2,w,a,b)
    if t==w:
        u,end=reach(u,4*eta,w,w-a,w-a+2*eta,a,b)
        end+='+'
    elif t<4*eta:
        u,end=reach(u,4*eta,w,b+t,b+4*eta,a,b)
        end+='-'
    else:
        u,end=reach(u,4*eta,w,t,min(w,t+2*eta),a,b)
    items=[(bits,pre+''.join(x[k] for x,k in zip(pieces,bits))+p+z+end)
           for bits in product((0,1),repeat=r)]
    stat=verify(w,w/3,a0,b0,theta,items,queries,True,flip)
    return dict(a=str(a0),b=str(b0),width=str(w),theta=str(theta),**stat)

def critical_irr(a,b,theta,n=216):
    w=a+b
    K=n//3
    z=[theta];sign=['']
    origin=ceildiv(w,min(a,b))
    for _ in range(2*K+1+origin):
        ch='+' if z[-1]>a else '-'
        z.append(z[-1]-a if ch=='+' else z[-1]+b)
        sign.append(ch)
    valid=[]
    for top in (True,False):
        sel=max if top else min
        i=z.index(sel(z[origin:origin+K+1]))
        if z[i]!=sel(z[i:i+K+1]):continue
        c,e=('+','-') if top else ('-','+')
        steps=ceildiv(w,b if top else a)
        assert sign[i-steps+2:i+1]==[e]*(steps-1)
        js=[j for j in range(i+1,i+K) if sign[j]==c and sign[j+1]==e]
        assert len(js)>2
        js=js[:5]
        cuts=[0]+[j+1-i for j in js]
        items=[]
        for r in cuts:
            h=c*(n-i-r-1)+''.join(reversed(sign[i+1:i+1+r]))+e+''.join(reversed(sign[1:i+1]))
            assert len(h)==n
            items.append((str(r),h))
        queries=[(n-j-1,n-i-1) for j in js]
        stat=verify(w,w/3,a,b,theta,items,queries,False)
        valid.append(dict(a=str(a),b=str(b),theta=str(theta),i=i,top=top,**stat))
    assert valid
    return valid

def narrow(a,b,w):
    # Test the non-reset word count and reconstruction with small integer letters.
    n=0;reset=0
    m=a+b
    for r in range(1,10):
        compact={}
        for h in product((a,-b),repeat=r):
            y,u=0,w;p=[0]
            for c in h:
                p.append(p[-1]+c)
                y=max(0,min(w,y+c));u=max(0,min(w,u+c))
            assert u-y==max(0,w-max(p)+min(p))
            if u==y:reset+=1
            else:
                j=p.index(min(p))
                phase=[((i-j)*a)%m for i in range(r+1)]
                assert h==tuple(x-y for x,y in zip(phase[1:],phase))
                assert compact.setdefault(j,h)==h
                if w<m and r>=m-1:raise AssertionError('long non-reset')
            n+=1
        assert len(compact)<=r+1
    return n,reset

def audit():
    rng=Random(394742)
    agg={};examples=[];count=reset=0
    for a,b in product(range(1,7),repeat=2):
        if gcd(a,b)!=1:continue
        m=a+b
        for w in range(max(1,m-2),m+1):
            x,y=narrow(a,b,w)
            count+=x;reset+=y
        for w in (4*m-3,4*m-1,4*m,4*m+1,4*m+2,4*m+4,4*m+7,8*m+1):
            for th in sorted({1,w,max(1,w//2),max(1,w-1),rng.randint(1,w)}):
                n=(w-th)//4+(th+3)//4
                for x in range(w+1):
                    phi=lambda t:(th+3)//4+(t-th)//4
                    assert (x>=th)==(phi(x)>=(th+3)//4)
                    for v in (4*a,-4*b,0):
                        assert phi(max(0,min(w,x+v)))==max(0,min(n,phi(x)+v//4))
                c=rational(a,b,w,th,r=4 if n<=m else 3)
                if c is None:continue
                key=c['mode']+('_reflected' if c['reflected'] else '')
                u=agg.setdefault(key,dict(cases=0,words=0,probes=0))
                u['cases']+=1;u['words']+=c['words'];u['probes']+=c['probes']
    for a,b,w,t in [(3,4,28,17),(3,4,30,18),(3,4,30,19),(3,4,32,17),
                    (4,3,30,18),(1,1,10,3),(1,1,10,4),(1,1,11,7)]:
        examples.append(rational(a,b,w,t,4,True))
    a,b=Quad(1),Quad(0,1)
    crit=[];wide=[]
    for A,B in [(a,b),(b,a)]:
        for T in (a/3,a,b,A+B):
            crit.extend(critical_irr(A,B,T))
        for delta in (a/2,a/8):
            for theta in (delta/32,a,A+B+delta):
                wide.append(wide_irr(A,B,A+B+delta,theta,2))
    return dict(rational=agg,narrow=dict(words=count,reset=reset),examples=examples,
                irrationalCritical=crit,irrationalWide=wide)
if __name__=='__main__':
    v=audit()
    print(v['rational'],v['narrow'])
    for z in v['examples']:print(z and (z['W'],z['N'],z['threshold'],z['first'],z['last']))
    for key in ('irrationalCritical','irrationalWide'):
        print(key,len(v[key]),sum(r['probes'] for r in v[key]),max(r['n'] for r in v[key]))
