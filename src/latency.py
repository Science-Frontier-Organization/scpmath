"""E10. Exact finite check of the alternating evidence model.
A waiting schedule includes the cost of each irreversible change of direction.
Fractions throughout the primal/dual solver; no optimization package required.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import exp,log,log1p,ceil


def schedules(j,H,now=()):
    # No reason to pay for a switch followed immediately by a guess.
    for n in range(H+1):
        if n or not now:
            for guess in (0,1):yield now+(n,),guess
        if j>1 and H-n>=2:
            yield from schedules(j-1,H-1-n,now+(n,))


def distribution(j,seq,guess,e):
    d=sum(seq)+len(seq)-1
    probs=[F(0)]*(d+1)
    t=0;mass=F(1)
    for a,k in enumerate(seq):
        if a:t+=1
        if (j-1-a)%2==e:
            for _ in range(k):
                mass/=2;t+=1;probs[t]+=mass
        else:t+=k
    err=mass if e!=guess else F(0)
    probs[t]+=mass
    assert t==d and sum(probs)==1
    return err,tuple(probs)


def simplex(A,b,obj):
    """Maximize obj*x over A*x<=b,x>=0,b>=0 (slack start).
    Return both certificates in the original coordinates.
    """
    n=len(obj);m=len(b)
    assert all(t>=0 for t in b)
    table=[list(row)+[F(i==j) for j in range(m)]+[d] for i,(row,d) in enumerate(zip(A,b))]
    table.append([-t for t in obj]+[F(0)]*(m+1))
    basis=list(range(n,n+m));steps=0
    while True:
        enter=next((i for i,c in enumerate(table[-1][:-1]) if c<0),None)
        if enter is None:break
        _,_,leave=min((r[-1]/r[enter],basis[j],j)
                      for j,r in enumerate(table[:-1]) if r[enter]>0)
        v=table[leave][enter]
        table[leave]=[z/v for z in table[leave]]
        for j,r in enumerate(table):
            if j==leave or not r[enter]:continue
            table[j]=[x-r[enter]*y for x,y in zip(r,table[leave])]
        basis[leave]=enter
        steps+=1;assert steps<500
    x=[F(0)]*n
    for i,k in enumerate(basis):
        if k<n:x[k]=table[i][-1]
    y=table[-1][n:n+m]
    assert min(x+y)>=0
    dot=lambda c,z:sum(r*v for r,v in zip(c,z) if r and v)
    assert all(dot(a,x)<=d for a,d in zip(A,b))
    assert all(dot(a,y)>=z for a,z in zip(zip(*A),obj))
    assert dot(obj,x)==dot(b,y)==table[-1][-1]
    return x,y,steps


class Instance:
    def __init__(self,j,H,L):
        self.j=j;self.H=H;self.L=L;self.eps=F(1,1<<L)
        self.cases=list(schedules(j,H))
        self.err=[[],[]];self.dist=[[],[]]
        for s,g in self.cases:
            for e in (0,1):
                x,p=distribution(j,s,g,e)
                self.err[e].append(x);self.dist[e].append(p)
        self.start={self.cases.index(((L,),j%2)):F(1)}
        self.n=len(self.cases)

    def cost(self,c):
        return [[sum(p[t]*v for t,v in enumerate(c[:len(p)]) if v) for p in sums]
                for sums in self.dist]

    def solve(self,c,limits=(),initial=None):
        # Mix a known feasible policy with all deterministic paths.
        start=initial or self.start;N=self.n
        mean=lambda r,f:sum(r[i]*z for i,z in f.items())
        rows=list(self.err);rhs=[self.eps]*2
        for test,alpha in limits:
            rows.extend(test);rhs.extend([alpha]*2)
        best=max(mean(t,start) for t in c)
        rows=rows+c;rhs.extend([best]*2)
        A=[];b=[]
        for i,(r,z) in enumerate(zip(rows,rhs)):
            val=mean(r,start)
            A.append([v-val for v in r]+[F(i>=len(rows)-2)])
            b.append(z-val)
        A.append([F(1)]*N+[F(0)]);b.append(F(1))
        x,y,count=simplex(A,b,[F(0)]*N+[F(1)])
        P={i:t for i,t in enumerate(x[:-1]) if t}
        remain=F(1)-sum(P.values())
        for i,v in start.items():
            if remain:P[i]=P.get(i,0)+remain*v
        assert sum(P.values())==1
        vals=[mean(r,P) for r in rows]
        assert max(vals[-2:])==best-x[-1]
        assert all(u<=v for u,v in zip(vals,rhs))
        # Direct original dual certificate: positive multipliers on moments sum to 1.
        mult=y[:-1];V=sum(mult[-2:])
        assert V>=1
        mult=[z/V for z in mult]
        lb=min(sum(a*z for a,z in zip(col,mult)) for col in zip(*rows))
        lb-=sum(z*y for z,y in zip(rhs[:-2],mult[:-2]))
        assert lb==best-x[-1],(V,lb,best-x[-1])
        return P,dict(value=str(lb),approx=float(lb),pivots=count,
                      scores=list(map(str,vals)),dual=list(map(str,mult)),
                      weights=[dict(wait=self.cases[i][0],guess=self.cases[i][1],mass=str(z))
                               for i,z in sorted(P.items())])

    def report(self,times):
        Z=range(self.H+1)
        first=self.cost([F(t) for t in Z])
        second=self.cost([F(t*t) for t in Z])
        optimal,v=self.solve(first)
        _,second_v=self.solve(second)
        data=[]
        for t in times:
            cost=self.cost([F(k>t) for k in Z])
            u,tail=self.solve(cost)
            lim=F(tail['value'])
            old=[sum(c[i]*z for i,z in optimal.items()) for c in cost]
            bind={}
            for goal in sorted({lim,F(1,8),F(1,16)}):
                if goal<lim:continue
                _,res=self.solve(first,[(cost,goal)],u)
                bind[str(goal)]=res
            data.append(dict(time=t,oldTail=list(map(str,old)),optimalTail=tail,withBound=bind))
        return dict(levels=self.j,deadline=self.H,L=self.L,eps=str(self.eps),
                    schedules=self.n,mean=v,second=second_v,percentiles=data)

def profile(L,j,p,beta,lam):
    # Continuous stage sizes, ordered from first to last.
    # Verified on the deterministic staircase surrogate, not a simulation
    # of astronomical waiting times.
    moment=[float(L)]
    for _ in range(j-1):moment.append(p*log1p(moment[-1]/p))
    moment.reverse()
    c=max(t*exp(-old/p) for old,t in zip([0.]+moment,moment))
    assert c<=j*moment[0]*(1+1e-12)
    g=[1.]
    for _ in range(j-1):g.append(1+g[-1]/beta)
    B=L**(1/g[-1]);shape=[L**(z/g[-1]) for z in g]
    assert all(abs(log(t/B)-(log(old)/beta))<=1e-10 for old,t in zip([1.]+shape,shape))
    risk=float(L)
    for _ in range(j-1):risk=log1p(risk)+min(lam,1)*risk
    modes=[]
    for v in range(j):
        x=(min(lam,1)**v)*L
        for _ in range(j-1-v):x=log1p(x)
        modes.append(x)
    assert max(modes)<=risk*(1+1e-12)<=2**(j-1)*max(modes)*(1+1e-10)
    return dict(L=L,j=j,p=p,beta=beta,lam=lam,Rp=moment[0],psi=B,risk=risk,modes=modes)


def audit():
    sol=[Instance(*args).report(ts) for args,ts in [((1,8,6),[3,5]),((2,16,12),[4,6,8,10,12]),
                                                   ((3,10,8),[4,6,8])]]
    ct=0;samples=[]
    for L,j,p,beta,lam in product((25,1200,10**5,10**12),(1,2,3,4,5),(1,2,30,10000),
                                  (0.5,1,1.5,2),(0,1e-6,0.125,1,3)):
        z=profile(L,j,p,beta,lam)
        ct+=1
        if L==10**12 and j==3 and beta==1 and p==2:samples.append(z)
    return dict(staircaseCases=ct,examples=samples,LP=sol)


if __name__=='__main__':
    for obj in audit()['LP']:
        print(obj['levels'],obj['schedules'],obj['mean']['value'])
        for row in obj['percentiles']:
            print(row['time'],row['optimalTail']['value'],{k:v['approx'] for k,v in row['withBound'].items()})
