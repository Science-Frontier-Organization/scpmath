"""F10-F11. Independent finite and boundary checks for polynomial designs.
Uses only Python standard library. No private inputs. Time-varying policies are
handled by the lower-bound proof, not by a simulation of the worst adaptive one.
"""
from fractions import Fraction as F
from math import pi,sin,cos,log,exp,sqrt,ceil,fsum,comb
from cmath import exp as cexp
from random import Random
from itertools import product,combinations

def solve(A,b):
    n=len(b)
    a=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return None
        a[i],a[j]=a[j],a[i]
        h=a[i][i]
        a[i]=[x/h for x in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                w=a[j][i]
                a[j]=[x-w*y for x,y in zip(a[j],a[i])]
    return [u[-1] for u in a]

def vertex_min(x,delta):
    # All possible breakpoints of the affine terms in (c,E).
    n=len(delta)
    faces=[]
    for t in x:
        for z in [-1,1]:faces.append(([t**(k+1) for k in range(n)]+[z],F(1)))
    for k in range(n):faces.append(([int(i==k) for i in range(n+1)],0))
    best=None
    for sub in combinations(faces,n+1):
        ans=solve(*zip(*sub))
        if ans is None:continue
        v,c=ans[-1],ans[:-1]
        if any(abs(1-sum(a*t**(j+1) for j,a in enumerate(c)))>v for t in x):continue
        score=v+sum(abs(a)*d for a,d in zip(c,delta))
        if best is None or score<best[0]:best=score,c,v
    return best

def vertex_dual(x,delta):
    # Vertex of the signed-measure polytope restricted to x. Enumerate support,
    # optional l1 face, and active moments with their signs.
    best=(F(0),[F(0)]*len(x))
    n=len(delta)
    for u in range(1,min(len(x),n+1)+1):
        for idx in combinations(range(len(x)),u):
            y=[x[i] for i in idx]
            for active in combinations(range(n+1),u):
                acts=[j for j in active if j]
                for signs in product((-1,1),repeat=u if 0 in active else 0):
                    A=[[t**j for t in y] for j in acts]
                    if signs:A.append(signs)
                    for pm in product((-1,1),repeat=len(acts)):
                        rhs=[s*delta[j-1] for s,j in zip(pm,acts)]
                        if signs:rhs.append(F(1))
                        sig=solve(A,rhs)
                        if sig is None or sum(map(abs,sig))>1 or sum(sig)<=best[0]:continue
                        if any(abs(sum(w*t**j for w,t in zip(sig,y)))>d for j,d in enumerate(delta,1)):continue
                        best=sum(sig),[sig[idx.index(i)] if i in idx else F(0) for i in range(len(x))]
    return best

def finite():
    x=[F(1,5),F(7,20),F(13,20),F(4,5)]
    rows=[]
    for n in [1,2,3]:
        for m in (0,1,5,25,100):
            delta=[F(m*k,500) for k in range(1,n+1)]
            e,c,r=vertex_min(x,delta)
            v,z=vertex_dual(x,delta)
            assert e==v
            rows.append(dict(n=n,delta=list(map(str,delta)),
                    value=str(e),coefficients=list(map(str,c)),approx_error=str(r),
                    witness=list(map(str,z))))
    return dict(grid=[str(t) for t in x],results=rows)

def quad(a,b,d,n):
    radius=d*sqrt(b)
    A,D=a/radius,b/radius
    # First interval: x = midpoint + halfwidth cos theta
    xs=[(A+D+(D-A)*cos(pi*(i+.5)/n))/2 for i in range(n)]
    weights=[1/sqrt((1/D-x)*(1/A-x)) for x in xs]
    Z=fsum(weights)*pi/n
    mu=[w*pi/(Z*n) for w in weights]
    U=fsum(w*log(1/x) for w,x in zip(mu,xs))
    # Integral from 0 to A by x=A(1-t^2).
    ys=[A*(1-((i+.5)/n)**2) for i in range(n)]
    def f(x):return 2*sqrt(A)/sqrt((D-x)*(1/D-x)*(1/A-x))
    mid=fsum(f(y) for y in ys)/n
    trap=(fsum(f(A*(1-(i/n)**2)) for i in range(1,n))+(f(A)+f(0))/2)/n
    ell=(2*mid+trap)/3
    G=U+pi/Z*ell
    assert 0<U<G
    return (A,D,Z,U,G,1-U/G),xs,mu

def independently_G(A,D,Z):
    # Evaluate on the slit at its left endpoint. Subtract the arcsine
    # logarithmic singularity analytically (mean log(x-A)=log((D-A)/4)).
    n=8192
    const=1/sqrt((1/D-A)*(1/A-A))
    x=[(A+D+(D-A)*cos(pi*(i+.5)/n))/2 for i in range(n)]
    def f(t):
        h=1/sqrt((1/D-t)*(1/A-t))
        return h*log(1-A*t)-(h-const)*log(t-A)
    return (fsum(f(t) for t in x)/n-const*log((D-A)/4))*pi/Z

def fft(v):
    n=len(v)
    if n==1:return v
    a,b=fft(v[::2]),fft(v[1::2])
    c=[u*cexp(-2j*pi*i/n) for i,u in enumerate(b)]
    return [u+t for u,t in zip(a,c)]+[u-t for u,t in zip(a,c)]

def angles(x,mu,L):
    # phi(e^it) = -exp(i[t+2 sum E(x^j) sin(jt)/j]).
    terms=[];row=mu
    for i in range(1,1000):
        row=[a*z for a,z in zip(row,x)]
        y=fsum(row)/i
        terms.append(2*y)
        if y<1e-19:break
    values=[]
    for j in range(L):
        t=2*pi*j/L
        values.append(pi+t+fsum(w*sin((i+1)*t) for i,w in enumerate(terms)))
    return values

def disk(a,b,d,construct):
    small,_,_=quad(a,b,d,512)
    fine,x,mu=quad(a,b,d,8192)
    A,D,Z,U,G,kappa=fine
    other=independently_G(A,D,Z)
    assert abs(G-other)<1e-7 and abs(small[-1]-kappa)<5e-6
    out=dict(a=a,b=b,d=d,A=A,D=D,Z=Z,U=U,G=G,G_independent=other,
             kappa=kappa,difference_512=abs(small[-1]-kappa),construction=[],boundary=[])
    if not construct:return out
    # Unit circle sampling. Slit value bounded by the known modulus.
    L=4096
    y=angles(x,mu,L)
    from cmath import exp as e
    for n in [1,2,3,4,6,8,12,16,32,64]:
        if n*(1+D)/(1-D)>L/5:continue
        phi=[e(1j*n*v) for v in y]
        rot=fft([(1-e(-4j*pi*j/L))*val for j,val in enumerate(phi)])
        mag=[abs(v)/L for v in rot]
        out['boundary'].append(dict(n=n,scaled_max=sqrt(n)*max(mag[:L//2]),
                  low_band=max(mag[:int(n*(1-D)/(1+D)/2)+1])))
        if n*G>18:continue
        # H_n = phi^n + exp(-2 n G)/phi^n extends across the slit.
        k=ceil(n*G/log(1/D))
        assert k<L//3
        coeff=[v/L for v in fft([z+exp(-2*n*G)/z for z in phi])]
        f0=exp(-n*U)+exp(-2*n*G+n*U)
        assert abs(coeff[0]-f0)<2e-12 and max(abs(z.imag) for z in coeff)<3e-12
        # Only the reciprocal pair extends analytically. The average of
        # phi^(2n) is real but need not equal phi(0)^(2n).
        avg2=(exp(-2*n*U)+exp(-4*n*G+2*n*U))/(1+exp(-4*n*G))
        assert abs(sum(abs(z)**2 for z in coeff)-(1+exp(-4*n*G)+2*exp(-2*n*G)*avg2))<1e-10
        # Coefficients outside the retained support test analyticity.
        assert max(abs(v) for v in coeff[L//2:])<3e-12
        c=[v.real for v in coeff[:k+1]]
        def poly(t):
            s=c[-1]
            for v in c[-2::-1]:s=s*t+v
            return s
        mx=max(abs(poly(A+(D-A)*i/2000)) for i in range(2001))
        assert mx<=2*exp(-n*G)+2*D**(k+1)/(1-D)+1e-11
        assert sum(abs(v) for v in c)<=2*sqrt(k+1)
        out['construction'].append(dict(n=n,k=k,scaled_error_grid=mx*exp(n*G),
                     normalized_l1=sum(abs(v) for v in c[1:])/sqrt(n),
                     coefficient_error=abs(coeff[0]-f0)))
    return out

def audit():
    return dict(exact=finite(),disks=[disk(a,b,d,compute) for a,b,d,compute in
              [(.1,.6,1.,True),(.2,.8,1.,True),(.2,.8,1.5,True),
               (.4,.8,1.,True),(.2,.8,2.,False),(.01,.99,1.,False)]])
if __name__=='__main__':
    d=audit()
    print(len(d['exact']['results']))
    for z in d['disks']:print(z['a'],z['b'],z['d'],z['kappa'],z['G']-z['G_independent'])
