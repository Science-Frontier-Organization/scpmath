"""Evaluate the six independent arms of the reappraisal protocol.
The statistical rule assumes a fixed, prespecified test and iid groups
within each arm. Missing values have a common binary meaning but are
unobserved. No confidence calculation recovers an undefined outcome.
"""
from itertools import product
from fractions import Fraction as Q
from math import sqrt,log,ceil

# P1, P0, strict open, strict content, loose open, loose content
SIGNS=(-1,1,1,-1,-1,1)
def limits(rows,alpha=.05,rho=0,independent=True):
    """Each triple is (known successes, unknown, number assigned)."""
    assert len(rows)==6 and 0<alpha<1 and rho>=0
    lo=hi=Q()
    pad=0
    for sign,(k,u,m) in zip(SIGNS,rows):
        assert all(isinstance(z,int) for z in (k,u,m))
        assert min(k,u)>=0 and k+u<=m and m>0
        a,b=sorted((sign*Q(k,m),sign*Q(k+u,m)))
        lo+=a;hi+=b
        pad+=sqrt(log(12/alpha)/(2*m))
    if independent:pad=sqrt(log(2/alpha)*sum(1/m for _,_,m in rows)/2)
    return dict(unadjusted=[str(lo),str(hi)],margin=round(pad,8),
            reject=lo>rho+pad or hi<-(rho+pad))

def evaluate(g0,g1,t0,t1,z0,z1):
    # Potential outcomes t_i after content and placement i.
    # z_s = open-only outcome under regime s (exclusion requires z0=z1).
    W=int(g0>g1)
    direct=(z1-(t0,t1)[g1])-(z0-(t0,t1)[g0])
    pred=W*(t1-t0)
    return (W*t1,W*t0,z1,(t0,t1)[g1],z0,(t0,t1)[g0]),pred,direct
def audit():
    good=bad=cancel=detected=0
    for args in product((0,1),repeat=6):
        g0,g1,t0,t1,z0,z1=args
        cells,P,T=evaluate(*args)
        assert T-P==sum(s*x for s,x in zip(SIGNS,cells))
        assert T-P==z1-z0-int(g0<g1)*(t1-t0)
        report=limits([(1000*v,0,1000) for v in cells])
        assert report["reject"]==(T!=P)
        if g1<=g0 and z0==z1:
            good+=1;assert P==T
        else:
            bad+=1;cancel+=T==P;detected+=T!=P
    def show(rows):
        return limits([(v,u,1000) for v,u in rows])
    # One estimate of a residual, with and without selective missingness.
    base=[(320,0),(110,0),(420,0),(700,0),(420,0),(400,0)]
    a=show(base)
    lost=base[:2]+[(420,460)]+base[3:]
    b=show(lost)
    assert a['reject'] and not b['reject']
    assert a['unadjusted']==['-51/100']*2 and b['unadjusted'][1]=='-1/20'
    return dict(types=good,excluded=bad,invisible=cancel,rejected=detected,
          perArm=ceil(3*log(40)/.1**2),separate=ceil(18*log(240)/.1**2),
          separateExample=limits([(v,u,1000) for v,u in base],independent=False),
          complete=a,missing=b)
if __name__=='__main__':print(audit())
