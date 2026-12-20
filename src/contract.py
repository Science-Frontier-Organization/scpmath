"""All arithmetic is exact. The adjoined positive/negative terms in steps
one and three have the same values in both code words."""
from fractions import Fraction as F
from itertools import product

def clamp(y):
    return max(F(-1),min(F(1),y))

def block(x,bit,e=(0,0,0,0)):
    x=clamp(x/2-F(1,2)+e[0])
    x=clamp((x+F(1,2))/2-(0 if bit else max(F(0),x+F(1,4))/4)+e[1])
    x=clamp(x/2+F(7,64)+e[2])
    return clamp(min(F(1,32),(x-F(7,64))/2)+e[3])

def audit():
    tested=read=0
    for s in (1,-1):
        for n in range(0,17):
            x=F(n*s,16)
            for e in product((0,F(s,4),F(s,2),2*s),repeat=4):
                a,b=block(x,False,e),block(x,True,e)
                assert a==b and s*a>=0
                tested+=1
    mix=(F(1,2),0,-F(7,64),0)
    for m in range(1,8):
        for data in product((0,1),repeat=m):
            for j,bit in enumerate(data):
                x=F(0)
                for i,y in enumerate(data):
                    x=block(x,y,mix if i==j else (0,)*4)
                assert x==F(2*bit-1,128*16**(m-j-1))
                read+=1
    return dict(testVectors=tested,mixedQueries=read,
        margins=[dict(laterBlocks=k,absoluteValue=str(F(1,128*16**k))) for k in (0,1,5,16,100)])
if __name__=='__main__':print(audit())
