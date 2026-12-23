"""Cut-chain coefficients for directed reachability on a fixed skeleton."""
from itertools import product
from collections import Counter

def orders(n):
    for k in range(2,n+1):
        for a in product(range(k),repeat=n-2):
            if not set(range(1,k-1))<=set(a):continue
            yield (0,)+a+(k-1,),(-1)**k

def coefficients(n,edges):
    c=Counter()
    for a,sign in orders(n):
        c[tuple(e for e in edges if a[e[0]]<a[e[1]])]+=sign
    return {m:x for m,x in c.items() if x}

if __name__=='__main__':
    for n in range(2,9):
        c=coefficients(n,[(i,j) for j in range(n) for i in range(j)])
        print(n,len(c),Counter(c.values()))
