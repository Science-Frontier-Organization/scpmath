"""Exact decompressed moments and depth tilts of relaxed or compacted trees.
All counts are integers. No enumeration of actual DAGs is needed.
"""
from collections import defaultdict
from functools import cache
from math import comb
import argparse, json


def make_engine(k,compact,q=1):
    if k<2 or not isinstance(q,int) or q<0:
        raise ValueError('k >= 2 and nonnegative integer q required')

    @cache
    def node(i,c,j,pi):
        # Return a polynomial in library power sums P_r. pi is a sorted tuple.
        # Observable: root^j * product_{r in pi}(P'_r), P' is the final library.
        if i==0:
            if j==0:
                return {pi:c}
            return {tuple(sorted(pi+(j,))):1}
        ans=defaultdict(int)
        for mask in range(1<<len(pi)):
            keep=tuple(r for h,r in enumerate(pi) if not (mask>>h)&1)
            u=j+sum(pi)-sum(keep)
            # Root value is q times the sum of k child values.
            for factors,mult in forest(k,i-1,c,u,keep).items():
                ans[factors]+=q**u*mult
            if compact and i==1:
                # Remove every existing internal tuple with its multiplicity one.
                if u==0:
                    ans[keep]-=c-1
                else:
                    ans[tuple(sorted(keep+(u,)))]-=1
                    ans[keep]+=1
        return {a:v for a,v in ans.items() if v}

    @cache
    def forest(h,t,c,u,pi):
        # A forest of h subtrees, total t new nodes. Observable uses the sum
        # of their h root values raised to u, and power sums after the forest.
        if h==1:
            return node(t,c,u,pi)
        ans=defaultdict(int)
        for a in range(t+1):
            for j in range(u+1):
                factor=comb(u,j)
                for powers,w in node(t-a,c+a,j,pi).items():
                    for terms,z in forest(h-1,a,c,u-j,powers).items():
                        ans[terms]+=factor*w*z
        return {a:v for a,v in ans.items() if v}

    def moments(n,p):
        if n<0 or p<0:
            raise ValueError("nonnegative n,p required")
        # The initial library contains a single sink of value one.
        return [sum(node(n,1,j,()).values()) for j in range(p+1)]
    return moments


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--arity',type=int,default=2)
    parser.add_argument('--compact',action='store_true')
    parser.add_argument('--moment',type=int,default=2)
    parser.add_argument('--tilt',type=int,default=1)
    args=parser.parse_args()
    run=make_engine(args.arity,args.compact,args.tilt)
    print(json.dumps(dict(parameters=vars(args),sums=run(args.n,args.moment)),indent=2))
