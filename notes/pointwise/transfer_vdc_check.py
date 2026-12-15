"""Rational certificates for transfer_vdc.md, including the two W2 endpoints.

The numerical assertions test inequalities, not the underlying analytic estimates.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

S = 10**6
A = [41750,35500,29467,28597,27704,27537,25126,25118,24085,
     23462,22987,22878,22665,22408,21976,20297,19743]
NEAR=(35500,137100,41750,226950)
W=[
    ((2,9,11,13,16),(11,13,16),()),
    ((2,9,10,15,16),(9,15,16),()),
    ((3,5,7,13,17),(7,13,17),()),
    ((4,6,9,12,17),(6,9,17),()),
    ((1,2,16,17),(1,16,17),()),
    ((4,5,7,17),(4,5,7,17),()),
    ((3,5,14),(3,5,14),(14,)),
    ((4,5),(4,5),(4,5)),
]


def w2_test():
    r=817000
    high=315830
    assert len(A)==17 and sum(A)==441300
    assert sum(A[j-1] for j in (6,9,10,15,16,17))==NEAR[1]
    for Y,L,R in W:
        assert len(Y)==len(set(Y)) and set(L).union(R)<=set(Y)
        y=sum(A[i-1]+1 for i in Y)
        u=sum(A)+len(A)-y
        t=sum(A[i-1]+1 for i in L+R)
        tm=t-2*(len(L)+len(R))
        Q=2*y+t
        B0=u+2*y-r
        Z0=2*Q-S-tm+B0+max(S-r,S//2-Q)
        margin=15
        lo=u+margin
        hi=min(tm-B0-margin,(r-2*B0-margin)//3,
               -Z0-183000-margin,(r-Q-Z0-margin)//3)
        assert lo<=high<hi,(lo,high,hi)
        high=hi
        print('W2',lo,hi)
    assert high>=408500


def prefix(v,delta):
    assert len(v)%2 and all(a-b>2 for a,b in zip(v,v[1:]))
    assert v[1]+1<95000 and v[0]+1<346000
    assert v[0]-1>95000 or v[0]+1<95000
    pre=min(delta-sum(v[:i])-i-2*(v[i-1]+1) for i in range(2,len(v),2))
    end=sum(v)-len(v)+3*(v[-1]-1)-delta
    assert min(pre,end)>0
    return pre,end


def mixed(b,c,u,y,x,sig,lam,fixed_e):
    # Any fixed affine parameter chooses one point. The costs are maxima
    # of affine forms. Positive margins at the vertices suffice.
    d=b+c+u+y
    z=x-sig
    s=u+y-b
    r=z-2*(d+lam)+s
    D=3*(d+lam)+s-2*z
    # Even if E<B, use B instead of min(E,B).
    diag=s-4*(d+lam)+2*x-sig-(0 if fixed_e else b)
    G=max(0,b-u)
    A0=max(0,F(c,4)+F(b-r,2))
    P=max(0,c+u+lam-y+F(b+r-u,2),F(b+c+u+lam-y,2))
    # D >= -20 implies r <= (3s-d-lam+20)/2,
    # hence this stronger form of Y > BR/U is sufficient.
    guard=y+u-b-F(3*s-d-lam+20,2)
    gain=min(sig-b,F(s-c,2),F(s-b,4),F(s+b,4))
    return dict(first=diag,diagonal=r-b-u-D+gain,zero_k=r-b-D,
                mixed=F(c,4)+F(u,2)-D-G-A0-P,
                guard=guard,VminusB=s,EbelowQ=d-sig)


def corners(scales,errors,points):
    vals={}
    count=0
    for signs in product([-1,1],repeat=4):
        q=[m+e*n for m,e,n in zip(scales,errors,signs)]
        for x,sig,lam in points:
            for k,v in mixed(*q,x,sig,lam,all(o[1]==0 for o in points)).items():
                assert v>0,(q,x,sig,lam,k,v)
                vals[k]=min(vals.get(k,v),v)
            count+=1
    print(count,'vertices',', '.join(k+'='+str(v) for k,v in vals.items()))


def fixed_boxes():
    print('prefix margins',prefix(A,494500))
    x0=817000
    t0=315830
    assert 3*t0>x0 and 5*t0<2*x0 and t0+sum(A)+17<x0
    sigma=F(3*t0-x0,2)
    print('near, old T3 gap',7*(sum(A)-17)-4*x0+3*sigma)
    assert 7*(sum(A)-17)-4*x0+3*sigma>0
    corners(NEAR,[1,6,1,9],[(x,F(x*s,x0),0)
            for x in (x0,S) for s in (0,sigma)])

    b,c,u,y=NEAR
    old=3*(x0-sigma)-5*sum(A)-b-u
    assert old<0
    print('old second diagonal',old)


def continuous():
    x0=817000
    t0=315830
    sigma=F(3*t0-x0,2)
    dmax=441300
    assert 3*t0>x0 and 5*t0<2*x0 and t0+dmax<x0
    Q=4*dmax-2*t0-x0+111
    diff=4*dmax-2*x0+111
    last=2*Q-S+max(S-x0,S//2-Q)+max(S-x0,diff)
    assert Q>0 and last<0 and 2*(2*dmax-x0+32)<x0//2
    print('W2 continuous',Q,diff,last)
    # Four bins give errors in [-3,1] millionths. Widen symmetrically.
    for d in (408490,dmax):
        corners((35500,d-304200,41750,226950),[3]*4,
                [(x,F(x*s,x0),0) for x in (x0,S) for s in (0,sigma)])


if __name__=='__main__':
    w2_test()
    fixed_boxes()
    continuous()
