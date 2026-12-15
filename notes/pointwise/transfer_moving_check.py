"""Rational certificates for transfer_moving.md, including the two W2 endpoints.

The numerical assertions test inequalities, not the underlying analytic estimates.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

S = 10**6
A = [26200,26175,25946,25568,25316,24411,24373,24000,23983,
     23798,23531,22844,21847,21501,21479,21002,20218,19837,18971]
NEAR = (26200,155225,26175,233400)
FAR = (52000,36800,60000,299200)
W = [
    ((10,14,15,17,18,19),(10,15,17),()),
    ((12,14,15,16,18,19),(12,14,15),()),
    ((10,14,16,17,18,19),(10,14,16),()),
    ((1,2,3,4,17),(3,4,17),()),
    ((1,2,7,10,12),(7,10,12),()),
    ((1,2,3,13,19),(1,2,3),()),
    ((3,13,17,18,19),(3,13,17,18),()),
    ((10,15,18,19),(10,15,18,19),(19,)),
    ((1,2),(1,2),(1,2)),
]


def w2_test():
    r=817000
    high=315270
    assert len(A)==19 and sum(A)==441000
    assert sum(A[j-1] for j in (4,6,7,13,17,18,19))==NEAR[1]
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
    return dict(first=diag,second=r-b-u-D,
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
    print('prefix margins',prefix(A,494500),prefix([299200,60000,52000,18600,18200],498000))
    x0=817000
    t0=315270
    assert 3*t0>x0 and 5*t0<2*x0 and t0+sum(A)+19<x0
    sigma=F(3*t0-x0,2)
    print('near, old T3 gap',7*(sum(A)-19)-4*x0+3*sigma)
    assert 7*(sum(A)-19)-4*x0+3*sigma>0
    corners(NEAR,[1,7,1,10],[(x,F(x*s,x0),0)
            for x in (x0,S) for s in (0,sigma)])
    print('far, old T3 gap',7*(sum(FAR)-5+128750)-4*S)
    assert 7*(sum(FAR)-5+128750)-4*S>0
    corners(FAR,[1,2,1,1],[(871250,0,0),(S,0,0),(S,0,128750)])



def continuous():
    x0=817000
    t0=315270
    sigma=F(3*t0-x0,2)
    dmax=441000
    assert 3*t0>x0 and 5*t0<2*x0 and t0+dmax<x0
    Q=4*dmax-2*t0-x0+111
    diff=4*dmax-2*x0+111
    last=2*Q-S+max(S-x0,S//2-Q)+max(S-x0,diff)
    assert Q>0 and last<0 and 2*(2*dmax-x0+32)<x0//2
    print('W2 continuous',Q,diff,last)
    # Four bins give errors in [-3,1] millionths. Widen symmetrically.
    for d in (408490,dmax):
        corners((26200,d-285775,26175,233400),[3]*4,
                [(x,F(x*s,x0),0) for x in (x0,S) for s in (0,sigma)])


if __name__=='__main__':
    w2_test()
    fixed_boxes()
    continuous()
