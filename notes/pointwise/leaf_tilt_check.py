"""Charges for the affine multiplier in leaf_pair.md, all arithmetic rounded outwards."""
from range_check import F,D,up,scale
from math import prod
from collections import Counter
from functools import lru_cache
from itertools import product

@lru_cache(None)
def weights(n):
    a=Counter()
    for i in range(n+1):
        for j in range(n+1-i):
            v=(i,j,n-i-j)
            a[tuple(sorted(v))]+=(6,3,1)[v.count(0)]
    assert sum(a.values())==3*n*n
    return tuple(a.items())

def star(s,k,n=6,J=128):
    # D, s and k all in units 1e-6. Each vertex gives an upper charge in units scale.
    total=0
    for i in range(J):
        c=2*J*D-3*J*s+i*k
        v=(i+1)*k
        fac=[n*(J*s-v)+2*v*m for m in range(n+1)]
        num=16*n**3*J*D*scale*((i+1)**3-i**3)*k**3
        den=36*n*n*c
        total+=sum(w*up(num,den*fac[a]*fac[b]*fac[d]) for (a,b,d),w in weights(n))
    return total

def convex_star(s,k,n=18,J=48):
    # Exact integral of the piecewise linear interpolant times V^2/4.
    total=0
    for i in range(J+1):
        c=2*J*D-3*J*s+i*k
        v=i*k
        fac=[n*(J*s-v)+2*v*m for m in range(n+1)]
        weight=(6*i*i-4*i+1) if i==J else (12*i*i+2 if i else 1)
        num=16*n**3*J*D*scale*weight*k**3
        den=144*n*n*c
        total+=sum(w*up(num,den*fac[a]*fac[b]*fac[d]) for (a,b,d),w in weights(n))
    return total

def charge(sint):
    s=F(sint,D)
    L=1-2*s; g=max(F(0),7*s-3); k=5*s-2; h=s/2
    m4=min(star(sint,5*sint-2*D),convex_star(sint,5*sint-2*D))
    tri=F(5,24)*g**3/(24*L**2*(s-L)**2)
    m5=k**4/480*(27/(L*h**4)+5/((L+2*k/3)*(L+k/3)**4))/32

    def density(v):
        ys=[L+g*x for x in v]
        return 1/(prod(ys)*(1-sum(ys)))
    # Five primes with a common centre. Vertices in cumulative coordinates.
    mids=[(F(1,4),)*4,(F(1,3),)*4,(0,)+(F(1,3),)*3,(0,0,F(1,2),F(1,2)),(0,0,0,1)]
    m5s=g**4/144*sum(density(v) for v in mids)/5
    # Five primes with exactly one long edge.
    def pair(t):
        a=sum(t[:3])
        return 1/(prod(L+g*(a-x) for x in t[:3])*((2*L+g*(1-a))**2-(g*t[3])**2))
    m5p=g**4*22/3456*(pair((0,)*4)+3*pair((F(1,2),0,0,0))+pair((F(1,6),)*4))/5
    m6=F(5,9)*g**5/(5760*(1-5*s/3)*L**5)
    return m4+sum(up(v.numerator*scale,v.denominator) for v in (tri,m5,m5s,m5p,m6))

def cases():
    # Q3 contributions per selected prime, scaled by 2. Verify the affine extremes.
    for t in product(range(7),repeat=3):
        if sum(t)<=12:
            assert 48<=sum(36-5*z for z in t)<=108
    for z in range(2500):
        assert (2500*21-5*(2*2500+z))<=11*2500
if __name__=='__main__':
    cases()
    for u in (271000,290000,300000,305000,310000,315000,315400):
        print(u,charge(u+129000))
