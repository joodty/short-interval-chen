"""Finite arithmetic for triple_hidden.md.
Run Python with -B. This certificate does not prove the asymptotic inputs.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from triple_check import boxes, region


def log_span(a, b, terms=16):
    # Rational lower and upper bounds for log(a/b), a>b>0.
    t=Q(a-b,a+b)
    assert 0<t<1
    lo=sum(2*t**(2*k+1)/(2*k+1) for k in range(terms))
    hi=lo+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return lo,hi


def domain():
    k=kh=mass=0
    for x,y,z,h in boxes():
        if not region(x,y,z,h):continue
        k+=1
        assert 38500<=x<y and y+h<=87500
        assert 233800<=z and z+h<=270800
        assert 371300<=x+y+z and x+y+z+3*h<=391800
        if x>=42500:
            kh+=1
            mass+=h**3*10**18//((x+h)*(y+h)*(z+h))
    print('all, high, harmonic lower:',k,kh,float(Q(mass,10**18)))
    assert k==44960 and kh==42656 and Q(mass,10**18)>Q('.00587')
    assert 391800+3*35300<498000<371300+3*42300
    d=270800+2*87500+35300
    assert d==481100 and 1000000-d>518000
    # Huxley with width W X^(-.05), uniformly for both choices of cofactor.
    assert (871250-50000-d)*5>(1000000-d)*3


def constants():
    assert log_span(2708,2338)[1]<Q('.15')
    assert log_span(875,423)[1]<Q('.73')
    assert log_span(353,150)[0]>Q('.85') and log_span(353,150)[1]<1
    h=Q('.73')
    assert 2-2*h+h*h/2>0
    L=Q('1.85')*(4-3*h+h*h/2)*Q('.00587')
    assert L>Q('.02254')
    A=Q('.02254')/2
    B=A*Q('1.12')/Q('.0875')*Q(2338,2708)
    C=A*Q('1.12')/Q('.498')
    assert A*Q('.85')>Q('.00957')
    assert B*Q('.85')>Q('.105')
    assert C*Q('.85')>Q('.0215')
    assert B>Q('.124') and C>Q('.0253')
    assert B*log_span(3530,3396)[0]>Q('.0047')
    assert C*log_span(353,293)[0]>Q('.0047')
    print('L1 bound, coefficients of omitted reciprocal mass',float(L),float(A),float(B),float(C))
    print('prices at .85',*[float(v*Q('.85')) for v in (A,B,C)])


def local():
    M=(109,113,127)
    O=(29,31,37,41)
    def labels(P,k):
        return [d for r in range(k+1) for d in combinations(P,r)]
    def kernel(S,D):
        return prod(int(p in D)-Q(1,p) for p in S)
    HM=sum(Q(1,p) for p in M)
    HO=sum(Q(1,p) for p in O)
    HO2=sum(Q(1,p*q) for p,q in combinations(O,2))
    n=0
    for P in M:
        for x,y in combinations((23,)+O,2):
            S=(P,x,y)
            u=sum(p in O for p in (x,y))
            left=0
            for a,b in product(labels(M,1),labels(O,2)):
                D=a+b
                left+=(-1)**(3-len(D))*kernel(S,D)/prod(D)
            bracket=1+u-HO+int(u==2)-u*HO+HO2+sum(Q(1,p) for p in (x,y) if p in O)
            assert left==(2-HM)*bracket/prod(S)
            n+=1
    print('finite signed identities:',n)


if __name__=='__main__':
    domain()
    constants()
    local()
