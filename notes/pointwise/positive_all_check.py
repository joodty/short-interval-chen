"""Finite checks for positive_all.md. The CRT part is numerical, not a proof."""
from fractions import Fraction as F
from itertools import product
from math import prod,lcm,gcd,tau,sqrt
from cmath import exp

def check_boxes(near):
    lo,hi,cap,ell,h0,fmax,border,delta,given,smooth=map(F,(
        ('.307','.324','1.6339','.40849','.817','.067','.396','.4945','.415','.4115')
        if near else
        ('.2465','.271','1.5493','.37124','.87125','.085','.361','.498','.38024','.3769')))
    theta=F('.00004')
    ranges=[(h0,h0),(F(1),F(1))] if near else [(h0,h0),(F(1),h0),(F(1),F(1))]
    fees=[]
    assert (delta-lo)/3<fmax
    assert max(lo,(F('5.5')*smooth-cap)/2)+F('.009')<=hi
    for p,(x,h) in product((lo,hi),ranges):
        d=(cap+2*p)/F('5.5')
        gamma=d-p
        T=F('.3241') if near else F('.39994')*x
        sig=F('.0777') if near else F('.09992')*x
        z=x-h
        rho=h-z
        assert ell<d<given<delta
        assert ell-hi-theta>F('.08')
        assert d+T<h and 5*T<2*x and (3*T-x)/2<sig<x-2*T
        assert p+theta<T-z and d+border<rho and d-F('.02')<border
        assert gamma<p
        top=-2*rho-z/2+max(0,rho-2*ell)
        charges=[cap+top,F('3.5')*d+F('2.5')*fmax+top,
                 4*(d+z)-2*x+max(2*sig,sig+gamma)-p,
                 d+z-x+max(sig,gamma),d+F('1.5')*z-x+sig+p]
        assert max(charges)<0
        fees.append(charges)
    print("near" if near else "far","worst two bilinear and three triple charges in millionths",
          [str(max(row)*10**6) for row in zip(*fees)])
    label=list(map(F,('.066','.064','.063','.061','.060','.050','.045')
                   if near else ('.0548','.0543','.0540','.0535','.0534','.0529','.0511')))
    for shifts in product((-1,1),repeat=7):
        a=[q+F(k,10**6) for q,k in zip(label,shifts)]
        p,d=sum(a[:5]),sum(a)
        assert all(q>r for q,r in zip(a,a[1:]))
        assert ell<d and lo<p<hi and F('5.5')*d-2*p<cap
        assert F('.02')<a[5]<fmax and max(a)<F('.095')
        assert all(sum(a[:i])+2*a[i-1]<delta for i in (2,4,6))
        assert d+3*a[-1]>delta
    print("seven-label corners",2**7)

def check_crt():
    primes=(3,5,7,11)
    def kernel(p):
        def ch(t):
            return exp(1j*tau*(t%p)/p)
        return [0]+[sum(ch(r+s+a*pow(r*s,-1,p)) for r in range(1,p)
                         for s in range(1,p))/p+1/(p*(p-1)) for a in range(1,p)]
    local={p:kernel(p) for p in primes}
    def k(a,t):
        return prod(local[p][t*pow(a//p,-3,p)%p] for p in primes if a%p==0)
    count=0
    for a,b in ((15,21),(35,55),(21,33),(15,77),(105,21)):
        assert a!=b
        m=lcm(a,b)
        for c,d in ((1,1),(2,-1),(4,8)):
            f=[k(a,c*n)*k(b,d*n).conjugate() for n in range(m)]
            assert abs(sum(f))<1e-8
            # Check a sample of non-zero additive twists at different shared factors.
            for j in (1,2,3,5,7,11,15,21,35,77,m-1):
                ft=sum(z*exp(1j*tau*((j*n)%m)/m) for n,z in enumerate(f))
                bound=sqrt(a*b)*prod(3 for p in primes if (a%p==0)!=(b%p==0))
                assert abs(ft)<bound+1e-8
                count+=1
    print("sampled CRT twists (floating point)",count)

if __name__=='__main__':
    check_boxes(True)
    check_boxes(False)
    check_crt()
