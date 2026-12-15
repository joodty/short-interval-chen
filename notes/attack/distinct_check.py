"""Finite arithmetic checks for distinct.md. No spectral or asymptotic tests."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod


def subsets(seq):
    return [a for j in range(1+len(seq)) for a in combinations(seq,j)]


def kernel(primes, n):
    return prod(F(p*(n % p == 0)-1,p) for p in primes)


def strip():
    cases = mean_checks = 0
    for v in subsets((3,5,7,11)):
        for M in (1,2,3,5,9,15,30,77,315,1155):
            w = tuple(p for p in v if M % p == 0)
            rest = tuple(p for p in v if p not in w)
            divs = [(prod(d), F((-1)**(len(w)-len(d))*prod(d),prod(w))) for d in subsets(w)]
            for a in (1,2,3,7,10,15,22,105):
                for n in range(1,40):
                    x = (n % a == 0)*kernel(v,M-n)
                    y = kernel(rest,M-n)*sum(f for b,f in divs if n % lcm(a,b) == 0)
                    assert x == y
                    cases += 1
                z = sum((-1)**(len(rest)-len(s)) for s in subsets(rest) if gcd(prod(s),a)==1)
                assert z == (-1)**len(rest)*(a % prod(rest)==0)
                mean_checks += 1
    print("stripping",cases,"mean",mean_checks)


def complete():
    # Compare formal sums of roots of unity by exact exponent counts.
    counts = repeated = 0
    for d,c1,c2 in product((1,2,3,6),(3,5,6,9),(3,5,10,15)):
        q = lcm(c1,c2)
        M = 7
        for j1,j2 in product((-2,1,3),repeat=2):
            k = (j1*c2-j2*c1)//gcd(c1,c2)
            for ell in (-2,0,1,6):
                length = q*d
                z = [0]*length
                for a in range(1,length+1):
                    if gcd(a,length)!=1:
                        continue
                    l = M*(j1*pow(a,-1,d*c1)*(q//c1)-j2*pow(a,-1,d*c2)*(q//c2))
                    z[(l+a*ell) % length] += 1
                    z[(M*k*pow(a,-1,length)+a*ell) % length] -= 1
                assert not any(z)
                counts += 1
                repeated += gcd(d,q)>1
    print("CRT complete sums",counts,"including gcd(d,q)>1",repeated)


def greedy():
    # Integer exponents in thousandths. Test a grid of admissible prefixes.
    count = 0
    for marker in (0,98,190,276,330,346):
        for factors in subsets((94,85,70,61,50,37,29,23,19,11,5)):
            if not 371 <= marker+sum(factors) <= 498:
                continue
            if any(marker+sum(factors[:i+1])+p>498 for i,p in enumerate(factors)):
                continue
            d, c = marker, 0
            for p in factors:
                if d+p <= 360:
                    d += p
                else:
                    c += p
            assert c+d == marker+sum(factors) and d <= 360 and 0 < c <= 138
            count += 1
    assert count>100
    print("greedy",count)


def worst():
    h, delta, capacity, step = map(F, (".87125",".498",".360",".499"))
    gamma = delta-capacity
    eta = step+delta-h
    results = [
        step+capacity-h,
        3*eta-delta,
        F(".002")+F("1.5")*(delta+gamma)-1,
        2*gamma-F(".5")+F("1.5")*(1-h),
        gamma-F(".25")+(1-h)/2,
    ]
    assert results == list(map(F, ("-.01225","-.12075","-.044","-.030875","-.047625")))
    assert all(t<0 for t in results)
    assert h-step>capacity>F(".346")
    print("worst exponents in millionths",*(int(t*10**6) for t in results))


if __name__ == "__main__":
    strip()
    complete()
    greedy()
    worst()
