"""Finite checks for boxes.md. Python 3.9+, standard library only.

No primality or distribution estimate is inferred from these tests.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod
from random import Random


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def subsets(primes):
    for k in range(len(primes)+1):
        for ps in combinations(primes, k):
            yield prod(ps), (-1)**k


def identity(primes, r):
    """The sign and factor 1/2, including the unmarked cases."""
    m = prod(primes)
    p = min(primes)
    marked = p**3 <= r
    check(r >= 64 and r//2 < m <= r, (r, m))

    def phi(d):
        t = (4*d)**3
        if t <= r:
            return F(1)
        if t >= 8*r:
            return F(0)
        return F(8*r-t, 7*r)

    def label(d):
        return phi(d//p) if marked and d % p == 0 else F(0)

    h = base = corr = F(0)
    for a, sign in subsets(primes):
        b = m//a
        h += sign*phi(a)
        product = sign*(1-phi(a))*(1-phi(b))
        base += product
        corr += product*(label(a)-label(b))
        check(0 <= 1+label(a)-label(b) <= 2, (a,b))
    mu = (-1)**len(primes)
    check(base == -(1+mu)*h, (primes,r,h,base))
    if marked:
        check(corr == -(1-mu)*h, (primes,r,h,corr))
    else:
        check(len(primes) <= 2 and corr == 0, (r,primes))
    check((base+corr)/2 == int(len(primes)==1)-h, (r,primes))
    return (marked, min(len(primes),3))


def test_finite():
    primes = (2,3,5,7,11,13,17,19,23,53,79,137)
    totals = {}
    for k in range(1,7):
        for ps in combinations(primes,k):
            m = prod(ps)
            for r in (m, 3*m//2, 2*m-1):
                if r < 64:
                    continue
                key = identity(ps,r)
                totals[key] = totals.get(key,0)+1
    check(len(totals) == 4, totals)
    print("Squarefree tests (marked, capped factor count)", sorted(totals.items()))


def test_gcd():
    # No coprimality between the shared divisor, c and the other factors.
    rng = Random(12152026)
    for _ in range(20000):
        g, c, cp, a, ap = (rng.randrange(1,100) for _ in range(5))
        d, dp = g*c*a, g*cp*ap
        common = gcd(d,dp)
        x,y = d//common, dp//common
        check(gcd(x,y)==1 and common % g == 0, (g,d,dp))
        w = rng.randrange(1,10**7)
        q = common*x*y
        freq = w*(x-y)
        bound = gcd(g,freq)*gcd(x,w)*gcd(y,w)
        check(q*gcd(q,freq)*g <= d*dp*bound, (d,dp,w))
        r = d//gcd(d,w)
        check(gcd(q,freq)*r <= q*gcd(r,dp), (d,dp,w))
    print("Shared divisor and reduced denominator: 20000 checks")


def test_grouping():
    # A finite model of (6). Some a have several eligible divisors, and
    # some ac have more than one representation with different g.
    eligible = (6, 10, 14, 15, 21, 22, 26, 33, 35)
    factors = (2,3,5,7,11,13)
    beta = {}
    choices = []
    repeated = common_prime = False
    for k in range(2,5):
        for ps in combinations(factors,k):
            a = prod(ps)
            gs = [g for g in eligible if a % g == 0]
            if not gs:
                continue
            g = min(gs)
            repeated |= len(gs)>1
            weight = F((-1)**k, a+1)
            choices.append((a, weight))
            for c in (1,2,3,5,6,7,10):
                common_prime |= gcd(c,g)>1
                key = g, a*c
                beta[key] = beta.get(key,0) + weight*F((-1)**c,c)
    check(repeated and common_prime, "missing multiplicities")
    check(len({d for g,d in beta})<len(beta), "missing distinct groups")
    for m in range(1,1201):
        raw = sum(weight*F((-1)**c,c) for a,weight in choices if m%a==0
                  for c in (1,2,3,5,6,7,10) if (m//a)%c==0)
        grouped = sum(weight for (g,d),weight in beta.items() if m%d==0)
        check(raw==grouped, (m,raw,grouped))
    print("Divisor grouping: 1200 checks")


def margins():
    # In units 1/10000, u <= (a_max*x + eps), rho in [g_lo*x,g_hi*x].
    # The three evaluations are the monotone endpoints shown in the paper.
    eps = F(1,10000)
    for name, amin, amax, glo, ghi, small, h, x, delta in [
        ("I near",3970,4350,1250,1270,635,8170,8170,4945),
        ("I far",3970,4350,1250,1270,635,F(17425,2),10000,4980),
        ("II",4990,5010,1660,1680,840,8700,8710,4980),
    ]:
        amin, amax, glo, ghi, small, h, x, delta = (
            F(t)/10000 for t in (amin,amax,glo,ghi,small,h,x,delta))
        check(ghi/2 <= small and min(amin,1-amax)-small > F(1,3), name)
        check(amax+ghi < 3 and 3*amax-glo/2 < 2, name)
        u = amax*x+eps
        first = u+ghi*x+2*delta+1-3*h+6*eps
        second = 3*u+delta-2*h-glo*x/2+4*eps
        check(max(first,second)<=-F(13,10000), name)
        scale = 10**7
        check((scale*first).denominator == (scale*second).denominator == 1, name)
        print(name, "squared exponents x 10^7:", scale*first, scale*second)


if __name__ == "__main__":
    test_finite()
    test_gcd()
    test_grouping()
    margins()
    print("PASS")
