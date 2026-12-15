"""Finite identities in test.md. Uses exact rational weights instead of floating logs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def prime(x):
    return x >= 2 and all(x % j for j in range(2, int(x**.5)+1))


def test_contrast():
    primes = [p for p in range(101, 901) if prime(p)]
    w = {p: F(p % 17 + 41, 6) for p in primes}
    qs = (3, 5, 7, 11, 13)
    n, signed, deleted = 0, 0, 0
    for N in range(1000, 1440, 2):
        r = [p for p in primes if all((N-p) % q for q in qs)]
        assert len(r) >= 2
        a = {p:F(1) for p in primes}
        b = a.copy()
        # A balanced pair changes neither total mass nor any of the specified classes.
        b[r[0]] += 1/w[r[0]]
        b[r[1]] -= 1/w[r[1]]
        c = {p:int(p not in r) for p in primes}
        energy = sum(w[p]*(b[p]-1)**2 for p in primes)
        assert energy > 0
        for q in qs:
            if N % q == 0:
                continue
            def D(x):
                return sum(((q-1)*int((p-N) % q == 0)-1)*x[p]*w[p] for p in primes)
            base = D(a)
            assert D(c)-base == sum(w[p] for p in r)
            assert D(b) == base
            assert D({p:2*b[p]-b[p]**2 for p in primes})-base == energy
            n += 1
        signed += 1
        deleted += len(r)
    print("contrast tests:", n, "balanced pairs:", signed, "deleted entries:", deleted)


def test_product():
    pp = (3,5,7,11,13)
    sets = [s for j in range(len(pp)+1) for s in combinations(pp,j)]
    def K(s,hit):
        return prod((int(p in hit)-F(1,p)) for p in s)
    h = {s:F(prod(s) % 13 + 1, 19) for s in sets if len(s)==3}
    g2 = F(0)
    for hit in sets:
        prob = prod(F(1 if p in hit else p-1,p) for p in pp)
        for p in pp:
            k = K([p],hit)
            assert k*k == (1-F(2,p))*k + F(p-1,p*p)
        g2 += prob*sum(v*K(s,hit) for s,v in h.items())**2
        t = prod(hit)
        retained = sum(3**len(s) for s in sets if t%prod(s)==0 and prod(s)**50 <= t**43)
        assert 4**len(hit) <= 8*retained
    assert g2 == sum(v*v*prod(F(p-1,p*p) for p in s) for s,v in h.items())
    print("quadratic diagonal and truncated divisors:",len(sets), "hit patterns")


def test_joint():
    # Exact independent residue probability in the conditional model of (8).
    count = 0
    for N in (14,22,28,30,34,38,42):
        qs = (3,5,7,11)
        for d in (1,7,11,77):
            if gcd(d,N)!=1:
                continue
            Q = prod(qs)
            n = sum(1 for m in range(Q) if gcd(m,Q)==1 and (N-m)%d==0
                    and gcd(N-m,15)==1)
            expected = prod(F(q-1,q) for q in qs)
            expected *= prod(F(1,q-1) for q in qs if d%q==0)
            expected *= prod(1-F(1,q-1) for q in (3,5) if N%q)
            assert F(n,Q)==expected
            count += 1
    print("conditional CRT checks:",count)


def margins():
    assert 1-F('.75')/F('.86')>F(1,8)
    assert F('.86')+F('.00003')+2*F('.000002')<F('.87125')
    assert F('.0096')-F('.0001') == F('.0095')
    assert F('.0096')-2*F('.0001') == F('.0094')
    assert -2*F('.0001') > -F('.0047')
    assert 2*F('.4374')+F('.00003')==F('.87483')
    assert (1+F('.87125'))/2 - F('.87483') > F('.03175')
    assert 1-2*(F('.03175')-F('.01')) == F('.9565')
    # One rational strict interior point in repair (5).
    x,y,z = F('.05'),F('.06'),F('.3')
    s=x+y+z
    assert F('.020')<x<y<F('.095') and z<F('.34590')
    assert F('.37130')<s<F('.43740') and s+3*x>F('.49810')
    assert z+3*y<F('.49790') and z+y<F('.37110')
    print("exponent and budget inequalities passed")


if __name__ == "__main__":
    test_contrast()
    test_product()
    test_joint()
    margins()
