"""Integer and rational checks for trial-exterior.md, not a test of asymptotics.

Pure Python 3.9+, standard library only. Run without -O.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Assertions are required")


def factors(n):
    out = []
    a = 2
    while a*a <= n:
        if n % a == 0:
            out.append(a)
            n //= a
        else:
            a += 1
    return out + ([n] if n > 1 else [])


def divisors(n):
    fs = factors(n)
    data = [1]
    for p in sorted(set(fs)):
        data = [a*p**j for a in data for j in range(fs.count(p)+1)]
    return data


def mu(n):
    fs = factors(n)
    return (-1)**len(fs) if len(set(fs)) == len(fs) else 0


def scaled_kernel(v, t):
    """v times K_v(t), for squarefree v."""
    return prod((p-1) if t % p == 0 else -1 for p in factors(v))


def test_sign():
    # A piecewise linear cutoff is enough to test the finite identities.
    Y = 6

    def scaled_phi(d):
        return max(0, min(Y, 2*Y-d))

    count = triples = odd_many = 0
    for m in range(512, 12001):
        assert m**4 > (4*Y*Y)**5
        ds = divisors(m)
        ms = factors(m)
        j = len(ms)
        # 2Y^2 C(m), once in each form.
        v = (2*Y*sum(mu(d)*scaled_phi(d) for d in ds)
             - sum((Y-scaled_phi(d))*(Y-scaled_phi(m//d)) for d in ds))
        v2 = 2*Y*sum((1+mu(d))*scaled_phi(d) for d in ds)-len(ds)*Y**2
        assert v == v2
        if j == 2 and ms[0] == ms[1]:
            assert v == Y**2
        if mu(m) == 0:
            continue
        count += 1
        assert v == 2*Y*Y if j == 1 else v <= 0
        if j == 2 or 1 < m//ms[-1] <= Y:
            assert v == 0
        if j == 3:
            assert v == -4*Y*(Y-scaled_phi(ms[0]*ms[1]))
            triples += 1
        if j >= 5 and j % 2 == 1:
            odd_many += 1
            for d in ds:
                if mu(d) == 1:
                    d1 = m*ms[0]//d if d % ms[0] == 0 else m//(ms[0]*d)
                    assert d1 != d and m % d1 == 0 and mu(d1) == 1
                    assert scaled_phi(d)+scaled_phi(d1) <= Y
    assert triples > 0 and odd_many > 0
    print("squarefree sign tests, triples, odd count >= 5:",count,triples,odd_many)


def test_steps():
    checked = 0
    for c in range(1, 51):
        expand = [(1,1,1)]
        fs = factors(c)
        for p in sorted(set(fs)):
            h = fs.count(p)
            pos = [(p**i,p**(h-i),1) for i in range(h+1)]
            neg = [(p**i,p**(h+1-i),-1) for i in range(1,h+1)]
            expand = [(a*u,b*v,s*t) for a,b,s in expand for u,v,t in pos+neg]
        for d1,d2,sign in expand:
            assert c % d1 == c % d2 == (d1*d2) % c == 0
            assert (c*prod(set(fs))) % (d1*d2) == 0
        for a in range(1,c+1):
            for b in range(1,c+1):
                assert sum(s for d,e,s in expand if a%d==b%e==0) == int(a*b%c==0)
                checked += 1
    print("step decompositions:",checked)


def remainder(poly, monic):
    p = list(poly)
    while len(p) >= len(monic):
        top = p[-1]
        k = len(p)-len(monic)
        for i,x in enumerate(monic):
            p[k+i] -= top*x
        assert p.pop() == 0
    return p


@lru_cache(None)
def cyclotomic(n):
    poly = [-1]+[0]*(n-1)+[1]
    for d in sorted(divisors(n)):
        if d == n:
            continue
        divisor = cyclotomic(d)
        result = [0]*(len(poly)-len(divisor)+1)
        for i in reversed(range(len(result))):
            top = poly[-1]
            for j,c in enumerate(divisor):
                poly[i+j] -= top*c
            assert poly.pop() == 0
            result[i] = top
        assert not any(poly)
        poly = result
    assert poly[-1] == 1
    return tuple(poly)


def test_fourier():
    # Equalities in Z[t] modulo the cyclotomic polynomial, no complex rounding.
    checks = 0
    for v in (3,5,7,15,21,35):
        N = 22
        assert gcd(N,v) == 1
        for f in range(1,v+1):
            g = gcd(v,f)
            q = v//g
            assert sum(scaled_kernel(v,N-f*j) for j in range(v)) == (
                v*mu(v) if q == 1 else 0)
            for i in range(v):
                assert scaled_kernel(v,N-f*i) == mu(g)*scaled_kernel(q,N-f*i)
        for f in (1,2):
            axes = range(v) if v <= 15 else (0,1,2,3,5,7,v-1)
            for h in axes:
                for k in axes:
                    a = [0]*v
                    for i in range(v):
                        for j in range(v):
                            a[(h*i+k*j)%v] += scaled_kernel(v,N-f*i*j)
                    for r in range(v):
                        if gcd(r,v)==1:
                            a[(N*r+h*k*pow(f*r,-1,v))%v] -= v
                    assert not any(remainder(a,cyclotomic(v)))
                    checks += 1
    print("finite double Fourier identities:",checks)


def test_class_transform():
    # (L) for units of squarefree, even and prime-power moduli. The
    # factor phi(v) removes the sole denominator in the unit-class mean.
    checked = 0
    for v in (2,3,4,5,6,8,9,12,15,16,18,25,27,30):
        units = [j for j in range(v) if gcd(j,v)==1]
        phi = len(units)
        high = range(v) if v < 10 else (0,1,2,3,5,6,v-1)
        for a in sorted({1,units[len(units)//2],units[-1]}):
            f = units[min(1,len(units)-1)]
            A = a*pow(f,-1,v) % v
            for h in high:
                for k in high:
                    coeff = [0]*v
                    for i in units:
                        for j in units:
                            t = (h*i+k*j)%v
                            coeff[t] += phi*int(f*i*j%v==a)-1
                        coeff[(h*i+k*A*pow(i,-1,v))%v] -= phi
                    for u in units:
                        for z in units:
                            coeff[(h*u+k*z)%v] += 1
                    assert not any(remainder(coeff,cyclotomic(v)))
                    if not h or not k:
                        axis = [0]*v
                        for i in units:
                            for j in units:
                                axis[(h*i+k*j)%v] += phi*int(f*i*j%v==a)-1
                        assert not any(axis)
                    checked += 1
    print("unit-class transforms (including prime powers):",checked)


def log_interval(a,b):
    z = F(a-b,a+b)
    assert 0 <= z < 1
    start = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return start, start+2*z**41/(41*(1-z*z))


def test_constants():
    # All exponents in millionths.
    h,d,low,rho = 871250,498000,371240,128750
    assert 2*h+rho == 1_000_000+h
    for y,v,e,eps,saving in ((334000,19000,300,1000,200),
                             (373000,0,50,1000,30)):
        c = 2*(v+e)
        assert min(e,eps,low,y-c) > saving
        assert y+c+d+saving < h
        assert c+(3*d+rho)//2+3*eps+saving < h
        assert 2*y < 800000
    assert 59000+(3*d+rho)//2+300 < h
    assert 2*323000 > 5*rho
    assert 2*323000 > 5*(rho+200)
    assert 180000+323000 > 373250
    assert 260000+369000+371000 == 1_000_000
    assert 180000+323000+497000 == 1_000_000
    ax,bx = log_interval(26,18)
    ay,by = log_interval(369,323)
    lower = ax*ay/F(497,1000)
    total_mass = 2*log_interval(8,1)[0]*log_interval(41,32)[0]/F(66,100)
    assert total_mass > F(156,100)
    upper = max(F(820,371)*by,F(677,371)*bx,F(629,323)*bx)
    assert lower > F(9851,100000)
    assert upper < F(717,1000)
    print("triple mass > 0.09851 W/log X; incidence cap < 0.717")
    print("proposed exponent margins checked")


if __name__ == "__main__":
    test_constants()
    test_steps()
    test_sign()
    test_fourier()
    test_class_transform()
