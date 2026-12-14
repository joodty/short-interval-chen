"""Independent exact checks for the signed direct-sieve note.

No imports from the prior experiment. The fractions bound constants
and the affine expenditure at every vertex. They do not prove any
asymptotic distribution estimate.
"""

from fractions import Fraction as F
from itertools import product
from math import gcd, prod

D, d0, h0, h1 = map(F, (".477", ".467", ".817", ".921"))
alpha, beta, sigma0 = F(19, 200), F(181, 600), F(".37570")
S = 10**17
J = 34
M = 4096


def ceilq(a, b):
    return -((-a) // b)


def log_interval(p, q):
    """Return lower and upper bounds for S*log(p/q)."""
    assert q > 0 and q <= p <= 3*q
    a, b = p-q, p+q
    assert 2*a <= b
    # 2*atanh(a/b). Each recursion rounds down with error<4/3.
    x = (S*a)//b
    aa, bb = a*a, b*b
    total = 0
    for j in range(J):
        total += (2*x)//(2*j+1)
        x = (x*aa)//bb
    # The omitted series is smaller than one unit of the S-grid.
    assert 8*S < 3*(2*J+1)*2**(2*J+1)
    return total, total + 4*J + 1


def midpoint_remainder(width, max_d2):
    return max_d2*width**3/(24*M*M)


def direct():
    # P=(D-alpha)/alpha, 3<=v<=P. Integrand f(v) with |f''|<=8.
    P = (D-alpha)/alpha
    assert P == F(382, 95)
    width = P-3
    logarg = P*(D-beta)/beta
    main = F(log_interval(logarg.numerator, logarg.denominator)[0], S)
    Q = 2*M*95
    p = 382*2*M
    upper = 0
    for j in range(M):
        v = 3*Q + 97*(2*j+1)
        ll = log_interval(v-2*Q, Q)[1]
        lr = log_interval(v*(p+Q-v), p*Q)[1]
        upper += ceilq(ll*lr*Q, S*(v-Q))
    area = F(upper, S*M)*width + midpoint_remainder(width, 8)
    return 2*(main-area)/D


def reflected(start, upper):
    # J(start/600) with 1-2*beta=238/600. |f''|<=4000.
    assert start in (57, 181)
    Q = 2*M*600
    b = 2*M*181
    val = 0
    for j in range(M):
        v = 2*M*start + (238-start)*(2*j+1)
        logq = log_interval(Q-v-b, b)[int(upper)]
        num, den = logq*Q*Q, v*(Q-v)
        val += ceilq(num, den) if upper else num//den
    width = F(238-start, 600)
    error = midpoint_remainder(width, 4000)
    return width*F(val, S*M) + (error if upper else -error)


def constants():
    assert alpha+3*beta == 1
    assert 4 < D/alpha < 6 and alpha < D-beta < 3*alpha
    G = direct()
    I = reflected(57, True)/2 - reflected(181, False)/6
    loss = 4*h0*I/sigma0
    gap = G-loss
    assert G > F("3.42794")
    assert gap > F(".00140")
    prints = [("G lower", G, False), ("I upper", I, True),
              ("debit upper", loss, True), ("gap lower", gap, False)]
    print("Directed bounds in units of 1e-12")
    for label, x, up in prints:
        print(label, -((-x)*10**12//1) if up else x*10**12//1)
    assert F(".00050")/5 == F(".0001")


def vertices():
    delta, u, eta = map(F, (".021", ".081", ".0001"))
    assert 2*delta < alpha
    assert D-d0 < alpha
    assert 1-h1 + max(0, 2*D-h1) == F(".112")
    print("Corner costs, in units of 1e-6")
    print("h k rho kappa A_* omega | savings: large-g Z=0 shifts completion")
    for h, k in product((h0, h1), (d0, D)):
        rho = 2*d0-h
        kappa = k+D-h-rho
        a = k-rho-alpha
        omega = max(0, 1-h+u+alpha-a)
        savings = [eta, (delta-kappa)/2-eta,
                   u/4-kappa-eta, (a-omega)/8-kappa-7*eta/4]
        assert rho > D-d0
        assert d0-beta-rho > delta
        assert h-rho > D
        assert h-F(3, 4)-rho/4 > 0
        assert a > u+alpha+2*eta
        assert min(savings) >= eta
        assert rho+h-h0 == F(".117")
        print(*(x*10**6 for x in (h, k, rho, kappa, a, omega, *savings)))


def prime_factors(q):
    f = []
    for p in range(2, q+1):
        if q % p:
            continue
        q //= p
        if q % p == 0:
            return None
        f.append(p)
    return tuple(f)


def divisors(f):
    return [prod(p for p, use in zip(f, bits) if use)
            for bits in product((False, True), repeat=len(f))]


def masks():
    Q = 180
    fac = {n: prime_factors(n) for n in range(1, Q+1)}
    phi = {n: prod(p-1 for p in f) for n, f in fac.items() if f is not None}
    dv = {n: divisors(fac[n]) for n in phi}
    mu = {n: (-1)**len(fac[n]) for n in phi}
    tests = 0
    # One unit-mass row at a time. The difference t can be zero.
    for t in range(-21, 22):
        c = {r: prod((int(t % p == 0) - F(1, p)) for p in fac[r])
             for r in phi}
        for r in phi:
            assert abs(c[r])*r <= gcd(r, t)
            V = c[r]-F(1, r*phi[r])
            inv = sum(F(mu[r//j], r//j)*(int(t % j == 0)-F(1, phi[j]))
                      for j in dv[r])
            assert V == inv
            recover = sum((c[j]-F(1, j*phi[j]))*F(j, r) for j in dv[r])
            assert recover == int(t % r == 0)-F(1, phi[r])
            tests += 1
    print("Exact additive-mask examples", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    vertices()
    constants()
    masks()
