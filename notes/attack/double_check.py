"""Finite checks for double.md. Python standard library, no file writes."""
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import gcd, lcm, prod, sqrt


def prime_list(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(sqrt(p)) + 1))]


def check_exponents():
    near = []
    far = []
    for h, theta, beta in product(map(F, [".817", ".818"]),
                                  map(F, [".1149", ".156"]),
                                  map(F, [".338", ".3475"])):
        z = max(theta, F(".4945") - beta + F(".0005"))
        assert beta + theta - F(".0005") > F(".346")
        assert z <= F(".157")
        near.append((theta - beta, 2 * z + F(".5") - h, z + F(".25") - h / 2))
    near_max = tuple(map(max, zip(*near)))
    assert near_max == tuple(map(F, ["-.182", "-.003", "-.0015"]))
    for h, x, theta in product(map(F, [".87125", ".8715"]), map(F, [".9995", "1"]),
                               map(F, ["0", ".079"])):
        tau = x - h
        ell = F(".04")
        delta = F(".498")
        b0 = (3 * h - x - 3 * delta) / 2
        assert x - h + F(".3475") >= F(".4755")
        assert ell < tau
        assert 2 * tau + delta + theta - x <= F("-.165")
        trivial = 3 * (tau + delta) / 2 + theta - x
        assert trivial == theta - b0
        diag = trivial + (ell - theta) / 2
        off = trivial + delta / 4 - (2 * tau + 2 * delta + theta - x) / 2 + (tau - ell) / 4
        assert off == (theta - b0) / 2 - ell / 4
        far.append((diag, off))
    far_max = tuple(map(max, zip(*far)))
    assert far_max == tuple(map(F, ["-.000375", "-.0004375"]))
    for low, high, p1, p2, q1, q2, r1, r2, x_min in [
            (".817", ".818", ".128", ".129", ".343", ".3435", ".3445", ".347", ".3475"),
            (".817", ".818", ".145", ".1455", ".326", ".3265", ".345", ".347", ".3475"),
            (".9995", "1", ".073", ".074", ".461", ".462", ".4635", ".466", ".4755")]:
        assert F(low) - F(p2) - F(q2) == F(r1)
        assert F(high) - F(p1) - F(q1) == F(r2)
        assert F(p2) < F(q1) < F(q2) < F(r1) < F(r2) < F(x_min)
        assert F(".65") * F(r2) < (F(".87125") if low == ".9995" else F(low)) - F(p2) - F(q2)
    print("near (zero, spectral 1, spectral 2)", [float(n) for n in near_max])
    print("far (diagonal, off-diagonal)", [float(n) for n in far_max])


def check_formal_log():
    # X=21, B_min=13, m<13^3. No squarefreeness restriction.
    size = 13 ** 3
    delta = [0, 1] + [0] * (size - 2)
    zero = [0] * size

    def conv(a, b):
        c = zero.copy()
        for i in range(1, size):
            if a[i]:
                for j in range(1, (size - 1) // i + 1):
                    if b[j]:
                        c[i * j] += a[i] * b[j]
        return c

    def log_and_inverse(y):
        t = [int(2 <= n < y) for n in range(size)]
        power = delta
        lg, inv = zero.copy(), delta.copy()
        for k in range(1, size.bit_length()):
            power = conv(t, power)
            for n, v in enumerate(power):
                if v:
                    lg[n] -= F((-1) ** k * v, k)
                    inv[n] += (-1) ** k * v
        return lg, inv

    lg, _ = log_and_inverse(21)
    lg0, inv0 = log_and_inverse(13)
    linear = conv(inv0, [int(13 <= n < 21) for n in range(size)])
    quadratic = conv(linear, linear)
    for n in range(1, size):
        assert lg[n] == lg0[n] + linear[n] - F(quadratic[n], 2)
    count = 0
    for p, q, r in combinations_with_replacement(prime_list(20), 3):
        m = p * q * r
        if p < q < r and 21 * 21 < m < size:
            assert lg[m] == 2
            assert -F(quadratic[m], 2) == 2 * (q >= 13)
            count += 1
    print("formal log", size - 1, "coefficients and", count, "triples")


def check_mixed():
    count = 0
    for c1, c2, e1, e2 in product((1, 5, 7, 35), (1, 5, 7, 35),
                                  (1, 11, 13, 121), (1, 11, 13, 121)):
        q = lcm(c1, c2)
        D = lcm(e1, e2)
        v1 = q // c1 * (D // e1)
        v2 = q // c2 * (D // e2)
        assert gcd(v1, v2) == 1
        for j1, j2, d in product((-3, -1, 1, 3), repeat=3):
            if d <= 0:
                continue
            k = j1 * v1 - j2 * v2
            u = 2
            lhs = F(j1 * pow(u * e1, -1, c1 * d), c1 * d) - F(j2 * pow(u * e2, -1, c2 * d), c2 * d)
            rhs = F(k * pow(D * u, -1, q * d), q * d)
            assert (lhs - rhs).denominator == 1
            assert F(j1, u * e1 * c1 * d) - F(j2, u * e2 * c2 * d) == F(k, u * D * q * d)
            count += 1
    print("mixed phases", count)


def check_complete():
    transforms = 0
    correlations = 0
    for q in [3, 5, 7, 11, 15, 21, 35]:
        primes = [p for p in prime_list(q) if q % p == 0]
        units = [u for u in range(q) if gcd(u, q) == 1]
        roots = [exp(2j * pi * n / q) for n in range(q)]

        def S(m, n):
            return sum(roots[(m * pow(u, -1, q) + n * u) % q] for u in units)

        N = 32
        for e in [1, 2, q - 1]:
            vals = [(a, b, prod(int((N - e * a * b) % p == 0) - 1 / p for p in primes))
                    for a in range(q) for b in range(q)]
            # Include zero, signed frequencies and frequencies divisible by factors of q.
            freqs = sorted(set([-1, 0, 1, q, *primes]))
            for j, k in product(freqs, repeat=2):
                lhs = sum(v * roots[(j * a + k * b) % q] for a, b, v in vals)
                assert abs(lhs - S(N, j * k * pow(e, -1, q))) < 1e-8
                transforms += 1
        Kl = [S(1, n) / sqrt(q) for n in range(q)]
        for a, b, r in product(units, units, range(q)):
            actual = sum(Kl[a * n % q] * Kl[b * n % q].conjugate() * roots[r * n % q]
                         for n in range(q))
            ref = 0j
            for u in units:
                v = (a * u + r) * pow(b, -1, q) % q
                if gcd(v, q) == 1:
                    ref += roots[(pow(u, -1, q) - pow(v, -1, q)) % q]
            assert abs(actual - ref) < 1e-8
            assert abs(actual) <= 3 ** len(primes) * sqrt(q * gcd(a - b, q)) + 1e-8
            correlations += 1
    print("complete transforms", transforms, "and correlations", correlations)


def check_shift():
    endpoints = []
    for h, x, theta, rho in product(map(F, [".87125", ".8715"]),
                                     map(F, [".9995", "1"]),
                                     map(F, ["0", ".096"]),
                                     map(F, [".101", ".197"])):
        u, ell, scale = map(F, [".498", ".022", ".202"])
        zeta = x - h
        assert 2 * (x - theta - F(".0005")) / 3 - zeta > F(".473")
        assert 4 * (x - theta - F(".0005")) / 3 + theta - x > F(".30")
        m = 2 * (zeta + u) + theta - x
        assert m < F(".351") and m - u <= F("-.148")
        p = 3 * (zeta + u) / 2 + theta - x
        endpoints.append((p + (ell - theta) / 2, p - (m - scale) / 4,
                          p - (u - rho) / 8, p + (u - rho) / 8 - m / 4,
                          p + (u + zeta - ell - scale) / 8 - m / 4))
        assert h - F(".3475") - theta >= F(".42775")
    robust = tuple(map(max, zip(*endpoints)))
    assert robust == tuple(map(F, ["-.000875", "-.000750", "-.001500", "-.001625", "-.00090625"]))
    print("far, restricted support", [float(n) for n in robust])
    for c, q in [(3, 5), (3, 35), (5, 21)]:
        def Kl(v, n):
            return sum(exp(2j * pi * ((pow(u, -1, v) + u * n) % v) / v)
                       for u in range(1, v) if gcd(u, v) == 1) / sqrt(v)
        for a in range(c * q):
            assert abs(Kl(c * q, a) - Kl(c, a * pow(q, -2, c)) * Kl(q, a * pow(c, -2, q))) < 1e-8
    print("CRT, 225 arguments")


if __name__ == "__main__":
    check_exponents()
    check_shift()
    check_formal_log()
    check_mixed()
    check_complete()
