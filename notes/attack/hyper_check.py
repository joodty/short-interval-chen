"""Finite tests for hyper.md.  No analytic assertion follows from these tests."""
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod, sqrt


def factors(n):
    result = {}
    t = 2
    while t * t <= n:
        while n % t == 0:
            result[t] = 1 + result.get(t, 0)
            n //= t
        t += 1
    if n > 1:
        result[n] = 1
    return result


def divisors(n):
    ds = [1]
    for p, k in factors(n).items():
        ds = [x * p ** j for x in ds for j in range(k + 1)]
    return ds


def mobius(n):
    ps = factors(n)
    return 0 if any(k > 1 for k in ps.values()) else (-1) ** len(ps)


def kernel(s, y):
    return F(sum(d * mobius(s // d) for d in divisors(gcd(s, y))), s)


def check_windows():
    rows = [
        ("near", ".962", ".989", ".3102", ".3108", ".3400", ".3404", ".3487", ".3499"),
        ("far", ".986", ".992", ".3102", ".3108", ".3400", ".3404", ".3487", ".3499"),
        ("near", ".9884", ".9889", ".3298", ".3300", ".3328", ".3330", ".3369", ".3375"),
    ]
    for name, *data in rows:
        h0, h1, e0, e1, a0, a1, b0, b1 = map(F, data)
        delta = F(".4945" if name == "near" else ".498")
        assert b0 < 1 - e1 - a1 < 1 - e0 - a0 < b1
        assert e1 < a0 < a1 < b0 and 2 * a0 + b0 > 1
        margins = []
        for h in [h0, h1]:
            for x in ([h] if name == "near" else [h, F(1)]):
                assert b1 * x < x - h + F(".3475")
                assert h - (e1 + a1) * x > F(".8") * b1 * x
                for t, a, b in product([e0, e1], [a0, a1], [b0, b1]):
                    theta, alpha, beta = x * t, x * a, x * b
                    assert F(".10") <= theta <= F(".36")
                    assert F(".10") <= alpha <= F(".36")
                    assert beta - x + h >= F(".301") and beta <= F(".39")
                    gap = beta - theta - delta - F(".5005") - F("1.5") * x + F("2.5") * h
                    assert gap > 0
                    margins.append(gap)
        print(name, float(h0), "last margin in (2)", float(min(margins)))
    p_min = F(".301") - F(".0002")
    gamma = F(".346") + F(".173") - p_min
    assert gamma == F(".2182")
    h = F(".96")
    x = F(1)
    lam = F(".00001")
    sp1 = max(2 * gamma + F(".5") + x / 2 - 3 * h / 2,
              gamma + F(".25") - h / 2) + lam / 2
    assert sp1 == F("-.003595")
    xi_margin = F(".0005") - F(".0002") - F(".00005")
    sp2 = max(-xi_margin, (-xi_margin + lam) / 2)
    assert sp2 == F("-.00012")
    print("small and large w spectral bounds", float(sp1), float(sp2))


def check_sieve():
    # Allow shared prime factors among u, w, and v0, and powers in w.
    N, v0, e, upper, threshold = 2 ** 6 * 3 * 5, 7 * 11, 14, 440, 24
    f = gcd(v0, e)
    assert gcd(v0, N) == 1
    total = {True: F(0), False: F(0)}
    ref = F(0)
    count = 0
    for P in range(threshold + 1, upper + 1):
        if gcd(P, e) != 1:
            continue
        ps = factors(P)
        prime = ps == {P: 1}
        parts = [(u, P // u) for u in divisors(P)
                 if mobius(u) and max(factors(u), default=1) <= isqrt(upper)]
        assert sum(mobius(u) for u, w in parts) == int(prime)
        for a, b in [(1, 1), (5, 9), (9, 13), (19, 32)]:
            y = N - a * b * e
            if prime:
                ref += kernel(P * v0, y)
            for u, w in parts:
                s = u * w * v0 // f
                total[w > threshold] += F(mobius(f) * mobius(u), f) * kernel(s, y)
                count += 1
    assert ref == sum(total.values()) and total[True] and total[False]
    print("sieve expansions", count, "both branches nonzero")


def check_assignment():
    count = 0
    for u, w, v in product((1, 2, 3, 6, 10, 15), (1, 2, 4, 12, 25, 27, 60, 75),
                            (1, 2, 3, 5, 6, 10, 15)):
        s = u * w * v
        for r in divisors(s):
            if mobius(r) == 0:
                continue
            q = s // r
            for g in divisors(q):
                q1 = q // g
                wd = gcd(q1, w)
                left = q1 // wd
                uu = gcd(left, u)
                vv = left // uu
                assert v % vv == 0
                for p, b in factors(q1).items():
                    want = factors(w).get(p, 0)
                    found = (b + factors(g).get(p, 0) + factors(r).get(p, 0)
                             - factors(u).get(p, 0) - factors(v).get(p, 0))
                    assert want == found
                    assert factors(left).get(p, 0) == max(0, b - found)
                count += 1
    print("prime-power allocations", count)


def check_poisson():
    count = 0
    for s in (4, 8, 9, 12, 15, 18, 25, 27, 36):
        roots = [exp(2j * pi * t / s) for t in range(s)]
        units = [t for t in range(s) if gcd(s, t) == 1]
        kc = [float(kernel(s, n)) for n in range(s)]
        for N, e in product((6, 12, 20), sorted(set([1, units[1], units[-1]]))):
            vals = [(a, b, kc[(N - e * a * b) % s]) for a in range(s) for b in range(s)]
            for a in range(s):
                lhs = sum(kc[(N - e * a * b) % s] for b in range(s))
                assert abs(lhs - s * int(a == 0) * kc[N % s]) < 1e-9
            for j, k in product((-3, -2, 0, 1, 2, 3), repeat=2):
                lhs = sum(v * roots[(j * a + k * b) % s] for a, b, v in vals)
                rhs = sum(roots[(N * pow(e * t, -1, s) + j * k * t) % s] for t in units)
                assert abs(lhs - rhs) < 1e-8
                count += 1
    print("non-unit and signed Fourier tests", count)


def check_retention():
    for d_max, t, expect in [
        (".4245", ".02", [F(17, 6000), F(".0575"), F(".0715")]),
        (".4355", "0", [F(7, 6000), F(".0165"), F(".0695")]),
    ]:
        vals = []
        for x, d in product(map(F, [".817", "1"]), map(F, [".40849", d_max])):
            theta = F(t)
            a = 4 * d - 2 * x + theta
            b = 2 * x - 2 * theta - 3 * d
            j_min = d - max(F(".34") * x, F(".3475"))
            j_max = d - (x - theta) / 3
            vals.append((b - 2 * j_max, b - 2 * a - F(".095"), d - F(".346") - a + j_min))
        limits = list(map(min, zip(*vals)))
        assert limits == expect, (limits, expect)
        print("retention", d_max, [float(v) for v in limits])

    counts = 0
    for p in [3, 5, 7, 11, 13, 17]:
        roots = [exp(2j * pi * n / p) for n in range(p)]
        def Kl3(x):
            if not x % p:
                return 0j
            return (sum(roots[(a + b + x * pow(a * b, -1, p)) % p]
                        for a, b in product(range(1, p), repeat=2)) + 1 / (p - 1)) / p

        vals = [Kl3(x) for x in range(p)]
        positions = [k for k in range(1, min(p, 7))]
        for j, jp, c, cp in product(positions, repeat=4):
            a = j * pow(c, -1, p)
            b = jp * pow(cp, -1, p)
            actual = sum(vals[a * n % p] * vals[b * n % p].conjugate() for n in range(p))
            exp_val = p * int((j * cp - jp * c) % p == 0) - p / (p - 1)
            assert abs(actual - exp_val) < 1e-8
            counts += 1
    print("retained column, proportional pairs", counts)


def check_sieve_masks():
    lam = F(".00001")
    bound = F(".170") + F(".445") - F(".2985") + 4 * lam
    gap = max(bound + F(".5") - F(".817"), (bound + F(".5") - F(".817") + 5 * lam / 2) / 2)
    assert gap == F("-.0002175")
    assert 4 * F(".445") - 2 * F(".817") < F(".1462")
    assert 2 * F(".817") - 3 * F(".445") > max(2 * F(".1462"), F(".2985"))
    N = 30
    cases = 0
    for uv, e in product((7, 11, 77), (5, 7, 12, 14, 22, 26, 77)):
        for w in range(1, 200):
            if gcd(w, uv * N) > 1 or not mobius(w):
                continue
            f0, f1 = gcd(e, uv), gcd(e, w)
            wp = w // f1
            assert gcd(e, wp) == 1
            for a, b in [(2, 5), (3, 4)]:
                y = N - e * a * b
                assert kernel(uv * w, y) == F(mobius(f0 * f1), f0 * f1) * kernel((uv // f0) * wp, y)
            cases += 1
        for wp in range(1, 200):
            direct = int(gcd(wp, uv * N) == 1) * mobius(wp) ** 2
            brute = sum(mobius(b) * mobius(l) * mobius(t)
                        for b in divisors(wp) if wp % (b * b) == 0
                        for l in divisors(gcd(wp, uv)) for t in divisors(gcd(wp, N)))
            assert direct == brute
    print("squarefree extension", cases, "cases, exponent", float(gap))


def check_crt():
    N = 128
    local = {}
    for p in [3, 5, 7, 11]:
        roots = [exp(2j * pi * x / p) for x in range(p)]
        local[p] = [0j] + [
            (sum(roots[(r + z + a * pow(r * z, -1, p)) % p]
                 for r in range(1, p) for z in range(1, p)) + 1 / (p - 1)) / p
            for a in range(1, p)]
    def K(m, n):
        return prod(local[p][N * pow(m // p, -3, p) * n % p] for p in factors(m))
    tests, pairs = 0, 0
    for c, q0, ys in [(3, 1, [5, 7, 11]), (5, 3, [1, 7, 11]),
                       (7, 1, [3, 5, 11]), (15, 1, [7, 11])]:
        rows = []
        for y, e in product(ys, range(1, 14)):
            q = q0 * c * y
            if gcd(q, e) != 1:
                continue
            t = pow(e * y ** 3, -1, c)
            row = []
            for n in range(q):
                exact = K(q, n * pow(e, -1, q))
                common = K(c, n * pow(q0, -3, c) * t)
                rest = K(q0 * y, n * pow(e * c ** 3, -1, q0 * y))
                assert abs(exact - common * rest) < 1e-8
                tests += 1
                if n < q0 * y:
                    row.append(rest)
            rows.append((y, e, t, row))
        for (y, e, t, r1), (z, f, s, r2) in product(rows, repeat=2):
            if t != s:
                continue
            j = q0 * y * z // gcd(y, z)
            exact = sum(r1[n % len(r1)] * r2[n % len(r2)].conjugate() for n in range(j))
            if y == z:
                assert (e - f) % c == 0
                ref = prod(p * int((e - f) % p == 0) - p / (p - 1) for p in factors(q0 * y))
            else:
                ref = 0
            assert abs(exact - ref) < 1e-7
            pairs += 1
    print("CRT factorization", tests, "matched-bucket pairs", pairs)


def ternary(values):
    sums = {0}
    for v in values:
        sums = {a + k * v for k in (-1, 0, 1) for a in sums}
    return sums


def check_signed():
    from itertools import combinations_with_replacement
    tests = 0
    for k in range(7):
        for b in combinations_with_replacement(range(1, 10), k):
            actual = sorted(ternary(b))
            gap = max((y - x for x, y in zip(actual, actual[1:])), default=0)
            assert gap == max([0] + [v - 2 * sum(b[:i]) for i, v in enumerate(b)])
            for w in (1, 3, 5, 7, 10):
                heavy = ternary(v for v in b if v >= w)
                tail = sum(v for v in b if v < w)
                for a in (-4, 0, 1, 5, 9, 13, 22):
                    ok = any(a <= t <= a + w for t in actual)
                    assert ok == any(a - tail <= z <= a + w + tail for z in heavy)
                    tests += 1
    print("exact signed-gap and short interval tests", tests)
    # Rational arithmetic via integer numerators for each common denominator.
    target = (169, 198)
    for den, values, expected in [
        (1, [290, 36, 36, 36, 36], True), (9, [434] * 9, True),
        (13, [434] * 13, False), (1, [346, 44, 44], False)]:
        assert any(target[0] * den < z < target[1] * den for z in ternary(values)) == expected


def check_rosser_table():
    for pos, d, theta, margin1, margin2 in [
            ("near", ".45075", ".020", ".00900", ".00050"),
            ("near", ".46200", "0", ".00150", ".01800"),
            ("far", ".42325", ".020", ".00125", ".03525"),
            ("far", ".43075", ".005", ".00125", ".05025"),
            ("far", ".43325", "0", ".00125", ".05525")]:
        x, h, delta = map(F, (".817", ".817", ".4945") if pos == "near" else ("1", ".87125", ".498"))
        d, theta = F(d), F(theta)
        a = 4 * (d + x - h) - 2 * x + theta
        b = 2 * x - 2 * theta - 3 * (d + x - h)
        assert d - a > F(".17")
        assert b - a - (delta - d) == F(margin1)
        assert b + d - F(".692") == F(margin2)
        print("Rosser", pos, float(d), margin1, margin2)


def check_dual_transform():
    count = 0
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
        roots = [exp(2j * pi * x / p) for x in range(p)]
        K = [0j] + [(sum(roots[(a + b + n * pow(a * b, -1, p)) % p]
                         for a, b in product(range(1, p), repeat=2)) + 1 / (p - 1)) / p
                    for n in range(1, p)]
        for A, B in product(range(1, p), repeat=2):
            for r in range(p):
                actual = sum(K[A * b % p] * roots[B * b * r % p] for b in range(p)) / sqrt(p)
                ref = 0j
                if r:
                    z = -A * pow(B * r, -1, p)
                    ref = (sum(roots[(t + z * pow(t, -1, p)) % p] for t in range(1, p))
                           - 1 / (p - 1)) / sqrt(p)
                assert abs(actual - ref) < 1e-8
                count += 1
    print("dual local transformation", count)


def check_shift_margins():
    x = F(".817")
    for d, sigma, s1, s2, tiny, xi, z, block, k, height, bad in [
            (".440312505", ".061937520", ".189188", ".1891881", ".0000001",
             ".0000000001", ".08", ".0551", 10, ".006", ".012"),
            (".46688", "0", ".233545", ".233555", ".00001",
             ".00000001", ".15", ".1105", 5, ".004", ".025")]:
        d, sigma, s1, s2, tiny, xi, z, block, height, bad = map(
            F, [d, sigma, s1, s2, tiny, xi, z, block, height, bad])
        assert s1 + tiny <= s2
        assert k * (block - tiny) > d + s2 - z
        sigma += 3 * xi
        R = x + s1 - 2 * d - sigma - F(".0004")
        assert s1 - F(".0004") > z + tiny
        assert block + height < R
        completion = min(R - (z + tiny + bad) / 2, (z - bad) / 2)
        collision = min(height, bad / k)
        gain = min(completion, collision) / (2 ** k)
        baseline = (3 * d + s2 - 2 * x + 2 * sigma) / 2
        diagonal = 4 * d - 2 * x + sigma - s1
        assert diagonal < 0 < baseline < min(gain, F(".0001"))
        print("shift", float(d), "R min", float(R), "diag", float(diagonal),
              "off before", float(baseline), "extra", float(gain))
    p, l, eps = map(F, [".021243", ".0194365", ".00000002"])
    for b, c in product([p - eps, p + eps], [l - eps, l + eps]):
        s, d = 11 * b, 11 * b + 12 * c
        assert d > 4 * x / 7
        assert d + l + 3 * eps < F(".4945") and d + 3 * (l - eps) > F(".4945")
        assert (F(".4945") - d) / 3 < F(".0092")
        R = x + s - 2 * d
        assert R > F(".11684")
        assert 5 * b + F(".008") < R
        assert max(9 * b / 2 - R, -9 * b / 2) < F("-.021")
        assert 4 * d - 2 * x - s < F("-.000026")
        assert 0 < (3 * d + s - 2 * x) / 2 < F(".000204") < F(".008") / 32
    print("23-factor support, all vertices")


def check_corner_count():
    # Every collision at a prime determines one coordinate class if the others are fixed.
    blocks = [2, 3, 5, 7]
    k = len(blocks)
    omega = list(product((0, 1), repeat=k))
    checked = 0
    for p in (11, 13, 17, 19):
        for h in product(range(1, 5), repeat=k):
            shifts = [sum(a * b * t for a, b, t in zip(w, blocks, h)) % p for w in omega]
            first = {}
            for i, t in enumerate(shifts):
                if t in first:
                    diff = [a - b for a, b in zip(omega[i], omega[first[t]])]
                    j = next(j for j in range(k) if diff[j])
                    offset = sum(diff[r] * blocks[r] * h[r] for r in range(k) if r != j)
                    assert (-offset * pow(diff[j] * blocks[j], -1, p) - h[j]) % p == 0
                    checked += 1
                else:
                    first[t] = i
    print("collision certificates", checked)


if __name__ == "__main__":
    check_dual_transform()
    check_shift_margins()
    check_corner_count()
    check_crt()
    check_signed()
    check_rosser_table()
    check_retention()
    check_sieve_masks()
    check_windows()
    check_sieve()
    check_assignment()
    check_poisson()
