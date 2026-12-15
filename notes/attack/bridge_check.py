"""Exact, finite arithmetic checks for bridge.md. Python 3.9+, no packages.

The script checks the affine interfaces, some small integer identities and a
lower Riemann sum. It does not test any infinite analytic estimate.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


UNIT = 10**6
EPS = 50
# (rho, h, x, D, L, dmax, umax, qmax, T0) in millionths
NEAR = (817000, 817000, 817000, 494500, 408490, 428000, 318500, 95000, 319000)
FAR = (742500, 871250, 1000000, 498000, 371240, 393000, 270900, 85000, 399940)


def add(*forms):
    return tuple(map(sum, zip(*forms)))


def mul(c, v):
    return tuple(c * t for t in v)


def gap(lhs, rhs):
    """The affine form lhs-rhs, constants come last."""
    if isinstance(lhs, int):
        lhs = (0, 0, 0, lhs)
    if isinstance(rhs, int):
        rhs = (0, 0, 0, rhs)
    return add(lhs, mul(-1, rhs))


U, Q, R = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)
Y = add(Q, R)
D = add(U, Y)


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def evaluate(f, vertex):
    return sum(a * b for a, b in zip(f, vertex))


def vertices(rows):
    """All vertices of a bounded intersection f >= 0 via Cramer's rule."""
    for col in combinations(rows, 3):
        a, b, c, k = zip(*col)
        den = det(a, b, c)
        if not den:
            continue
        rhs = mul(-1, k)
        v = (det(rhs, b, c), det(a, rhs, c), det(a, b, rhs), den)
        if den < 0:
            v = mul(-1, v)
        if all(evaluate(f, v) >= 0 for f in rows):
            yield v


def four_gaps(data, u, y, t):
    """Twice the four negated exponents, including the F12 and F21 branches."""
    rho, h = data[:2]
    return [
        gap(2*rho+h-UNIT, add(mul(2, u), mul(6, y), t)),
        gap(3*rho, add(mul(4, u), mul(8, y), mul(2, t))),
        gap(rho+h-500000, add(mul(2, u), mul(4, y))),
        gap(2*rho+500000, add(mul(4, u), mul(6, y), t)),
    ]


def verify_polytope(data):
    rho, h, x, _, ell, dmax, umax, qmax, t0 = data
    assert 3*t0 > x and 5*t0 < 2*x
    assert t0 + dmax < h and t0 - x + h > umax
    assert (3*t0-x) % 2 == 0
    sigma = (3*t0-x)//2
    assert sigma < ell
    lo = add(mul(4, D), (0, 0, 0, 4*(x-h)-2*x+sigma))
    hi = gap(2*x-2*sigma-3*(x-h), mul(3, D))
    witness = gap(U, Y) if data == NEAR else gap(U, Q)
    for key, t in [('q', Q), ('2r', mul(2, R)), ('y', Y)]:
        first = four_gaps(data, U, Y, t)
        second = four_gaps(data, add(U, R), Q, mul(2, Q))
        rows = [U, gap(umax, U), gap(R, 35000), gap(Q, R), gap(qmax, Q),
                gap(D, ell), gap(dmax, D), gap(mul(2, t), Y),
                add(t, mul(-2, D), mul(-1, R), (0, 0, 0, rho-EPS)),
                gap(first[0], 2*EPS), gap(first[1], 2*EPS), gap(second[1], 2*EPS)]
        todo = first + second + [gap(witness, lo), gap(hi, witness), witness]
        mins = [min(F(evaluate(f, v), v[-1]) for v in vertices(rows)) for f in todo]
        assert min(mins) > 0
        print('  t =', key, 'gaps I, II, T3-left, T3-right (1e-6):',
              min(mins[:4])/2, min(mins[4:8])/2, *mins[8:10])


def mass(data, step=500):
    """Disjoint cubes. All tests hold on the closed cube, q>r in its interior."""
    rho, h, _, delta, ell, dmax, umax, qmax, _ = data
    assert ell + 3*43000 > delta
    precision = 10**17
    value = count = 0
    for u in range(220000+step, umax+1, step):
        for q in range(43000+2*step, qmax+1, step):
            if u+3*q > delta-10:
                break
            for r in range(43000+step, q, step):
                y, d = q+r, u+q+r
                if d-3*step <= ell or d > dmax or 4*d+8*q > 3*rho-2*EPS:
                    continue
                # q >= y/2 and 2r >= y/2 on these cubes by q <= 95000, r >= 43000.
                for t in (q, 2*r, y):
                    if (t >= 2*d+r-rho+EPS
                            and 2*d+4*y+t <= 2*rho+h-UNIT-2*EPS
                            and 4*d+4*y+2*t <= 3*rho-2*EPS):
                        count += 1
                        value += precision*step**3//(u*q*r)
                        break
    lower = F(value, precision)
    scaled = lower * F(168*UNIT, 100*(delta-ell+100))
    print('  Pqr cubes:', count, 'harmonic lower >', int(10**9*lower), 'x 1e-9,',
          'normalized mass >', int(10**6*scaled), 'x 1e-6')
    return scaled


def old_w2(data, factors, a):
    """Exhaust both divisor releases of the original W1-W2, in millionths."""
    rho, h = data[:2]
    k, k2, b = UNIT-rho, UNIT-h, rho-a
    results = []
    for assignment in product([0, 1], repeat=len(factors)):
        u = sum(p*x for p, x in zip(factors, assignment))
        rem = [p for p, x in zip(factors, assignment) if not x]
        y = sum(rem)
        e = u+2*y-b
        if not y or u >= a or 2*e >= b:
            continue
        choices = [sum(p*x for p, x in zip(rem, bits))
                   for bits in product([0, 1], repeat=len(rem))]
        for t1, t2 in product(choices, repeat=2):
            t = t1+t2
            if t <= e:
                continue
            q0, bstar = 2*y+t, y+t2
            q2 = min(q0, bstar+k2+F(7, 64)*max(0, q0-bstar-2*k2))
            obj = 2*q0-UNIT-t+e+max(k, 500000-q0)+max(k2, q2-b+a)
            results.append((F(obj, 2), u, t1, t2))
    print('  optimal original W2 (1e-6), u, t1, t2:', min(results))
    assert min(results)[0] > 0


def small_integer_checks():
    for y in [3, 15, 105]:
        primes = [p for p in [3, 5, 7] if y % p == 0]
        for a in range(y):
            lhs = prod(F(int(a % p == 0))-F(1, p) for p in primes)
            rhs = sum(F((-1)**sum((y//b) % p == 0 for p in primes), y//b)
                      * (int(a % b == 0)-F(1, b)) for b in range(2, y+1) if y % b == 0)
            assert lhs == rhs
    count = 0
    for z1, z2, z3, z4 in product([1, 3, 5, 15], [1, 7, 11], [1, 3, 5, 15], [1, 7, 11]):
        v, w = z1*z2, z3*z4
        delta = gcd(v, w)
        b1, b2 = z1*z3//gcd(z1, z3), z2*z4//gcd(z2, z4)
        level = b1*b2
        assert level == v*w//delta and gcd(b1, b2) == 1
        for ell in range(-level, level+1):
            s1 = (ell*pow(b1, -1, b2)+b2//2) % b2 - b2//2
            assert (ell-s1*b1) % b2 == 0
            assert (s1*b1-ell) % b2 == 0 and 2*abs(s1) <= b2
        for j1, j2 in product(range(-13, 14), repeat=2):
            if not j1*j2:
                continue
            a, b = j1*(w//delta), j2*(v//delta)
            z = a-b
            if not z:
                assert j1 % (v//delta) == j2 % (w//delta) == 0
            else:
                s = gcd(abs(z), level//delta)
                assert a % s == b % s == 0
                count += 1
    print('signed nonzero differences tested:', count)


def crt_lift():
    """Test the extension before the square, including labels not coprime to c."""
    def shift(a, b):
        return a*pow(a, -1, b)

    def lcm(a, b):
        return a*b//gcd(a, b)

    counts = [0, 0]
    for x, y, z, w in product((3, 11), (13, 17), (3, 11), (13, 17)):
        a, b = lcm(5*x, 5*z), lcm(7*y, 7*w)
        a0, a1, a2 = shift(a, b), shift(5*x, 7*y), shift(5*z, 7*w)
        for c, n, k in product((1, 2, 3, 5, 7, 9, 35), range(1, 32), range(-3, 4)):
            m, m1, m2 = n+c*k*a0, n+c*k*a1, n+c*k*a2
            level, l1, l2 = c*a*b, c*35*x*y, c*35*z*w
            assert (m-m1) % l1 == (m-m2) % l2 == 0
            assert (gcd(m, level) == 1) == (gcd(m1, l1) == gcd(m2, l2) == 1)
            if gcd(m, level) != 1:
                continue
            counts[int(gcd(c, a*b) > 1)] += 1
            for j1, j2 in [(-13, 3), (5, 5), (1, -2)]:
                diff = j1*(level//l1)-j2*(level//l2)
                left = j1*(level//l1)*pow(m1, -1, l1)-j2*(level//l2)*pow(m2, -1, l2)
                assert (left-diff*pow(m, -1, level)) % level == 0
    assert min(counts) > 0
    print('CRT lifts, coprime c / common divisor:', *counts)


def example(data, p, q, r, tail, t):
    rho, h, _, delta, ell, dmax, umax, qmax, _ = data
    u, y, d = p+tail, q+r, p+tail+q+r
    assert 95000 < p < 346000 and p+3*q < delta
    assert not tail or (0 < tail < r and d+2*tail < delta)
    assert ell < d <= dmax and u <= umax and 35000 <= r < q <= qmax
    assert t in (q, 2*r, y) and 2*t >= y and t >= 2*d+r-rho+EPS
    assert 2*d+4*y+t <= 2*rho+h-UNIT-2*EPS
    assert max(4*d+4*y+2*t, 4*d+8*q) <= 3*rho-2*EPS


def wall():
    pmin, pmax = 20434, 20436
    u, y = 19*pmax, 4*pmax
    assert 20*pmin > 408500 and u < 408500-15000
    assert min(f[-1] for f in four_gaps(NEAR, (0, 0, 0, u), (0, 0, 0, 3*pmax),
                                             (0, 0, 0, 6*pmax))) > 0
    base = 4*y+u-1000000+91500
    assert base + 183000 == -10240
    for total in [0, 73100]:
        kappa = 183000-total
        # Use the same y in both maxima. The resulting convex bound attains
        # its maximum at an endpoint. All branches are increasing in u.
        cost = max(4*v+u-1000000+91500+F(
            max(kappa, 500000-4*v)+max(kappa, 4*v+2*u-817000-total), 2)
                   for v in (4*pmin, 4*pmax))
        print('  wall near, sum of losses =', total, 'Maass upper exponent (1e-6):',
              cost)
        assert cost == (41532 if total == 0 else -6)
    # The second test uses correlated endpoints: when .5-Q dominates, Q cancels.
    assert 4*y+2*u-1067000-73100//2 == -6
    assert 19*pmin+pmin-408500 == 180
    assert 2*(19*pmin+8*pmin-408500)-73100 > 0
    assert 16*pmin+2*u-817000-4*pmin > 183000
    max_delta_k = 423500-19*pmin
    min_gamma = pmin
    max_omega_at_min = u-393500+min_gamma
    # Twice the upper bound for restoring the missing j frequencies.
    repair = (2*41532-3*min_gamma+max_omega_at_min+max_delta_k-4*pmin)
    assert repair < 0
    print('  wall omitted j frequencies (1e-6):', F(repair, 2))


def stress():
    def scalar(k):
        return (0, 0, 0, k)
    u, y = 425400-65000, 65000
    costs = [-F(row[-1], 2) for row in four_gaps(FAR, scalar(u), scalar(y), scalar(2*y))]
    assert max(costs) == -2950
    assert 128750+425400-54300+20 <= 499950
    assert 128750+422000-64000+20 == 486770
    assert 7*422000+3*136000 > 3098750
    old_w2(FAR, (295000, 64000, 63000), 371250)
    print('  far model four costs (1e-6):', *costs)


if __name__ == '__main__':
    small_integer_checks()
    crt_lift()
    example(NEAR, 300000, 62000, 58000, 0, 120000)
    example(FAR, 269000, 57000, 54000, 0, 111000)
    example(NEAR, 277000, 62000, 55000, 20000, 117000)
    example(FAR, 247000, 75000, 44000, 23000, 88000)
    for data in [NEAR, FAR]:
        print('near' if data == NEAR else 'far')
        verify_polytope(data)
        assert mass(data) > F(58328 if data == NEAR else 53583, UNIT)
        if data == NEAR:
            old_w2(data, (300000, 62000, 58000), 350000)
        else:
            old_w2(data, (269000, 57000, 54000), 322000)
    stress()
    wall()
