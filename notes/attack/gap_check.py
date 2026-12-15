"""Finite checks for gap.md, Python 3.9+, no dependencies.

All input exponents are in millionths, except the labels 1,...,5 used
in the small subset computation. No claim of testing the spectral inputs.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod, lcm

S = 10**6
L, A, B = 294100, 348100, 351600
G = B - A
LOW, HIGH = 816990, 820500
BINS = {
    1: (54000, 62000),
    2: (109000, 125000),
    3: (171000, 183000),
    4: (223000, 244000),
    5: (289000, 295000),
}
EXPECTED = {
    "2222222": 90, "422222": 30, "44222": 6, "33332": 0,
    "44411": 18, "4442": -6, "5333": -6,
}


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def contained(label, a, b):
    l, r = BINS[label]
    require(l <= a <= b <= r, label, a, b)


def analytic():
    # Upper bound the two spectral maxima separately after retaining
    # 2Q + max(K, 1/2-Q) as an increasing function of Q.
    d = 410000
    for h, short_max in ((817000, A), (820400, B)):
        p, q, big_q = 58700, 67000, 308000
        first = d+p+short_max-h
        delta = h-2*short_max
        second = (2*big_q-S+max(S-h, S//2-big_q)
                  + max(S-h, big_q-delta))
        require(first <= -100 and second <= -1200, h, first, second)
        require(L > 294000 and 2*q < h-short_max, "lower split")
    q = 67000
    slack = 351500-817000//2
    big_q = 4*q
    upper = 2*big_q-S+slack+max(183000, S//2-big_q)+max(183000, big_q)
    require(B > 351500 and slack <= -57000 and upper <= -21000
            and 2*(2*q+slack) < 817000//2, upper)
    # The first and second exponents of hyper D3 are monotone in d.
    for d, theta in ((408900, 106000), (410000, 100000)):
        a = 4*d-1634000+theta
        b = 1634000-2*theta-3*d
        margins = (b-a-(494500-d), b+d-588000, d-a,
                   817000-3*d//2-theta-500)
        require(a > 0 and min(margins) > 0, d, margins)
        print("Near D3 and two-column margins (ppm)", d, theta, margins)
    # All seven prime coordinates may independently vary by 1 ppm.
    lo, hi = 58399, 58401
    require(408490 < 7*lo <= 7*hi < 408900 and 5*hi < 294000
            and 6*hi < 351500 and 5*hi < 308000
            and 8*hi < 494500 < 10*lo, "seven-factor example")


def positions():
    l2, h2 = LOW-2*B, HIGH-2*A
    bmin, bmax = LOW-B, HIGH-A
    mmin = bmin-L
    require((G, l2, h2, bmin, bmax, mmin) ==
            (3500, 113790, 124300, 465390, 472400, 171290))
    require(G < A-L and 2*(A-L) > 106000 and L+G < 347400 < 347600 < A)
    require(5*L < 2*LOW and 3*L-LOW < 66000)
    require(LOW-2*L-106000 > 122000 and LOW-2*L-106000 > 106000)
    require(bmin-h2 > L and 3*mmin > bmax and L+G < bmin)
    # No large prime can straddle the moving theta threshold.
    u0, u1 = 100000-G, 106000
    require(u0+Fraction(bmin-G, 2) > L and u1+L < bmin)
    require((bmin-G)-(B-u0)+u0 > L and 2*(A-u1) > bmax)
    contained(2, l2, h2)
    contained(3, mmin, B-mmin)
    contained(4, A-h2, B-l2)
    require(2*h2 < A and 2*l2+mmin > B and 4*l2 > B)
    pmin = Fraction(bmin, 2)
    contained(1, A-L, L-pmin)
    contained(4, bmin-(L-(A-L)), L-(A-L))
    contained(4, Fraction(bmin-G, 2), Fraction(bmax+G, 2))
    contained(2, A-Fraction(bmax+G, 2), B-pmin)
    # P+u in H but Q+u below L.
    jump = Fraction(bmin+A-L, 2)
    umax = B-jump
    require(umax < 100000 and A-umax > 2*h2 and 3*l2 > L)
    require(2*mmin > L and 2*l2+mmin-G > B and L+h2 < bmin)
    # P+u in the reflected gap.
    contained(5, bmin-Fraction(B, 2), L)
    contained(3, mmin, bmax-bmin+Fraction(B, 2))
    # One more large prime in the first group, beside two 1's or one 2.
    contained(4, A-2*(L-pmin), B-2*(A-L))
    contained(4, A-(B-pmin), B-(A-Fraction(bmax+G, 2)))
    require(2*(A-Fraction(bmax+G, 2))+A//2 > B)
    print("Near interval checks (ppm)", l2, h2, bmin, bmax, mmin)


def admissible_patterns():
    # Independent coarse over-cover. A subset whose entire closed
    # enclosure is inside either deleted band excludes the whole row.
    seen = set()
    for k in range(3, HIGH//BINS[1][0]+1):
        for row in combinations_with_replacement(BINS, k):
            if sum(BINS[j][0] for j in row) > HIGH:
                continue
            if sum(BINS[j][1] for j in row) < LOW:
                continue
            if sum(BINS[j][1] for j in row[:-3]) <= 100000:
                continue
            intervals = {(0, 0)}
            for j in row:
                l, r = BINS[j]
                intervals |= {(a+l, b+r) for a, b in intervals}
            if any((a >= L and b <= A) or (a >= B and b <= LOW-B)
                   for a, b in intervals):
                continue
            seen.add("".join(str(j) for j in reversed(row)))
    require(seen == set(EXPECTED), sorted(seen))


def partitions(weights, cap=5):
    # Add labelled elements to an existing block or start a new one.
    # All unordered partitions with block weight <=cap are generated once.
    k = len(weights)
    out = [0]*(k+1)

    def visit(pos, sums):
        if pos == k:
            out[len(sums)] += 1
            return
        z = weights[pos]
        for i, value in enumerate(sums):
            if z+value <= cap:
                visit(pos+1, sums[:i]+[z+value]+sums[i+1:])
        visit(pos+1, sums+[z])

    visit(0, [])
    return out


def coefficients():
    require(all(54000*j <= l <= r <= 62500*j
                for j, (l, r) in BINS.items()))
    require(5*62500 < 347400 and 6*54000 > L)
    for word, target in EXPECTED.items():
        values = list(map(int, word))
        parts = partitions(values)
        base = sum((-1)**(k-1)*factorial(k-1)*parts[k]
                   for k in range(1, len(parts)))
        correction = 2*parts[3]
        for i, value in enumerate(values):
            if value == 1:
                correction -= 6*partitions(values[:i]+values[i+1:])[3]
        require(base-correction == target, word, parts, base, correction)
        print("Squarefree labels, log, Q3, remaining", word, base,
              correction, target)


def far_low(d, a, y):
    # (11): piecewise affine after taking the upper envelope for Q.
    q = 3*y
    k = 128750
    delta = 742500-a-d
    nu0 = max(0, 2*q-613750-delta+30)
    second = (2*q-S-delta-k+2*nu0+max(k-nu0, 500000-q)
              + max(k, q-871250+2*a))
    require(0 < delta < k and 2*y < 371250 and d-y < a)
    require(nu0 < delta and second < 0, d, a, y, nu0, second)
    return delta-nu0, -second


def far_direct(y):
    q = 4*y
    require(4*y < 371250)
    return 2*q-S+max(257500, 500000-q)+max(128750, q)


def far_beta(d):
    return min(480550-Fraction(6*d, 5), 530550-Fraction(4*d, 3))


def far_checks():
    require(399940+397800 < 871250 and 5*399940 < 2*S)
    require(2*99910 == 3*399940-S)
    require(far_beta(375000) == 30550 == 530550-4*375000//3)
    require(far_beta(390000) == 10550)
    rows = []
    for d in (371240, 375000, 397800):
        beta = far_beta(d)
        for a in (271190, 742500-d-200):
            y = d-a+beta+10
            g1, g2 = far_low(d, a, y)
            require(y <= 135122 and g1 >= 120 and g2 >= 820)
            rows.append((int(d), int(a), int(y), int(g1), int(g2)))
        y = 2*d-742500+200+beta+10
        require(y <= 53460 and far_direct(y) <= -72320, y)
    print("Far d, a, y cap, two gaps (ppm)", rows)
    g1, g2 = far_low(380000, 330050, 113000)
    require(g1 >= 620 and g2 >= 120000, "two witnesses", g1, g2)
    require(far_direct(60000) <= -20000)
    lo, hi = 53069, 53071
    require(371240 < 7*lo <= 7*hi <= 380000)
    require(50000 < lo < hi < 60000 and 7*hi-271100 < 2*lo <= 2*hi < 113000)
    require(8*hi < 498000 < 10*lo)
    # Three free columns. All affine inequalities are tested at the
    # endpoints, including the switch from the full-modulus choice.
    for d in (371240, 375000, 385645, 397800):
        a, b = 4*d-1385090, 1413930-3*d
        require(b-a >= 14420 and d-a >= 191690)
        rc = 4*d-1542680+100
        if d <= 385645:
            require(d <= b+128750-100 and rc <= 0)
        if d >= 385645:
            gamma = rc+far_beta(d)
            require(gamma <= 48770 and gamma < d-271100)
            require(d-gamma > 336800 > b)
            require(b-100-gamma > 170000)
            require(742500-2*d-99910+b-100 >= 67420 > gamma)
    print("Far direct and triple margins passed")


NEAR_ROWS = (
    (408950, 43900, 326300, 326750),
    (410000, 42600, 325300, 326750),
    (415000, 35800, 320300, 326750),
    (420000, 28800, 315300, 326750),
    (425000, 22400, 310300, 326750),
    (430000, 14200, 305900, 326350),
    (435000, 4500, 309300, 320750),
    (437000, 500, 310600, 318550),
)


def near_triple(d, gap, marker, cutoff):
    sigma = Fraction(3*cutoff-817000, 2)
    require(0 < sigma < d and 5*cutoff < 2*817000 and cutoff+d < 817000)
    require(4*408490-1634000+sigma > 0)
    slacks = (3268000-7*d-3*sigma-gap, 2*(817000-d-sigma-marker),
              1634000-3*d-sigma)
    require(min(slacks) > 0, slacks)
    return slacks


def release_checks():
    for d, gap, marker, cutoff in NEAR_ROWS:
        require(marker < cutoff-30)
        r, diff, z = d-cutoff, 2*d-817000, gap+30
        require(2*(diff+z) < 408500)
        y = r+z
        twice = 2*(diff+z+20)
        tests = ((twice, twice), (95000, 95000),
                 (y, max(Fraction(2*y, 3), min(95000, r+30))))
        cost = []
        for cap, t in tests:
            q = 2*cap+t
            cost.append(2*q-S-t+diff+z+max(183000, S//2-q)
                        + max(183000, t+2*z+diff))
        triple = near_triple(d, gap, marker, cutoff)
        require(max(cost) < -560 and triple[0] >= 525)
        print("Near release d, spectral and triple gaps (ppm)",
              d, str(-max(cost)), str(min(triple)))
    for d in (429500, 430000, 435000, 440000, 440200, 440310):
        gap = 704497-Fraction(8*d, 5)
        cutoff = 842000-Fraction(6*d, 5)
        marker = min(cutoff, Fraction(4*d, 5)-37500)-10
        diff = 2*d-817000
        require(gap >= 1 and marker < cutoff-1)
        require(4*d-2*cutoff-817000+4*(1+gap) == 316992)
        require(2*diff+4*(1+gap) == 1183992-Fraction(12*d, 5) < 183000)
        require(2*(diff+1+gap) < 408500)
        require(near_triple(d, gap, marker, cutoff)[0] == 3)
    print("Near three-capacity release passed")


def labelled_partitions(indices):
    if not indices:
        yield ()
        return
    first, *tail = indices
    for rest in labelled_partitions(tail):
        yield ((first,),)+rest
        for i, part in enumerate(rest):
            yield rest[:i]+((first,)+part,)+rest[i+1:]


def interval_mobius(fine, coarse):
    # Partition lattice, NOT the Dirichlet Mobius function.
    counts = [sum(set(part).issubset(block) for part in fine)
              for block in coarse]
    if sum(counts) < len(fine):
        return 0
    return prod((-1)**(k-1)*factorial(k-1) for k in counts)


def obstruction():
    lo, hi = 58340, 58380
    p, q = 58399, 58401
    require(14*(lo+2) < 817000 < 817100 < 14*(hi-2))
    require(5*hi < L < A < 6*lo < 6*hi < B)
    require(5*hi < 347400 < 347600 < 6*lo)
    # A window of relative length N^(-.010) at every subset size.
    require(40*lo > 100*10000 and 817200 < 100*10000)
    require(4*7*p-2*817100+116400 == 117372 > 2*58400+7)
    require(2*817100-2*116400-3*7*p == 175021 < 3*58400-7)
    for k in range(1, 7):
        for inside in range(1, 8):
            if (7-inside)*p >= k*hi:
                continue
            require(inside >= 8-k >= 2)
            e = (7+inside)*p-(14-k)*hi
            j = (7+inside)*p-k*hi
            require(e >= 58551 > q and j >= 175311)
            require(4*inside*p+2*p+e-S+2*(S-817100) >= 8339)
            require(4*j+4*e-(7-inside)*q-4*inside*q >= 175000)
    print("All short sides fail W2 and primes (2); direct (4) requires sigma < .1164")
    for digit, cut in ((5, 525000), (8, 349900), (12, 116400)):
        require(digit*hi+cut < 817000)
    require(2*hi < 116900)
    for word, target in EXPECTED.items():
        if not target:
            continue
        digits = tuple(map(int, word))
        n = len(digits)
        all_parts = list(labelled_partitions(range(n)))
        bottom = tuple((i,) for i in range(n))
        top = (tuple(range(n)),)
        sums = {pi: tuple(sorted((sum(digits[i] for i in block) for block in pi),
                                 reverse=True)) for pi in all_parts}
        rows = {}
        for pi, row in sums.items():
            require(7 not in {sum(v for i, v in enumerate(row) if (mask>>i)&1)
                              for mask in range(1 << len(row))})
            if row in [tuple(map(int, w)) for w, v in EXPECTED.items() if v]:
                rows[pi] = "".join(map(str, row))
        basis = {pi: int(pi == bottom) for pi in rows}
        # Find exact coefficients recursively. If a target is coarsened to
        # another surviving row, the latter must have coefficient zero.
        for pi in sorted(rows, key=len, reverse=True):
            if pi != bottom:
                basis[pi] = -sum(z*interval_mobius(sigma, pi)
                                 for sigma, z in basis.items() if z)
        for sigma, z in basis.items():
            require(z == 1)
            for block in sigma:
                require(len(block) == 1 or (len(block) == 2 and
                        digits[block[0]] == digits[block[1]] <= 2))
            require(all(sum(sums[sigma][:j]) <= cap
                        for j, cap in ((1, 5), (2, 8), (3, 12))))
        coeff = {pi: sum(z*interval_mobius(sigma, pi)
                         for sigma, z in basis.items()) for pi in all_parts}
        require(coeff[bottom] == 1 and coeff[top] == target)
        require(all(not coeff[pi] for pi in rows if pi != bottom))
        # For each free union larger than one admissible basis block,
        # sum the pi coefficients keeping all other blocks fixed.
        fixed = {}
        for pi, c in coeff.items():
            for mask in range(1, 1 << len(pi)):
                comp = tuple(block for j, block in enumerate(pi) if not ((mask>>j)&1))
                size = 14-sum(digits[i] for block in comp for i in block)
                if size >= 6:
                    fixed[comp] = fixed.get(comp, 0)+c
        require(not any(fixed.values()))
        print("Isolated word, basis size, prime coefficient", word, len(basis), coeff[top])


def signed_margins():
    # Seven genuine modulus factors at the upper, bridge-resistant scale.
    lo, hi = 60490, 61800
    require(7*lo == 423430 and 7*hi == 432600 and
            8*hi < 494500 < 10*lo)
    require(9*lo-8*58380 == 77370 > hi)
    require(12*lo+500000-3*817100//2 == 230)
    require(4*7*hi-1634000+74000 == 170400 < 3*lo)
    require(1634000-2*74000-3*7*hi == 188200 > 3*hi)
    require(4*817100-7*7*lo-3*116400 < 0)
    for k in range(1, 7):
        for inside in range(1, 8):
            if (7-inside)*lo >= k*58380:
                continue
            e = (7+inside)*lo-(14-k)*58380
            j = (7+inside)*lo-k*58380
            require(e >= 77370 and inside >= 2)
            require(4*inside*lo+2*lo+e-S+2*(S-817100) > 0)
            require(4*j+4*e-(7-inside)*hi-4*inside*hi > 0)
    # §10. All terms are increasing in d, y and t.
    d, s = 426500, 49000
    left, lower, upper = 304550, 329750, 365450
    require(7*60900 <= d and 5*60900 <= left-50 and
            6*60900 <= upper-50 and 8*60900 <= 487200)
    require(487200+lower-817000 <= -50 and 487200+upper-853000 <= -350)
    require(upper-50-408500 == -43100 and 408490-(upper-50) == 43090)
    for y, t in ((129500, 78000), (78000, 156000)):
        costs = (d+2*y+t//2-725500, 2*d+2*y+t-1225500,
                 d+y-567000, 2*d+y+t//2-1067000)
        require(max(costs) <= -1000)
    require(2773500-6*d-3*s == 67500 and 2*(817000-d-s-304500) == 74000)
    require(1634000-3*d-s == 305500 and LOW-2*365600-s > 36000)
    require(upper-lower == 35700 < s and lower-left > 25000)
    require(LOW-2*upper == 86090 > 86000 and 5*left < 2*LOW)
    require(3*left-LOW < 2*s and 3*upper-LOW < 2*139700)
    require(upper-5*25000 == 240450 < 3*86000)
    require(all(853000-25000*i < (13-i)*86000 for i in range(1, 5)))
    # §11. The three lcm exponents are bounded by 3*eta each.
    eta, sigma = 10, 100
    require(9*eta < sigma < 23750 and 348000-3*eta == 347970)
    for h, x in ((817000, 817000), (871250, S)):
        require(h-347000-x//2-3*eta >= 24220)
        require(h-348000-x//2 >= 23250)
        require(2*h-x-696000-3*eta > 46000)
        require(3*h-2*x > 6*eta and h-x//2 > 370000)
    d = 462000
    require((2773500-6*d-3*sigma, 2*(471000-d-sigma), 1634000-3*d-sigma)
            == (1200, 17800, 247900))
    require(3098750-7*442600-3*sigma == 250)
    print("Bridge, cutoff, two Type I and trilinear margins passed")


def sign_table():
    # All blocks of size <=4 are allowed on nine labels. For eight labels
    # half the size-four blocks are allowed, at most one per j>=4 partition.
    nine = partitions((1,)*9, 4)
    no_four = partitions((1,)*8, 3)
    all_four = partitions((1,)*8, 4)
    eight = [(a+b)//2 for a, b in zip(no_four, all_four)]
    require(nine[4:] == [6930, 6825, 2646, 462, 36, 1])
    require(eight[4:] == [1435, 1015, 266, 28, 1])
    rows = [(nine[4:], 3780), (eight[4:], 1050), ([1], 6)]
    rows += [([140+5*t, 105+t, 21, 1], 120+6*t) for t in range(36)]
    rows += [([55-6*f, 15-f, 1], 90-12*f) for f in range(6)]
    rows += [([10-f, 1], 36-6*f) for f in range(5)]
    for row, value in rows:
        require(sum((-1)**j*factorial(j-1)*m
                    for j, m in enumerate(row, 4)) == value > 0)
    print("Gap sign table passed")


def finite_divisors(limit):
    div = [[] for _ in range(limit+1)]
    mu = [0]*(limit+1)
    for d in range(1, limit+1):
        mu[d] = 1 if d == 1 else -sum(mu[k] for k in div[d])
        for m in range(d, limit+1, d):
            div[m].append(d)
    return div, mu


def root_cutoff():
    # Direct ordered product count with no cofactor equal to 1.
    limit = 50000
    div, mu = finite_divisors(limit)
    tested = 0
    for m in range(2, limit+1):
        if not mu[m]:
            continue
        tested += 1
        primes = [p for p in div[m] if len(div[p]) == 2]
        t = sum(mu[d] for d in div[m] if d*d < m)
        triples = [(a, b, m//a//b) for a in div[m] if 1 < a and a*a < m
                   for b in div[m//a] if 1 < b and b*b < m
                   and 1 < m//a//b and (m//a//b)**2 < m]
        q = len(triples)
        if len(primes) == 1:
            require(t == 1 and q == 0)
            continue
        require(q >= 3*abs(t) and q%6 == 0, m, t, q)
        if primes[-1]**2 > m or len(primes) <= 3:
            require(q+3*t == 0, m, t, q)
        else:
            require(q >= 3*len(primes)*abs(t) and q+3*t >= 18)
            if len(primes) == 4:
                require(q+3*t == 18)
        for p in primes:
            if p*p > m:
                continue
            part = [d for d in div[m//p] if d*d < m < (d*p)**2]
            require(sum(mu[d] for d in part) == t)
            require(all((p, d, m//p//d) in triples for d in part))
    print("Direct root cutoff tests on", tested, "squarefree integers")


def selberg_check():
    # Exact g and h at u=0. Verify both quadratic forms at 0 and at a
    # second, rational test point, including the local triple transform.
    z = 32
    div, mu = finite_divisors(z*z)
    indices = [k for k in range(1, z+1) if mu[k]]
    def local(n, power):
        return prod((1-(1-Fraction(1, p**power))**3
                     for p in div[n] if len(div[p]) == 2), start=Fraction(1))
    def dual(n, power):
        return prod(((1-Fraction(1, p**power))**(-3)-1
                     for p in div[n] if len(div[p]) == 2), start=Fraction(1))
    denom = sum(dual(n, 1) for n in indices)
    y = {n: mu[n]*dual(n, 1)/denom for n in indices}
    lam = {d: sum(mu[k//d]*y[k] for k in indices if k%d == 0)/local(d, 1)
           for d in indices}
    require(lam[1] == 1)
    for power in (1, 2):
        val = sum(lam[d]*lam[e]*local(lcm(d, e), power)
                  for d in indices for e in indices)
        ys = {r: sum(lam[d]*local(d, power) for d in indices if d%r == 0)
              for r in indices}
        require(val == sum(ys[r]**2/dual(r, power) for r in indices))
        if power == 1:
            require(ys == y and val == 1/denom)
        ratio = {r: local(r, power)/local(r, 1) for r in indices}
        for r in indices:
            check = sum(y[k]*prod(ratio[p]-1 for p in div[k//r]
                                   if len(div[p]) == 2)
                        for k in indices if k%r == 0)
            require(ys[r] == ratio[r]*check)
    for q in (1, 2, 6, 15, 30):
        residues = range(1, q+1)
        hit = sum(a*b*c%q == 0 for a in residues for b in residues for c in residues)
        require(Fraction(hit, q**3) == local(q, 1))
    print("Selberg quadratic identities and local triple densities passed")


def labelled_root_checks():
    # On the integer sample n=7 has not yet appeared. Test separately
    # squarefree formal factors with unequal log sizes and odd total.
    rows = ((11, 10, 8, 6, 4, 2, 2), (23, 22, 5, 4, 4, 3, 2),
            (99, 23, 21, 19, 18, 11, 10), (1,)*7, (1,)*9,
            (51, 47, 11, 9, 7, 5, 5, 4, 2),
            (131, 29, 24, 23, 22, 21, 12, 9, 8),
            (23, 22, 11, 11, 9, 7, 6, 4, 2, 2, 2))
    for row in rows:
        n, mass = len(row), sum(row)
        require(mass%2 and 2*max(row) < mass)
        # Enumerate assignments of each atom to the three columns.
        valid = [False]*(1 << n)
        sizes = [0]*(1 << n)
        for mask in range(1, 1 << n):
            w = sum(v for j, v in enumerate(row) if mask & (1 << j))
            valid[mask] = 2*w < mass
            sizes[mask] = bin(mask).count("1")
        t = 1+sum((-1)**sizes[i] for i in range(1, 1 << n) if valid[i])
        assignments = [0]*4
        for a in range(1, 1 << n):
            if not valid[a]:
                continue
            left = (1 << n)-1-a
            b = left
            while b:
                c = left-b
                if valid[b] and valid[c]:
                    factors = (sizes[a], sizes[b], sizes[c])
                    singles = factors.count(1)
                    if singles == 1:
                        assignments[1+max(factors)%2] += 1
                    elif singles == 2:
                        assignments[3] += 1
                    else:
                        assignments[0] += 1
                b = (b-1) & left
        none, plus, minus, both = assignments
        require(not any(v%6 for v in assignments) and both <= 2*plus)
        require(3*n*t == plus-minus-2*both)
        require(sum(assignments) >= 3*n*abs(t) and sum(assignments)+3*t >= 18)
    print("Formal root tests through eleven distinct factors passed")


def odd_layers():
    cases = (  # h, x, s, d, u, y, bridge gap, genuine marker and ordinary primes
        (817000, 817000, 399950, 420000, 326700, 94000, 9500, 322000, 49000, 44000),
        (817000, 817000, 427000, 436000, 348800, 88000, 1500, 344000, 46000, 40000),
        (871250, S, 427000, 384000, 298200, 86000, 1750, 293000, 45800, 40100),
    )
    for h, x, s, d, u, y, gap, m, p, q in cases:
        rho = 2*h-x
        delta = 494500 if x == h else 498000
        lower = Fraction(s*x, S)-(x-h)
        require(lower-u >= 50 and 2*(u+y) >= rho)
        costs = (d+3*y-rho-h//2+S//2, 2*d+4*y-3*rho//2,
                 d+y-(rho+h)//2+S//4, 2*d+2*y-S//4-rho)
        require(max(costs) <= -gap)
        require(m+1 <= u and p+q+2 <= y and rho//2-10 < m+p+q-3 <= m+p+q+3 <= d)
        require(m+3*p+4 < delta < m+p+4*q-6)
        k = 2 if s == 399950 else 3
        require((2*k+1)*s < S*k)
    print("Three signed odd-layer rows and support examples passed")


if __name__ == "__main__":
    analytic()
    positions()
    admissible_patterns()
    coefficients()
    far_checks()
    release_checks()
    obstruction()
    signed_margins()
    sign_table()
    root_cutoff()
    selberg_check()
    labelled_root_checks()
    odd_layers()
