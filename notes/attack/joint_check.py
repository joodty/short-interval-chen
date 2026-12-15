"""Finite checks for joint.md. Only the Python standard library is needed."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt, prod


def check(ok):
    if not ok:
        raise ArithmeticError("joint check failed")


def geometry(n, h_low, h_high, x_low, x_high, delta, lam, rho):
    # All exponents here are rational. The harmless O(1/log N) terms
    # for R comparable with H in the near case are absorbed by strict gaps.
    near = n == 16
    a = F(1, n)
    err = F(1, 10000)
    sep = F(1, 10**9)
    avg = F(2**n - 1, n)
    centers = [a + sep * (2**i - avg) for i in range(n)]
    check(sum(centers) == 1)
    check(max(abs(y-a) for y in centers) + F(1, 10**11) < err)
    check((n-1) * F(1, 10**13) < F(1, 10**11))
    # Every subset sum of the centers is distinct, even across sizes.
    sums = [F(0)]
    for y in centers:
        sums += [z+y for z in sums]
    sums.sort()
    check(len(sums) == 2**n)
    check(min(v-u for u,v in zip(sums, sums[1:])) >= sep)
    check(2*((n-1)*F(1, 10**13)+F(1, 10**11)) < sep / 10)

    loss = F(0) if near else 1 - h_low/x_high
    check(lam - loss >= F(".00125"))
    check(loss < F(".14"))
    check(6*(a-err) > F(".36"))
    check(a-err > F(".05"))
    # G-M Corollaries 1.3 and 1.4, and Shiu with kappa = 1/10.
    check(1 - lam/(2*(a-err)) > (F(".088") if n == 14 else F(".15")))
    check(1 - lam < F(".99"))
    check(1 - lam/((2 if near else 5)*(a-err)) > F(".60"))
    if not near:
        check(4*(a+err) < F(".31") < 1-loss)

    max_j = (n-1)//2
    heads = [1 - 2*j*(a+err) - err for j in range(1, max_j+1)]
    check(min(heads) > 0)
    check(heads[0] < 1-loss-F(".001"))
    check(heads[0] > (F(".874") if near else F(".845")))
    spectral = 1 - F(".347")/h_high if near else (h_high-F(".347"))/x_low
    check(spectral < heads[2])
    check(2*(a+err) < (F(".126") if near else F(".155")))
    for r in (3, 5, 6):
        def head(j):
            return 1-r*j*(a+err)-err
        check(spectral < head(2 if r == 3 else 1))
        if n == 14 and r == 6:
            check(head(2) > F(".141") > F(".096")/x_low)
        elif n != 13 or r != 6:
            check(1 - (F(".338") if near else F(".427"))/x_high < head(1))
        for k in range(1, r+1):
            z = sum((-1)**(i-1)*comb(r,i)*i**(k-1) for i in range(1,r+1))
            check(z == int(k == 1))
    # More generally, one free factor suffices even if all others are labelled.
    check(1 - (F(".126") if near else F(".155")) < heads[0])
    check((F(".338") if near else F(".427")) / x_high > 2*(a+err)+err)
    check((F(".338") if near else F(".427")) / x_high > 1 - heads[0])

    margin = 1-2*delta-rho
    pnt = h_low-delta-rho - F(".6")*(1-delta-rho)
    check(margin >= F(".001") and pnt > F(".015"))
    print("atoms", n, "heads", [round(float(v), 7) for v in heads],
          "sampling gaps", float(margin), float(pnt))


def partition_polynomials():
    # Distinguish the block containing the first element, then recurse.
    rows = [[1]]
    for r in range(1, 17):
        a = [0]*(r+1)
        for i in range(1, r+1):
            b = comb(r-1, i-1)*(-1)**(i-1)*factorial(i-1)
            for j, y in enumerate(rows[r-i]):
                a[j+1] += b*y
        rows.append(a)
        for z in range(r+1):
            check(sum(v*z**j for j,v in enumerate(a)) == prod(z-i for i in range(r)))
        check((-1)**r * 6*a[1] == -6*factorial(r-1))


def partitions(n):
    """Canonical set partitions of bit mask 2**n-1."""
    if not n:
        yield ()
        return
    x = 1 << (n-1)
    for p in partitions(n-1):
        yield p + (x,)
        for i, b in enumerate(p):
            yield p[:i] + (b | x,) + p[i+1:]


def grouped_cancellation(n=7):
    # Retain the complete list of labelled blocks, not just their union.
    # Each remaining block is placed in one of TWO ordered free variables.
    totals = defaultdict(int)
    for pi in partitions(n):
        z = (-1)**n * (8-2**len(pi))
        for block in pi:
            k = bin(block).count("1")
            z *= (-1)**(k-1)*factorial(k-1)
        if len(pi) == 3:
            check(z == 0)
        if len(pi) == 1:
            check(z == -6*factorial(n-1))
        for colors in product(range(3), repeat=len(pi)):
            head = tuple(b for b,c in zip(pi, colors) if c == 0)
            u = sum(b for b,c in zip(pi, colors) if c == 1)
            v = sum(b for b,c in zip(pi, colors) if c == 2)
            totals[head,u,v] += z
    tested = 0
    for (_,u,v), w in totals.items():
        if max(bin(u).count("1"), bin(v).count("1")) >= 3:
            check(w == 0)
            tested += 1
    check(tested > 0)
    print("grouped exact cancellations", tested)


def recovery():
    # Finite toy instance independent of the asymptotic results on primes.
    N, left, R, D = 200000, 30000, 140000, 79
    prime = bytearray([1])*(N+1)
    prime[0] = prime[1] = 0
    for i in range(2, isqrt(N)+1):
        if prime[i]:
            for j in range(i*i, N+1, i):
                prime[j] = 0
    odds = list(range(1, D+1, 2))
    a = {s: s*s % 17 - 8 for s in odds}
    field = [0]*(R+1)
    for s in odds:
        for m in range(N % s, R+1, s):
            field[m] += a[s]
    for t in (2, 4):
        recovered = {}
        for s in odds:
            pts = [N-t*s*p for p in range((N-R+t*s-1)//(t*s), (N-left-1)//(t*s)+1)
                   if prime[p]]
            check(pts and max(pts) < N-t*s*D)
            check(all(left < m <= R and m % 2 == 0 and field[m] == field[pts[0]]
                      for m in pts))
            recovered[s] = field[pts[0]] - sum(y for d,y in recovered.items() if s%d == 0)
        check(recovered == a)
    print("recovered", len(a), "odd coefficients for both thinning factors")


def check_frequency_budget():
    # Approximation of sharp m, common frequency, Fourier cube,
    # endpoint smoothing in the prime measure, and height of the zero sum.
    window_loss, transition, common, cube, smooth, height = map(
        F, (".12875", ".1292", ".1296", ".130", ".132", ".135"))
    weight = F(".409")
    check(window_loss < transition < common < cube < smooth < height)
    check(transition-window_loss > F(".0002"))
    check(cube < weight/2 and 3*height < weight)
    check(weight < 1-F(".59"))
    check(F(".338")/F(".818") > 1-F(".59"))
    check(F(".427") > 1-F(".59"))
    # Uniform inequalities use n=3*r*J; include a range of small examples.
    for n in (6, 9, 18, 27, 72, 300):
        kappa = F(1, 2**(2*n) * 10000 * n)
        u = kappa / 100
        deviation = kappa * 2**n
        check(2*n*(deviation+u) < F(1,n)-kappa)
        check(F(1,3)+n*deviation < weight)
        check(F(1,n)-deviation-u > F(1,2*n))
        sigma = F(1, 10000*n)
        eta = (sigma/10)**2
        epsilon = sigma*eta/10
        check(25*eta == sigma**2/4)
        check(8*sigma*eta/4 > epsilon)
        check(weight - 3*height - 8*sigma*(2*n-1) > F(".002"))
        check(cube + epsilon*(2*n-1) < min(smooth, weight/2))


def check_correction():
    """Small exact-integer simulation of the simultaneous correction.

    Four independent coordinates, all singleton conditions, and all
    two-or-more-coordinate constraints. This includes disjoint pairs,
    overlapping pairs and strict subsets. The frequency cube is [-2,2]^d,
    and cluster diameter and singleton cutoff are both 1. Each marginal
    has Fourier moments (10^-5)*(i+1)*(|k|+1) for 1 <= |k| <= 4.
    The corresponding degree-four cosine density is strictly positive.
    Keep a common integer denominator at each iteration.
    """
    from itertools import combinations

    base = 100000
    limit = 4
    steps = 6
    modes = range(-2, 3)
    solutions = {(): {(): 1}}
    denom = {(): 1}

    def moment(axis, delta):
        return base if delta == 0 else (axis+1)*(abs(delta)+1)

    for n in range(1, limit+1):
        for labels in combinations(range(limit), n):
            constraints = []
            for length in range(1, n+1):
                for subset in combinations(range(n), length):
                    rest = tuple(i for i in range(n) if i not in subset)
                    rem = tuple(labels[i] for i in rest)
                    allowed = [k for k in product(modes, repeat=length)
                               if (length == 1 and abs(k[0]) <= 1) or
                               (length > 1 and any(k) and max(k)-min(k) <= 1)]
                    for k in allowed:
                        factors = [(h, prod(moment(labels[i], k[z]-h[z])
                                            for z,i in enumerate(subset)))
                                   for h in product(modes, repeat=length)]
                        constraints.append((subset, rest, rem, k, factors))

            w, den = {(0,)*n: denom[labels[1:]]}, denom[labels[1:]]
            for step in range(steps+1):
                correction = {}
                total = 0
                den_next = den * base**n
                for subset, rest, rem, k, factors in constraints:
                    # Integrate over subset, retaining every complementary mode.
                    accum = defaultdict(int)
                    lookup = dict(factors)
                    for h, coeff in w.items():
                        hs = tuple(h[i] for i in subset)
                        hc = tuple(h[i] for i in rest)
                        accum[hc] += coeff * lookup[hs] * base**len(rest)
                    if not any(k):
                        check(den_next % denom[rem] == 0)
                        for hc, coeff in solutions[rem].items():
                            accum[hc] -= coeff * (den_next // denom[rem])
                    for hc, err in accum.items():
                        idx = [0]*n
                        for i, v in zip(subset, k):
                            idx[i] = v
                        for i, v in zip(rest, hc):
                            idx[i] = v
                        correction.setdefault(tuple(idx), err)
                        total += abs(err)
                if not step:
                    check(0 < total < den_next//10)
                if step == steps:
                    check(total * 10**13 < den_next)
                    check(sum(abs(c) for h,c in w.items() if any(h)) * 100 < den)
                    if n == limit:
                        print("projection residual", float(F(total, den_next)))
                    break
                w = {h: c*base**n for h,c in w.items()}
                for h, err in correction.items():
                    w[h] = w.get(h,0) - err
                w = {h:c for h,c in w.items() if c}
                den = den_next
            solutions[labels], denom[labels] = w, den


if __name__ == "__main__":
    geometry(16, *map(F, (".817", ".818", ".817", ".818", ".4945", ".020", ".010")))
    geometry(13, *map(F, (".87125", ".8715", ".9995", "1", ".498", ".130", ".003")))
    geometry(14, *map(F, (".87125", ".8715", ".9995", "1", ".498", ".130", ".003")))
    partition_polynomials()
    grouped_cancellation()
    recovery()
    check_frequency_budget()
    check_correction()
