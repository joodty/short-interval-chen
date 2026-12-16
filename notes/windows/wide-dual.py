"""Finite sieve budget, 68 bins. Run python -B wide-dual.py with assertions on.

Requires classical.py and wide-witness.py. All certificate comparisons use integers.
"""
from array import array
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod
from pathlib import Path
import runpy

import classical as C


if not __debug__:
    raise RuntimeError("Certificate checks need assertions")

W, M, R, A = C.W, C.M, 68, 4
assert (R, A) == (C.R, C.A)


@lru_cache(None)
def lower_poly(k, J):
    # Lower bound for 1/(k+1-w), retaining powers 0 to J and no tail.
    b = [(k+1)**(J-j) for j in range(J+1)]
    m = [b[j] * factorial(j) for j in range(J+1)]
    n = [-factorial(j) * sum(comb(l, j)*b[l] for l in range(j, J+1)) for j in range(J+1)]
    return (m, n), (k+1)**(J+1)


@lru_cache(4096)
def cell_poly(p, J):
    if not p:
        return [[1]], 1
    P, den = cell_poly(p[:-1], J)
    last, v = lower_poly(p[-1], J)
    coeff = [[0]*(len(p)*J+1) for _ in range(len(p)+1)]
    for i, row in enumerate(P):
        for r, col in enumerate(last):
            for j, x in enumerate(row):
                for k, y in enumerate(col):
                    coeff[i+r][j+k] += x*y
    return coeff, den*v


def cap(p, t):
    m = len(p)
    if m <= 5:
        J = 6 if m == 3 else 3
        coeff, den = cell_poly(p, J)
        ker, f = C.mass_vector(m, t, J)
        a = R * sum(sum(x*y for x, y in zip(r, k)) for r, k in zip(coeff, ker))
        b = den * f * C.mult(p)
    else:
        # Jensen at the centroid of the slice.
        vol = sum((-1)**j * comb(m, j) * (t-j)**(m-1) for j in range(t))
        a = R * vol * m**m
        b = factorial(m-1) * prod(k*m+t for k in p) * C.mult(p)
    assert a > 0
    return (4*925*a*W)//(425*b)


# At D=.4625 we have 68D=31.45.
TAGS = [()] + [p for k in range(4, 31) for p in C.parts(k) if sum(p)+len(p) <= 31]
INDEX = {p: j for j, p in enumerate(TAGS)}
assert len(TAGS) == len(INDEX) == 516


def rows():
    for t in range(1, 17):
        for p in C.parts(R-t):
            if not 3 <= len(p) <= 16 or len(p) <= t:
                continue
            w = cap(p, t)
            if w < 1000000:
                continue
            # Select labelled subsets with multiplicities. TAGS is closed under deletion.
            a = [(0, 1)]
            for b, r in Counter(p).items():
                for j in range(len(a)):
                    key, v = a[j]
                    u = TAGS[key]
                    for n in range(1, r+1):
                        pt = u + (b,)*n
                        if pt not in INDEX:
                            break
                        a.append((INDEX[pt], v*comb(r, n)))
            yield w, a


def direct(H, ns=120000, nb=448):
    # Upper bound on reward per positive weight, lower bound on cost per negative.
    D = H//2
    size = C.up(D*R, A*M)*ns+2
    lo, hi = array('Q', [0])*size, array('Q', [0])*size
    ul, uh = array('Q', [4*W])*size, array('Q', [4*W])*size
    for i in range(2*ns+1, size):
        j = i-ns
        lo[i] = lo[i-1] + ul[j-1]//j
        hi[i] = hi[i-1] + C.up(uh[j], j-1)
        if i > 3*ns:
            ul[i] = ul[i-1] + lo[j-1]//j
            uh[i] = uh[i-1] + C.up(hi[j], j-1)

    @lru_cache(None)
    def mass(k, upper):
        return [C.logmass(i, upper) for i in range(k*nb, (k+1)*nb)]

    @lru_cache(100)
    def values(p, upper):
        return C.conv(values(p[:-1], upper), mass(p[-1], upper)) if p else [1]

    pp, nn = [], []
    for p in TAGS:
        m = len(p)
        if (sum(p)+m)*M >= D*R:
            pp.append(0)
            nn.append(None)
            continue
        a = b = 0
        den = C.mult(p)*W**m
        st = D*R*nb-M*sum(p)*nb
        # Positive singletons are outside this model.
        if m != 1 and st > 2*A*M*nb:
            for j, v in enumerate(values(p, True)):
                dh = st-j*M
                dl = dh-M*m
                g = C.up(ns*dh, A*M*nb)
                a += C.up(M*v*hi[g]*R*nb, dl*den)
        if m:
            for j, v in enumerate(values(p, False)):
                dh = st-j*M
                dl = dh-M*m
                g = ns*dl//(A*M*nb)
                b += M*v*ul[g]*R*nb//(dh*den)
        pp.append(a)
        nn.append(b)
    return pp, nn


def verify():
    audit = runpy.run_path(str(Path(__file__).with_name("wide-witness.py")))
    bits, partial = audit['bits'], audit['partial']
    prices = [0]*len(TAGS)
    count = 0
    for j, (w, a) in enumerate(rows()):
        sel = (bits >> j) & 1
        assert not (sel and j in partial)
        y = w if sel else partial.get(j, 0)
        assert type(y) == int and 0 <= y <= w
        for k, v in a:
            prices[k] += v*y
        count += 1
    assert not bits >> count and all(0 <= j < count for j in partial)
    print("rows", count, "sum", prices[0], "tags", len(TAGS), flush=True)
    for H in (925000, 900000):
        P, L = direct(H)
        main = P[0]-prices[0]
        loss = sum(max(0, p-s, s-b)
                   for p, b, s in zip(P[1:], L[1:], prices[1:]) if b is not None)
        print("H", H, "empty", main, "box allowance", loss,
              "upper", main+loss, "scaled", (main+loss)/W, flush=True)
        assert main+loss < -54*W//1000


if __name__ == "__main__":
    verify()
