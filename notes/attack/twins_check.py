"""Finite checks for twins.md, using integer millionths and rational bounds."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random


D = 494500
H = 817000
SHIFT = 816700
RMAX = 104000


def constants():
    d = Q(".4945")
    p = Q(".346")
    h = Q(".817")
    cap = Q(".104")
    h1 = Q(".8167")
    total = 2*d-h1
    assert total == Q(".1723")
    assert h1-p == Q(".4707")
    assert h1-2*p == Q(".1247")
    z_hi = p+d-h1
    assert z_hi == Q(".0238")
    assert h1-2*p-z_hi == Q(".1009")
    assert cap-z_hi == Q(".0802")
    upper = total-3*(cap-z_hi)/4
    assert upper == Q(".11215")
    assert 3*h/4-Q(".5")-upper == Q(".0006")
    assert 5*total/8 == Q(".1076875")
    assert 3*total/5 == Q(".10338") < cap
    assert total-cap == Q(".0683")
    assert 2*cap-total == Q(".0357")
    z_repair = total-3*cap/2
    assert z_repair == Q(".0163") < 2*cap-total
    assert cap-z_repair == Q(".0877")
    assert total-3*(cap-z_repair)/4 == Q(".106525")
    assert h1+Q(".00002")-h == Q("-.00028")
    assert 3*d-2*h+Q(".00004") == Q("-.15046")
    assert 3*d/2+2*upper == Q(".96605")


def prefix(digits, mark):
    """True means the weaker hereditary prefix condition (2)."""
    before = mark
    for x in digits:
        before += x
        if before+x > D:
            return False
    return True


def physical(digits, mark):
    before = mark
    for j, x in enumerate(digits, 1):
        before += x
        if j % 2 == int(bool(mark)) and before+2*x >= D:
            return False
    return True


def assign(digits, mark):
    """Track positions so that equal exponents still mean different primes."""
    assert 0 <= mark <= 346000 and max(digits, default=0) <= 95000
    assert all(x >= y for x, y in zip(digits, digits[1:]))
    assert prefix(digits, mark)
    ids = tuple(range(len(digits)))
    k = mark+sum(digits)
    target, tau, gap = 2*k-SHIFT, SHIFT-k, D-k

    def weight(indices):
        return sum(digits[i] for i in indices)

    def up_to(indices, cap):
        assert cap >= 0
        accept, reject = [], []
        for i in indices:
            if digits[i] <= cap:
                accept.append(i)
                cap -= digits[i]
            else:
                reject.append(i)
        return tuple(accept), tuple(reject)

    def at_least(indices, threshold):
        assert 0 <= threshold <= weight(indices)
        reject, accept = up_to(indices, weight(indices)-threshold)
        assert threshold <= weight(accept) <= threshold+gap
        return accept, reject

    if target <= 0:
        r, b, c = (), (), ()
        branch = "zero"
    elif mark >= tau:
        c, rem = at_least(ids, mark-tau)
        r, _ = up_to(rem, RMAX)
        b = tuple(i for i in ids if i not in r)
        assert weight(c) <= 23800 and weight(r) >= 80200-gap
        branch = "large"
    else:
        accepted, rejected = up_to(ids, tau-mark)
        assert target <= weight(rejected) <= target+gap
        boxes = [[], []]
        for i in rejected:
            side = int(weight(boxes[0]) > weight(boxes[1]))
            boxes[side].append(i)
        if weight(boxes[1]) > weight(boxes[0]):
            boxes.reverse()
        if weight(boxes[0]) <= RMAX:
            r, b, c = tuple(boxes[0]), tuple(boxes[1]), ()
            branch = "balanced"
        else:
            assert len(boxes[0]) == 2
            x, y = boxes[0]
            other = tuple(i for i in boxes[1] if i < y)
            assert weight(other) >= digits[x]
            assert digits[x] < 68300-gap and digits[y] > 35700+gap
            tail = tuple(i for i in ids if i > y)
            assert weight(tail) > 35700
            free = (x,) + other + tail
            z0 = target-weight(free)
            external = mark+weight(i for i in accepted if i < y)+digits[y]
            assert external == k-weight(free)
            assert external-tau == z0 and 0 < z0 < 16300-gap
            c, rem = at_least(tail, z0)
            assert weight(c) <= 16300
            r = (x,) + up_to(rem, RMAX-digits[x])[0]
            b = tuple(i for i in free if i not in r)
            assert weight(r) >= 87700-gap
            branch = "repaired"
    assert not set(r).intersection(b)
    assert set(c).issubset(b)
    assert all(len(lst) == len(set(lst)) for lst in (r, b, c))
    r0, beta, gamma = map(weight, (r, b, c))
    assert r0 <= RMAX
    assert r0+beta+gamma >= target
    assert r0+4*(beta+gamma) <= 4*112150
    # Projection only decreases individual blocks, so take all maxima.
    alpha = k-r0-beta+20
    rho = k-r0-gamma
    sigma = rho+gamma
    eta = alpha+beta+sigma-H+r0
    assert alpha+rho <= H-r0-280
    assert 2*eta-sigma <= -150460 and sigma < 500000
    assert 3*(sigma+gamma)+4*beta <= 2*(966050-2*r0)
    return branch, r0, beta, gamma


def fixed_cases():
    large = ((13450,)*10, 345500)
    repair = ((72000, 54000, 54000, 54000)+(2850,)*20, 200000)
    assert all(physical(*case) for case in (large, repair))
    assert assign(*large) == ("large", 94150, 40350, 13450)
    assert assign(*repair) == ("repaired", 102450, 62550, 2850)
    print("physical examples:", assign(*large), assign(*repair))


def grid():
    counts, exact = Counter(), Counter()
    alphabet = (95000, 76000, 56000, 53000, 38000, 21000, 11000, 3000)
    marks = (0, 95000, 175000, 216000, 260000, 302000, 322200,
             322500, 331000, 339500, 345500, 346000)
    for n in range(10):
        for digits in combinations_with_replacement(alphabet, n):
            for mark in marks:
                if not prefix(digits, mark):
                    continue
                name = assign(digits, mark)[0]
                counts[name] += 1
                if physical(digits, mark):
                    exact[name] += 1
    print("grid by branch:", dict(counts), "physical subset:", dict(exact))


def targeted():
    # Probe the small region in which a second pass really is needed.
    rng = Random(20261215)
    counts, exact = Counter(), Counter()
    for _ in range(40000):
        mark = rng.randrange(180000, 231000)
        first = rng.randrange(58000, 93000)
        mid = tuple(sorted((rng.randrange(48000, 60000) for _ in range(3)),
                           reverse=True))
        size = rng.randrange(12, 65)
        rest = rng.randrange(484000, D)-mark-first-sum(mid)
        unit, carry = divmod(rest, size)
        if unit <= 0:
            continue
        digits = (first,)+mid+(unit+1,)*carry+(unit,)*(size-carry)
        if first < mid[0] or not prefix(digits, mark):
            continue
        name = assign(digits, mark)[0]
        counts[name] += 1
        if physical(digits, mark):
            exact[name] += 1
    assert counts["repaired"] > 0 and exact["repaired"] > 0
    print("targeted by branch:", dict(counts), "physical subset:", dict(exact))


if __name__ == "__main__":
    constants()
    fixed_cases()
    grid()
    targeted()
