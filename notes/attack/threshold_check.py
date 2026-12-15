"""Exact budgets for threshold.md. No external dependencies; Python 3.9+."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from collections import Counter
from random import Random


def margins():
    # Affine bounds in eps,w: check the vertices of the enclosing rectangle.
    for eps in (F(0), F(".000001")):
        for w in (F(0), F(".0063")):
            cap = F(".1004")+10*eps
            t = F(".172")+eps-2*w
            u = F(".11275")-eps
            lower = F(4, 3)*(t+w-u)
            d0 = cap-lower
            z = F(".0235")+eps
            assert d0 == F(".0214")+F(22, 3)*eps+F(4, 3)*w
            assert F(".172")+eps-F(3, 2)*cap == F(".0214")-14*eps
            assert 2*cap-(t+w) == F(".0288")+19*eps+w
            assert cap-w-(F(".0214")-14*eps) >= lower
            assert 5*(t+w)/8 < u
            assert d0-w >= F(".0214")
            assert F(".172")+eps-(d0-w) <= F(".1506")
            emax = t+w-cap+d0-2*(d0-w)
            emin = t-lower-2*z
            assert emax == F(".0502")-F(49, 3)*eps-w/3
            assert emin == F(".046")-F(11, 3)*eps-F(2, 3)*w
            assert emin > F(".0417") and emax < 3*d0
            assert 2*emin > lower and 4*d0 > lower
            assert 2*d0-w > z
            assert cap/2+3*d0/2 >= F(".0823") > lower
            assert cap-F(".0502")-emax/2 > z
            assert lower+cap/4 < u
    print("linear margin checks passed")


def obstruction():
    for n in (100, 200, 1000, 10000, 1000000):
        for sign in (-1, 1):
            delta = F(".1004")/(n-2*sign)
            a = F(".0502")+sign*delta
            p = F(".4945")-3*a-delta
            k = p+2*a+n*delta/2
            assert n*delta/2 == a
            assert F(".095") < p < F(".346")
            assert k == F(".4945")-delta
            assert p+3*a < F(".4945")
            assert k+delta/2 < F(".4945") < k+3*delta/2
            low = F(4, 3)*(2*k-F(".817")-F(".11275"))
            assert low > a and 2*a+low/4 > F(".11275")
            high = 5*a-(2*k-F(".817"))
            if sign == -1:
                assert high == F(".079")-3*delta < low
                assert 2*a > F(".095")
            else:
                assert high == F(".079")+7*delta
                assert 2*a > F(".1004")
                assert low+F(8, 3)*4*delta > high-4*delta
    print("obstruction families: 10 exact rational cases")


def shifted():
    for inc in (F(0), F(".00002")):
        a = F(".172")+inc
        l = F(4, 3)*(a-F(".11275"))
        q = (a+l)/5
        zstar = 2*q-l
        assert 2*q == F(".1004")+F(14, 15)*inc
        assert zstar == F(".0214")-F(2, 5)*inc
        for eps in (F(0), F(".000001")):
            cap = 2*q+10*eps
            assert cap < F(".10043")
            for w in (F(0), F(".006384")):
                t = a+eps-2*w
                lower = l+F(8, 3)*eps-F(4, 3)*w
                d = cap-lower
                z = F(".0235")+inc+eps
                assert 5*(t+w)/8 < F(".11275")-eps
                assert cap-w-(zstar-14*eps) >= lower
                assert t-lower-2*z > F(".0416")
                assert 2*F(".0416") > lower and 4*d > lower
                assert 2*d-w > z
                assert q+3*zstar/2 > lower and q/2 > z
                assert lower+cap/4 < F(".11275")-eps
    print("shifted inequalities checked")


# Millionths, eps=one unit. All positions are distinguished.
D, H, EPS = 494500, 817000, 1
R, U = 100400+10*EPS, 112750-EPS


def valid(xs, p, strict=False):
    k = p+sum(xs)
    w = D-k
    if w < 0:
        return False
    before = p
    for j, x in enumerate(xs, 1):
        before += x
        if before+x > D or (p and p+3*x > D):
            return False
        if strict and j % 2 == int(bool(p)) and before+2*x >= D:
            return False
        if p and x > w and j % 2 and before+2*x > D:
            return False
    return True


def choose(xs, p):
    k = p+sum(xs)
    assert valid(xs, p)
    assert all(x >= y for x, y in zip(xs, xs[1:]))
    ids = tuple(range(len(xs)))
    B, w = k-p, D-k
    tau = H-EPS-k
    T = k-tau
    L3 = 4*(T+w-U)

    def total(indices):
        return sum(xs[i] for i in indices)

    def pack(indices, cap):
        assert cap >= 0
        take, leave = [], []
        for i in indices:
            if xs[i] <= cap:
                take.append(i)
                cap -= xs[i]
            else:
                leave.append(i)
        return tuple(take), tuple(leave)

    def above(indices, need):
        rem, result = pack(indices, total(indices)-need)
        assert need <= total(result) <= need+w
        return result, rem

    if T <= 0:
        shared, first, second = (), (), ()
        tag = "empty"
    elif p < tau:
        _, rej = pack(ids, tau-p)
        boxes = [[], []]
        for i in rej:
            side = int(total(boxes[0]) > total(boxes[1]))
            boxes[side].append(i)
        if total(boxes[0]) < total(boxes[1]):
            boxes.reverse()
        if total(boxes[0]) <= R:
            shared, first, second = tuple(boxes[0]), tuple(boxes[1]), ()
            tag = "low"
        else:
            y = boxes[0][-1]
            prev = tuple(boxes[0][:-1])
            other = tuple(i for i in boxes[1] if i < y)
            tail = ids[y+1:]
            free = prev+other+tail
            assert total(prev) <= total(other)
            assert 0 < T-total(free) <= 21400-14*EPS-w
            second, rem = above(tail, T-total(free))
            shared = prev+pack(rem, R-total(prev))[0]
            first = tuple(i for i in free if i not in shared)
            assert 3*total(shared) >= L3
            tag = "low repair"
    else:
        second, rem = above(ids, T-B)
        shared, missed = pack(rem, R)
        first = tuple(i for i in ids if i not in shared)
        tag = "high"
        r = total(shared)
        if 3*r < L3:
            assert w <= 6300-19*EPS
            assert len(missed) == 2 and missed == (2, 3)
            assert xs[0] < 50200 and 41700 < total(missed) < 50200
            assert xs[1] > T-B
            shared = (0, 2, 3)
            r = total(shared)
            assert 3*r > L3 and r <= R
            second = (1,)
            add = max(0, T-r-2*xs[1])
            first = second+above(ids[4:], add)[0]
            tag = "high repair"
    assert set(second).issubset(first)
    assert not set(shared).intersection(first)
    assert all(len(s) == len(set(s)) for s in (shared, first, second))
    r, b, c = map(total, (shared, first, second))
    assert r <= R
    assert r+b+c >= T
    assert r+4*(b+c) <= 4*U
    return tag, r, b, c


def finite():
    repair_low = ((72000, 54000, 54000, 54000)+(2850,)*20, 200000)
    repair_high = ((38900, 38900, 23490, 23490)+(234,)*100, 345990)
    assert all(valid(*case, strict=True) for case in (repair_low, repair_high))
    assert choose(*repair_low)[0] == "low repair"
    assert choose(*repair_high)[0] == "high repair"
    print("two physical repairs:", choose(*repair_low), choose(*repair_high))
    count = Counter()
    for length in range(10):
        grid = (95000, 73000, 54000, 51000, 39000, 23000, 11000, 3000)
        for xs in combinations_with_replacement(grid, length):
            for p in (0, 95000, 175000, 207000, 268000, 322000,
                      331000, 340000, 345000, 346000):
                if valid(xs, p):
                    count[choose(xs, p)[0]] += 1
    print("grid:", dict(count))
    rng = Random(123)
    targeted = Counter()
    for _ in range(10000):
        p = rng.randrange(344000, 346001)
        vals = sorted([rng.randrange(38000, 40500) for _ in range(2)]
                      + [rng.randrange(22000, 24000) for _ in range(2)], reverse=True)
        n = rng.randrange(50, 150)
        unit, extra = divmod(rng.randrange(493500, 494500)-p-sum(vals), n)
        xs = tuple(vals)+(unit+1,)*extra+(unit,)*(n-extra)
        if valid(xs, p, strict=True):
            targeted[choose(xs, p)[0]] += 1
    assert targeted["high repair"] > 0
    print("targeted physical:", dict(targeted))


if __name__ == "__main__":
    margins()
    obstruction()
    shifted()
    finite()
