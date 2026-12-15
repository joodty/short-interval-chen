"""Exact exponent checks and finite support tests for nearshift.md."""

from fractions import Fraction as F
from itertools import combinations_with_replacement


def endpoint_tests():
    h = F(".817")
    for level, tau, maximum, shared in (
        (F(".4945"), F(".3224"), F(".3461"), F(".114733334")),
        (F(".477"), F(".3399"), F(".3399"), F(".095")),
    ):
        rejected = level-tau
        assert max(F(".095"), 2*rejected/3) <= shared < F(".117")
        assert 5*rejected/8 <= F(".1075625") < 3*h/4-F(".5")
        assert level < F(".5")
        assert 1-F(3, 2)*(level+rejected/2) >= F(".129175")
        assert 4*level-3*h+maximum+F(".00003") <= F("-.12687")
    assert F(181, 600) < F(".3399")
    assert h-F(".8169")-F(".00001") == F(".00009")
    print("endpoint inequalities: both rows")


# All finite grid exponents below are integers in millionths.
def is_supported(level, mark, descending):
    total = mark
    for pos, q in enumerate(descending, start=1):
        total += q
        if pos % 2 == int(bool(mark)) and total+2*q >= level:
            return False
    return True


def pack(level, mark, descending):
    k = mark+sum(descending)
    tau = min(346100, 816900-k) if level == 494500 else 339900
    assert mark <= tau
    d = mark
    boxes = [[], []]
    big = []
    for p in descending:
        if d+p <= tau:
            d += p
            big.append(p)
        else:
            side = int(sum(boxes[0]) > sum(boxes[1]))
            boxes[side].append(p)
    if sum(boxes[0]) < sum(boxes[1]):
        boxes.reverse()
    r, c = map(sum, boxes)
    assert r+c+d == k
    assert k-tau <= r+c <= level-tau
    assert 2*r >= r+c and (r <= 95000 or 3*r <= 2*(r+c))
    assert 8*c+2*r <= 5*(r+c)
    assert r < 117000
    if mark:
        big.append(mark)
    return k, r, boxes[1], big


def subsums(items):
    result = {0}
    for p in items:
        result.update([x+p for x in result])
    return result


def grid_tests():
    count = cases = 0
    grid = (95000, 75000, 60000, 45000, 30000, 15000, 10000)
    for level in (477000, 494500):
        marks = [0, 95000, 177000, 266000, 301666]
        if level == 494500:
            marks += [322400, 333000, 346000]
        for length in range(8):
            for seq in combinations_with_replacement(grid, length):
                for mark in marks:
                    if not is_supported(level, mark, seq):
                        continue
                    k = mark+sum(seq)
                    if k+mark > 816900:
                        continue
                    k, r, short, big = pack(level, mark, seq)
                    count += 1
                    for gamma in subsums(short):
                        for long_exp in subsums(big):
                            sigma = gamma+long_exp
                            # alpha as large as possible, R=r, h=.817.
                            eta = (k-r+10)+sigma-(817000-r)
                            assert gamma-eta >= 90
                            assert 4*gamma+r <= 4*112750-1
                            assert sigma < 500000
                            assert 3*(gamma+sigma) < 2*(1000000-r)
                            assert 3*eta-sigma <= -126870
                            cases += 1
    print("supported grid blocks", count, "projected pairs", cases)


def obstruction():
    mark = 345500
    ordinary = 13450
    k = mark+10*ordinary
    assert is_supported(494500, mark, (ordinary,)*10)
    assert mark+11*ordinary == 493450
    assert k+3*ordinary == 520350 > 494500
    assert k == 480000 and k+mark-817000 == 8500
    count = 0
    for shared in range(11):
        r = ordinary*shared
        if r >= 117000:
            continue
        eta = 2*k-817000-r
        for has_mark in (False, True):
            for use in range(11-shared):
                gamma = ordinary*use+has_mark*mark
                assert 4*gamma+r >= 4*112750 or eta-gamma >= 8500
                count += 1
    print("obstruction: choices ruled out", count)


if __name__ == "__main__":
    endpoint_tests()
    grid_tests()
    obstruction()
