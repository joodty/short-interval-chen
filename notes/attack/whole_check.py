"""Rational upper bounds for whole.md. Standard library, Python 3.9+."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod


def require(ok):
    if not ok:
        raise ValueError("whole-field verification failed")


SCALE = 10**22
BASE = F(".095")
TOP = F(".346")
TARGET = F(".0047")


def ceil_div(a, b):
    return (a + b - 1) // b


def reduced_log(r):
    """Outward bounds on log(r), scaled by 10^22, for 1 <= r <= 2."""
    require(1 <= r <= 2)
    a, b = r.numerator - r.denominator, r.numerator + r.denominator
    lo, hi = SCALE * a // b, ceil_div(SCALE * a, b)
    left = right = 0
    for j in range(1, 40, 2):
        left += 2 * lo // j
        right += ceil_div(2 * hi, j)
        lo = lo * a * a // (b * b)
        hi = ceil_div(hi * a * a, b * b)
    # Remaining term starts at j=41, ratio at most 1/9.
    right += ceil_div(2 * hi * 9, 41 * 8)
    return F(left, SCALE), F(right, SCALE)


LN2 = reduced_log(F(2))


def ln(r):
    r = F(r)
    require(r >= 1)
    power = 0
    while r > 2:
        power += 1
        r /= 2
    lo, hi = reduced_log(r)
    return lo + power * LN2[0], hi + power * LN2[1]


def up(x, places=10):
    scale = 10**places
    n = ceil_div(x.numerator * scale, x.denominator)
    return f"{n // scale}.{(n % scale):0{places}d}"


def down(x, places=10):
    scale = 10**places
    n = x.numerator * scale // x.denominator
    return f"{n // scale}.{(n % scale):0{places}d}"


def endpoint(delta):
    """Return upper bounds on both envelopes and bounds on the center."""
    split = delta - 3 * BASE
    require(BASE < split < TOP < delta)
    m = [x + 3 * BASE / delta * y for x, y in
         zip(ln(split / BASE), ln(TOP * (delta - split) / (split * (delta - TOP))))]
    log3 = ln(3)
    require(log3[1] < F(4, 3))
    # Saving from the auxiliary lower row. Truncate Delta below .191.
    lo, hi = F(".191"), 4 * BASE
    require(2 * BASE < lo < hi < delta - BASE)
    grid = 4000
    width = (hi - lo) / grid
    correction = (delta - BASE - hi) * log3[0] / BASE
    scaled_sum = 0
    for i in range(grid):
        t = lo + width * i
        value = 4 / t * ln(t / BASE - 1)[0]
        scaled_sum += value.numerator * SCALE // value.denominator
    correction += width * F(scaled_sum, SCALE)
    negative = (F(4, 3) - log3[0] + 2 * m[1] / 3) / BASE - correction
    positive = F(4, 3) / BASE - correction
    mean_low = (log3[0] - 2 * m[1] / 3) / BASE
    mean_high = F(4, 3) * (1 - m[0] / 2) / BASE
    require(0 < mean_low < mean_high)
    print("M", down(m[0]), up(m[1]), "saving >=", down(correction))
    print("negative <=", up(negative), "positive <=", up(positive),
          "mean", down(mean_low), up(mean_high))
    return negative, positive, mean_low, mean_high


CASES = {
    "near": [
        (".49999021", ".50000979", 1, "lower"),
        (".49999100", ".50000900", 1, "both"),
        (".48000000", ".48002600", 1, "both"),
        (".57467000", ".57467010", 2, "smooth"),
    ],
    "far": [
        (".49999676", ".50000324", 1, "lower"),
        (".49999711", ".50000289", 1, "both"),
        (".44400000", ".44403400", 1, "both"),
        (".52376000", ".52376005", 2, "smooth"),
    ],
}


def run(name):
    near = name == "near"
    delta = F(".4945") if near else F(".498")
    h = F(".817") if near else F(".87125")
    x = h if near else F(1)
    ell = F(".40849") if near else F(".37124")
    require(h - x / 2 - ell == F(".00001"))
    cap = (h - F(".347")) / x
    print(name, "step ceiling", cap)
    negative, positive, mean_low, mean_high = endpoint(delta)
    for t1s, t2s, factor, claim in CASES[name]:
        t1, t2 = F(t1s), F(t2s)
        s = cap - t2 - F(".000001")
        require(0 < s < F(".1"))
        require(F(".4") < t1 < t2 < F(".58"))
        require(x * (t2 + s) < h - F(".347"))
        require(F(".4") * (1 - t2) > F(".12875"))
        require(F(".2") * x > BASE)
        small = max(F(".2"), t1 - F(1, 3))
        require(small < t1 / 2)
        upper = (t2 - t1) * ln((t2 - small) / small)[1] / t1
        bottom = max(F(".2"), t2 - F(1, 3))
        lower = (t2 - t1) * ln((t1 - bottom) / bottom)[0] / t2
        require(upper > lower > 0)
        cost = factor * upper * (2 * negative / s + mean_high / (1 - t2))
        saving = 0 if claim == "smooth" else mean_low / (1 - t1)
        high = factor * upper * (2 * positive / s - saving)
        require(cost < TARGET)
        if claim != "lower":
            require(high < TARGET)
        if claim == "smooth":
            require(1 - t1 < 1 - (h - F(".3475")) / x < F(".5"))
        print(t1s, t2s, claim, "factor", factor, "mass >=",
              down(lower / (1 - t1)), "loss <=", up(cost), "upper <=", up(high))


def check_low_projection():
    """Use orthogonality and Mobius inversion for the primitive character sum."""
    primes = (3, 5, 7, 11)
    target = 26
    count = 0
    for size in range(len(primes) + 1):
        for factors in combinations(primes, size):
            v = prod(factors)
            totient = prod(p - 1 for p in factors)
            components = []
            for depth in range(size + 1):
                for selected in combinations(factors, depth):
                    d = prod(selected)
                    primitive = []
                    for parity in range(depth + 1):
                        for part in combinations(selected, parity):
                            primitive.append((prod(part), (-1)**(depth-parity) *
                                              prod(p - 1 for p in part)))
                    components.append((d, primitive))
            for m in range(1, v + 1):
                expanded = 0
                for d, primitive in components:
                    if gcd(d, m) == 1:
                        expanded += d * sum(weight for e, weight in primitive
                                            if (target - m) % e == 0)
                direct = prod((p - 1 if (target-m) % p == 0 else -1)
                              if m % p else 1 for p in factors)
                # Replace -1/p by 1/(p(p-1)) at each non-unit coordinate.
                denominator = prod(p - 1 for p in factors if m % p == 0)
                require(expanded * denominator == direct * totient)
                count += 1
    print("Low-frequency local identities", count)


if __name__ == "__main__":
    check_low_projection()
    run("near")
    run("far")
