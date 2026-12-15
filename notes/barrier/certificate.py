"""Finite unit-residue stress test. Run with Python >=3.9, no packages.
All pass/fail decisions below use integers or rational numbers.
The analytic reductions and the two prime-sum inequalities are in README.md.
"""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt, prod

SCALE = 10**24
BUDGET = F(47, 10000)


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def ceildiv(a, b):
    return -(-a // b)


def dec(x, up=False, digits=14):
    t = 10**digits
    a = x * t
    n = ceildiv(a.numerator, a.denominator) if up else a.numerator // a.denominator
    return f"{n // t}.{n % t:0{digits}d}"


def odd_primes(n):
    sieve = bytearray(b'\x01') * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = bytes((n-p*p)//p+1)
    return [p for p in range(3, n+1, 2) if sieve[p]]


def log_ratio(a, b):
    """Enclose SCALE * log((b+a)/(b-a)), where 0 <= a/b <= 1/3."""
    require(0 <= 3*a <= b and b > 0, "log domain")
    t = SCALE*a//b
    lower = 0
    for i in range(32):
        lower += (2*t)//(2*i+1)
        t = t*a*a//(b*b)
    return lower, lower+200


LO2, HI2 = log_ratio(1, 3)
ZLO, ZHI = F(300*LO2, SCALE), F(300*HI2, SCALE)


def log_weight(p):
    """Outward bounds for SCALE * log(p)/(300*log(2)*p)."""
    k = p.bit_length()-1
    b = 1 << k
    lo, hi = log_ratio(p-b, p+b)
    return (k*LO2+lo)*SCALE//(300*p*HI2), ceildiv((k*HI2+hi)*SCALE, 300*p*LO2)


def pair_sums():
    primes = [p for p in odd_primes(isqrt(1 << 39)) if p > 4096]
    powers = [p**10 for p in primes]
    recip = F(sum(ceildiv(SCALE, p) for p in primes), SCALE)
    require(recip < F(1, 2), "small prime band")
    low, high, err = [0], [0], [0]
    for p in primes:
        a, b = log_weight(p)
        low.append(low[-1]+a)
        high.append(high[-1]+b)
        err.append(err[-1]+ceildiv(b, p-1))
    count = mass_lo = mass_hi = miss = 0
    for i, q in enumerate(primes, start=1):
        # r>q, r^10 <= 2^108 q^5.
        end = bisect_right(powers, q**5 << 108)
        require(end >= i, "pair endpoint")
        count += end-i
        a, b = low[i]-low[i-1], high[i]-high[i-1]
        rsum = high[end]-high[i]
        mass_lo += a*(low[end]-low[i])
        mass_hi += b*rsum
        miss += ceildiv(b, q-1)*rsum+b*(err[end]-err[i])
    unit = F(19, 10*SCALE**2)
    v0_lo, v0_hi = unit*mass_lo, unit*mass_hi
    v1_hi = unit*miss+v0_hi/(1 << 86)
    print(f"small primes = {len(primes)}, admissible pairs = {count}")
    print("sum 1/q <=", dec(recip, True))
    print("V0 in ["+dec(v0_lo)+", "+dec(v0_hi, True)+"]")
    print("V1 <=", dec(v1_hi, True))
    return v0_lo, v0_hi, v1_hi


def rosser():
    # E-1 lies between 2^21 (inclusive) and 2^23 (exclusive).
    bottom, top = 1 << 21, (1 << 23)-1
    primes = [p for p in odd_primes(204) if p**3 <= top]
    require(205**3 > top, "Rosser prime cutoff")
    jumps = {}
    terms = 0

    def add(d, end, threshold, phi, sign):
        nonlocal terms
        terms += 1
        jumps[threshold] = jumps.get(threshold, 0)+sign*SCALE//phi
        for i in range(end):
            p = primes[i]
            new = d*p
            level = max(threshold, new*p*p if sign == 1 else new)
            if level > top:
                break
            add(new, i, level, phi*(p-1), -sign)

    add(1, len(primes), 1, 1, 1)
    value = sum(v for t, v in jumps.items() if t <= bottom)
    smallest, where = value, bottom
    largest = value
    for t in sorted(jumps):
        if t > bottom:
            value += jumps[t]
            largest = max(largest, value)
            if value < smallest:
                smallest, where = value, t
    a = F(smallest, SCALE)
    print(f"Rosser terms = {terms}, distinct thresholds = {len(jumps)}")
    print("A_s >=", dec(a), "all levels in [2^21,2^23), minimum lower bound at", where)
    require(a > F(148, 1000), "A_s")
    amax = F(largest+terms, SCALE)
    print("A_s <=", dec(amax, True))
    return a, amax


def c0_bounds():
    upper = prod(1-F(1, (p-1)**2) for p in odd_primes(1000))
    return upper*F(999, 1000), upper


def positive_support():
    require(207 < ZLO < ZHI < 208, "Z")
    require(F(".2914")*ZLO > 60 and F(".04")*ZLO > 8, "Dusart")
    marker_error = 2*(F(1, 10*60**2)+F(4, 15*60**3))
    small_error = 2*(F(1, 5*8)+F(1, 5*8**2))/207
    require(F(40, 3454)-marker_error > F(".0115"), "minimum M")
    require(F(540, 2914)+marker_error < F(".187"), "marker reciprocal sum")
    require(F("1.9")*F(".065")**2/F(".0115") < F(".7"), "h_s")
    require(F(".025")+small_error < F(".026"), "small log sum")
    require((F(".004")+small_error)/F(".0115") < F(".38"), "partner sum")
    intensity = (F(".5")+F(".187"))*F(4096, 4031)
    require(intensity < 1, "inclusion-exclusion")
    lowers = []
    for u in range(3):
        s = min(F(".628"), F(".9234")-F(".2914")*u)
        lowers.append(1-F("1.9")*((s*s+F(".026")**2)/2+F(".38")*u*s))
    print("all 65 weights >=", dec(min(lowers)), "on the restricted support")
    require(min(lowers) > F(".16"), "positive weights")


def inclusion_example():
    # Exact sanity check of the downward-closed distribution, one offset.
    a = [F(1, p-1) for p in [11, 13, 17, 19, 23, 29]]
    price = [1, 2, 2, 3, 5, 7]
    def total(mask):
        return sum(v for i, v in enumerate(price) if (mask >> i) & 1)
    allowed = [mask for mask in range(1 << len(a)) if total(mask) <= 8]
    data = {m: prod((v for i, v in enumerate(a) if (m >> i) & 1), start=F(1))
            for m in allowed}
    law = {m: sum((-1)**bin(j ^ m).count("1")*v
                  for j, v in data.items() if (m & j) == m) for m in allowed}
    require(min(law.values()) >= 0 and sum(law.values()) == 1, "law")
    for m in allowed:
        require(sum(v for j, v in law.items() if (m & j) == m) == data[m], "joint hits")
    print("exact inclusion check on", len(allowed), "allowed hit sets passed")


def run():
    v0, v0hi, v1 = pair_sums()
    amin, amax = rosser()
    positive_support()
    inclusion_example()
    cmin, cmax = c0_bounds()
    require(1+F(1, 2)*(F(".498")-F(".37124"))*ZHI < 15, "coefficients")
    # L+1>N^.37124. The product bound uses only three band primes.
    require((1+F(1, 4095))**2 < F("1.001"), "missing factors")
    base = F(30, 1 << 55)
    mean_j = v0hi*8/(1 << 126)
    vfactor = 1-F(3, 4096*4095)
    off = 25*F("1.001")*v1
    main = vfactor*amin*v0/2
    scale = ZHI/cmin
    drift = (main-off-base)*ZLO/cmax
    normalized = drift/(1+mean_j)
    ap = F(5, 3)*(1+F(".498")*ZHI)*F("1.001")*v1
    print("unweighted |signal| / B <=", dec(base*scale, True, 18))
    print("total AP residual after removing R_d, per W <=", dec(ap, True))
    print("adverse diagonal / B >=", dec(main*ZLO/cmax))
    print("absolute off-diagonal / B <=", dec(off*scale, True))
    print("raw loss / B >=", dec(drift))
    print("mass-normalized loss / B >=", dec(normalized))
    print("mass-normalized loss / budget >=", dec(normalized/BUDGET))
    require(normalized > 2*BUDGET, "two budgets")
    hmin = F("1.9")*F(".04")**2/F(".187")
    variance = (vfactor*v0*hmin-mean_j**2)/(1+mean_j)**2
    require(variance > F(".000006"), "variance")
    print("R1 normalized variance >=", dec(variance), "detector only")
    require((1+F(4, 4096))**3 < F("1.003"), "shift product")
    rare = 3*F(".7")*F(1, 1 << 87)*F(".5")**2/2
    shift = 25*F("1.003")*(4*v0hi/(1 << 87)+rare)
    print("R2 shifted |signal| / B <=", dec((base+shift)*scale, True, 21))
    print("R2 shifted |change| / B <=", dec(shift*scale, True, 24))
    print("R2 frozen loss / B >=", dec(drift))
    print("R3 necessary correction fraction >=", dec((normalized-BUDGET)/(normalized+base*scale)))
    require((base+shift)*scale < F(1, 10**11), "neighbor response")
    upper = (v0hi*amax/2+off+base)*scale
    print("raw loss / B <=", dec(upper, True))
    print("R3 conditional upper bound at 60% subtraction / B <=", dec(F(".40")*upper+F(".60")*base*scale, True))
    require(F(".40")*upper+F(".60")*base*scale < BUDGET, "subtraction")
    print("PASS. Finite CRT law only. No uniform estimate on the original primes.")


if __name__ == "__main__":
    run()
