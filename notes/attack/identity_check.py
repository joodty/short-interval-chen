"""Integer and rational checks for identity.md. Standard library, Python 3.9+."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt


def require(condition):
    if not condition:
        raise ValueError("identity check failed")


def prime_table(limit):
    table = bytearray([1]) * (limit + 1)
    table[0] = table[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            for n in range(p * p, limit + 1, p):
                table[n] = 0
    return [p for p in range(2, limit + 1) if table[p]]


def convolution(a, b):
    """Lists start at index 1. The zero entry is unused."""
    n = len(a) - 1
    result = [0] * (n + 1)
    for d in range(1, n + 1):
        if a[d]:
            for j in range(1, n // d + 1):
                if b[j]:
                    result[d * j] += a[d] * b[j]
    return result


def check_derivative(u, mu, tail, mangoldt, log_u):
    """For each p check the formal coefficient of log p separately.

    A logarithm coefficient v_p(n) is integral. Contributions from p^j
    have coefficient precisely 1, including j >= 2.
    """
    n = len(u) - 1
    # Obtain the inverse by an independent triangular recurrence.
    inv = [0] * (n + 1)
    inv[1] = 1
    for c in range(1, n + 1):
        if inv[c]:
            for d in range(2, n // c + 1):
                if u[d]:
                    inv[c*d] -= inv[c] * u[d]
    edge = next(i for i in range(1, n + 1) if tail[i])
    cutoff = next(i for i in range(1, n + 1) if not u[i])
    simple = convolution(convolution(mu, mu), tail)
    for c in range(1, n // edge + 1):
        require(inv[c] == mu[c] + simple[c])
    count = 0
    for p in prime_table(cutoff - 1):
        marker = [0] * (n + 1)
        a = p
        while a < cutoff:
            require(mangoldt[a] > 0)
            for b in range(1, min(cutoff, n // a + 1)):
                marker[a*b] -= u[b] - u[a*b]
                if u[b] != u[a*b]:
                    require(edge <= a*b and b < cutoff)
            a *= p
        # V * A_X * U = A_X. Add that diagonal only after the convolution.
        rhs = convolution(inv, marker)
        a = p
        while a < cutoff:
            rhs[a] += 1
            a *= p
        for m in range(1, n + 1):
            val, temp = 0, m
            while temp % p == 0:
                val += 1
                temp //= p
            require(log_u[m] * val == rhs[m])
            count += 1
    return count


def check_logarithm():
    # In both examples J starts at 16 or later, and 16^3 > R.
    n = 4095
    mu = [1] * (n + 1)
    mu[0] = 0
    mangoldt = [0] * (n + 1)
    for p in prime_table(n):
        for j in range(p, n + 1, p):
            mu[j] *= -1
        for j in range(p * p, n + 1, p * p):
            mu[j] = 0
        j, e = p, 1
        while j <= n:
            mangoldt[j] = F(1, e)
            j *= p
            e += 1
    mm = convolution(mu, mu)
    for kind in ("hard", "ramp"):
        if kind == "hard":
            u = [0] + [int(i < 16) for i in range(1, n + 1)]
        else:
            u = [0] + [F(min(16, max(32 - i, 0)), 16)
                       for i in range(1, n + 1)]
        tail = [0] + [1 - t for t in u[1:]]
        reduced = u.copy()
        reduced[1] = 0
        power = reduced
        log_u = [0] * (n + 1)
        k = 1
        while 2**k <= n:
            coeff = F((-1)**(k + 1), k)
            for m in range(2**k, n + 1):
                if power[m]:
                    log_u[m] += coeff * power[m]
            power = convolution(power, reduced)
            k += 1
        b = [v + t * F(1, 2) for v, t in zip(mu, convolution(mm, tail))]
        correction = convolution(b, tail)
        for m in range(1, n + 1):
            require(log_u[m] + correction[m] == mangoldt[m])
        cases = check_derivative(u, mu, tail, mangoldt, log_u)
        print("Dirichlet logarithm", kind, "through", n,
              "formal log-prime coefficients", cases)


def check_field():
    """Small exact example for (6) and (7). This is not a project window."""
    r, left, step, cells = 100000, 50000, 500, 4
    primes = prime_table(r)
    small = [p for p in primes if 7 <= p < 100]
    require(left // max(small) > step)
    numbers = 0
    for j in range(cells):
        lo = left + (r - left) * j // cells
        hi = left + (r - left) * (j + 1) // cells
        triples = []
        occurrences = Counter()
        for i, p in enumerate(small):
            for k in range(i + 1, len(small)):
                q = small[k]
                for s in small[k + 1:]:
                    m = p * q * s
                    if lo < m <= hi:
                        triples.append(m)
                        occurrences.update((p, q, s))
        require(len(triples) > 0)
        prime_window = [p for p in primes if lo < p <= hi]
        field = {p: F(-2 * len(triples), len(prime_window))
                 for p in prime_window}
        for m in triples:
            require(m not in field)
            field[m] = -1
        for p, count in occurrences.items():
            pool = [q for q in primes if lo < p * q <= hi]
            require(len(pool) > 0)
            for q in pool:
                require(q > step and p * q not in field)
                field[p * q] = F(count, len(pool))
        for d in range(1, step + 1):
            row = sum(field.get(m, 0)
                      for m in range((lo // d + 1) * d, hi + 1, d))
            require(row == 0)
        numbers += len(triples)
    print("Virtual field", cells * step, "exact zero rows,", numbers, "triples")


SCALE = 10**22


def ceil_div(a, b):
    return (a + b - 1) // b


def reduced_log(a, b):
    """Bounds, in units SCALE, for log(a/b) when 1 <= a/b <= 2."""
    require(b <= a <= 2 * b)
    u, v = a - b, a + b
    lo = SCALE * u // v
    hi = ceil_div(SCALE * u, v)
    lo_sum = hi_sum = 0
    for j in range(1, 36, 2):
        lo_sum += 2 * lo // j
        hi_sum += ceil_div(2 * hi, j)
        lo = lo * u * u // (v * v)
        hi = ceil_div(hi * u * u, v * v)
    # The remaining terms start at j = 37, ratio at most 1/9.
    hi_sum += ceil_div(2 * hi * 9, 37 * 8)
    return lo_sum, hi_sum


LOG_TWO = reduced_log(2, 1)


def log_interval(a, b):
    k = 0
    while a > 2 * b:
        k += 1
        b *= 2
    lo, hi = reduced_log(a, b)
    return lo + k * LOG_TWO[0], hi + k * LOG_TWO[1]


def decimal(v, places=9):
    return f"{v // SCALE}.{(v % SCALE) * 10**places // SCALE:0{places}d}"


def mass(alpha, grid=30000):
    """Both factors are positive and increasing, so cross the endpoints."""
    p, q = alpha.numerator, alpha.denominator
    require(3 * p > q > 2 * p)
    den, inc = q * grid, 3 * p - q
    n = (q - 2 * p) * grid
    low, high = 0, 0
    prev_lo = 0
    for _ in range(grid):
        left = n
        n += inc
        next_lo, next_hi = log_interval(p * grid, den - p * grid - n)
        low += (inc * den * prev_lo) // (3 * n * (den - n))
        high += ceil_div(inc * den * next_hi, 3 * left * (den - left))
        prev_lo = next_lo
    require(n == p * grid)
    return low, high


def check_constants():
    c_lo, c_hi = log_interval(9, 4)
    require(log_interval(2165, 999)[1] < F(".774") * SCALE < c_lo)
    print("log(9/4)", decimal(c_lo), decimal(c_hi + SCALE // 10**9))
    rows = [
        ("near", F(347, 817), F("1.04"), F(".34"), F(".18053"), F(".18066")),
        ("far", F(".47575"), F("2.29"), F(".43"), F(".50125"), F(".50146")),
    ]
    for name, alpha, cap, loss, low, high in rows:
        p, q = alpha.numerator, alpha.denominator
        c_lo, c_hi = log_interval(p, q - 2 * p)
        j_lo, j_hi = mass(alpha)
        require(low * SCALE < j_lo <= j_hi < high * SCALE)
        require(max(SCALE, 2 * j_hi, c_hi) < cap * SCALE)
        require(2 * j_lo > cap * loss * SCALE)
        require(1 - 2 * alpha > F(".04"))
        print(name, "C", decimal(c_lo), decimal(c_hi + SCALE // 10**9),
              "J", decimal(j_lo), decimal(j_hi + SCALE // 10**9))
        ratio = 0 if name == "near" else F(".12875")
        bound = F(5, 12) * (1 - alpha) - ratio
        require(bound > F(".01") and 1 - alpha < 1 - bound - ratio)
        print("Strict partition exponent limit", bound)
    require(F(".4") * F(".36") > F(".13875"))
    require(F(5, 6) * F(".22") > F(".13875"))
    require(F(5, 36) > F(".13875"))


if __name__ == "__main__":
    check_logarithm()
    check_field()
    check_constants()
