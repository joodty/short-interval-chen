"""Check the composite identity coefficient by coefficient in formal log(p).
A small exact example, NOT a miniature extrapolation to X=2^300.
"""
from fractions import Fraction as F
from math import isqrt, prod
from collections import defaultdict
from certificate import odd_primes, require


def kernel(t, factors):
    return prod(F(int(t % p == 0))-F(1, p) for p in factors)


def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i


def clean(vec):
    return {p: a for p, a in vec.items() if a}


def difference(vec, other):
    return clean({p: vec.get(p, 0)-other.get(p, 0) for p in set(vec) | set(other)})


def run():
    # A centered synthetic F. Include a tail depending on 11 as well.
    N, left, right = 8192, 2048, 3072
    window = range(left+1, right+1)
    require(right < 2*left, "no two multiples of a window prime")
    base = {}
    for p in [2]+odd_primes(2*right):
        d = p
        while d <= 2*right:
            base[d] = p
            d *= p
    primes = [p for p in window if base.get(p) == p]
    f = {m: -kernel(N-m, [3, 5, 7])*(1-int((N-m) % 11 == 0))/2
         + kernel(N-m, [13, 17])/3 for m in window}

    def weighted_sum(w):
        t = {p: f[p]*w[p] for p in primes}
        q = defaultdict(F)
        for m in window:
            for d in divisors(2*m):
                if d in base:
                    q[base[d]] += f[m]*w.get(d, F(1))
            q[2] -= f[m]
        return clean(t), clean(q)

    # Direct factorization of each m, independent of divisor enumeration.
    log_sum = defaultdict(F)
    for m in window:
        n = m
        for p in range(2, isqrt(m)+1):
            while n % p == 0:
                log_sum[p] += f[m]
                n //= p
        if n > 1:
            log_sum[n] += f[m]
    # Independently sum the external prime powers and the internal higher powers.
    exterior = defaultdict(F)
    for d, p in base.items():
        if d in window and d == p:
            continue
        for k in range(left//d+1, right//d+1):
            exterior[p] -= f[k*d]

    true = {p: F(1) for p in primes}
    frozen = {p: 1+kernel(N-p, [3, 5, 7]) for p in primes}
    shifted = {p: 1+kernel(N+2-p, [3, 5, 7]) for p in primes}
    kept = {p: F(43 if i % 43 == 0 else 0) for i, p in enumerate(primes)}
    t, q = weighted_sum(true)
    require(q == clean(log_sum), "log factorization")
    print(f"R3 toy window ({left},{right}], {len(primes)} actual primes, formal log basis")
    for label, w in [("true", true), ("frozen", frozen), ("shifted", shifted), ("subset", kept)]:
        tw, qw = weighted_sum(w)
        delta = difference(tw, t)
        require((label == "true") == (not delta), "nontrivial perturbation")
        require(difference(qw, q) == delta, "equal response")
        require(difference(tw, qw) == clean(exterior), "external sum")
        require(difference(tw, difference(qw, log_sum)) == t, "exact restoration")
        print(f"{label:8s} changed coefficients = {len(delta):3d},"
              " residual perturbation = 0, external identity = exact")
    require(clean(exterior), "external sum must survive")
    print("surviving external coefficients =", len(clean(exterior)))
    print("PASS. Zero residual perturbation does not bound the external sum.")


if __name__ == "__main__":
    run()
