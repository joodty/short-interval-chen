"""Check the 23-prime family against two *sufficient* estimates.
Exponents use millionths. Pure Python 3.9+, no network, exact rationals.
"""
from fractions import Fraction as F

unit = 10**6
lo, hi = 20434, 20436
count = 23
d_min, d_max = count*lo, count*hi


def require(condition):
    if not condition:
        raise ArithmeticError("inequality failed")


def check_family():
    require(24*hi < 494500 and d_min + 3*lo > 498000)
    require(408490 < d_min <= d_max < 494500)
    print("range", d_min, d_max)
    for top in (3268000, 3098750):
        require(top - 7*d_min < 0)
        print("T3 width at most", top-7*d_min)
    ymin = 4*lo
    e0 = 27*lo - 408500
    base = 4*ymin + 2*e0 - unit + 183000 + ymin + 183000
    require(20*lo > 408500 and base == 61116)
    require(2*ymin + e0 - 15000 > ymin + 183000)
    print("near: twice W2 lower bound", base, "minus four times imbalance")
    require(19*lo > 371250)
    far = 2*28*lo-3*371250
    require(far == 30554)
    print("far: 2E-b lower bound", far, "minus three times imbalance")
    require(base-4*15000 > 0 and far-3*10000 > 0)


def enumerate_splits(half, slack, h):
    # Outward bounds over the full [0,slack] window, both releases free.
    amax, bmax = half, half + slack
    K, K2 = unit-2*half, unit-h
    rejected = [0,0,0,0]
    spectral = []
    for k in range(count):
        u0, y0 = k*lo, (count-k)*lo
        emin = u0+2*y0-bmax
        for i in range(count-k+1):
            for j in range(count-k+1):
                if u0 >= amax:
                    rejected[0]+=1
                    continue
                if 2*emin >= bmax:
                    rejected[1]+=1
                    continue
                if emin >= (i+j)*hi:
                    rejected[2]+=1
                    continue
                tmin=(i+j)*lo
                q=2*y0+tmin
                bstar=y0+j*lo
                q2=min(q,bstar+K2+F(7,64)*max(0,q-bstar-2*K2))
                lhs=2*q-unit-(i+j)*hi+emin+max(K,unit//2-q)+max(K2,q2-2*slack)
                require(lhs>0)
                rejected[3]+=1
                spectral.append(lhs)
    require(sum(rejected)==sum((count-k+1)**2 for k in range(count)))
    print("half, maximum imbalance, exclusions",half,slack,rejected,
          "min remaining twice W2", min(spectral, default="n/a"))


if __name__ == "__main__":
    check_family()
    for data in ((408500,0,817000),(408500,15000,817000),
                 (371250,0,871250),(371250,10000,871250)):
        enumerate_splits(*data)
