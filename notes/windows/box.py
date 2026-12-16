"""Finite upper sums for the near three-prime test in box.md.

The scale of an exponent is 100000. All inequalities and fees use integers
with upward rounding. This certificate does not check the analytic input.
"""
from functools import cache

K = 100_000
F = 10**15
H = 81700
DELTA = 49450


def upper(x, d):
    assert x >= 0 and d > 0
    return (x + d - 1) // d


def c45(t):
    # t / H = s.  This uses the full-window PNT, not the 5.616 factor.
    k, l, m = 5*t - 2*H, H - 2*t, 3*t - H
    if k <= 0:
        return 0
    assert k > 0 and l > 0 and m > 0
    c4 = upper(F*k**3*H*16, 48*(2*H-3*t)*t**3)
    c4 += upper(F*k**3*H*3, 48*t*l*l*m)
    c5 = upper(F*k**4*H*27*16, 480*32*l*t**4)
    c5 += upper(F*k**4*H*5*3**5, 480*32*(3*l+2*k)*(3*l+k)**4)
    return c4+c5


@cache
def c3(t, sig, step=25, eps=2):
    # Fixed total columns. a,b are lower endpoints. If b<=r on the whole
    # cell use the full three Möbius columns. Otherwise pay the residual.
    l, m = H - 2*t, 3*t - H
    assert sig < l and 5*t - 2*H + step + eps < sig and 7*t < 3*H
    result = 0
    for a in range(0, (m+2)//3, step):
        A = a+step
        r = sig-A-eps
        assert r > 0
        for b in range(max(a, r//step*step), (m-a+1)//2, step):
            B = b+step
            assert b >= a and B > r and 2*b+a < m
            den = (t-A-B)*(t-B)*(l+a+b)
            assert t-A-B > 0 and t-B > 0
            # 2H * (2B/r - 1/2) * step^2 / den
            result += upper(F*H*(4*B-r)*step**2, r*den)
    return result


def fmt(x):
    return f"{x//F}.{x%F:015d}"


def utop(p, q, r, dp, dq, dr):
    # 2/.66 * 1/(.4945 - max_d) * product of three integral upper sums
    return upper(F*200*K*dp*dq*dr, 66*(DELTA-p-q-r-dp-dq-dr)*p*q*r)


def conditions(p, q, r, dp, dq, dr, eps=2):
    # P, Q, R are upper endpoints.
    P, Q, R = p+dp, q+dq, r+dr
    d, g = P+Q+R, Q+R
    t, sig = P+eps, H-2*P-g-eps
    assert 81700 <= H <= 85901
    assert 32800 <= p < P <= 34400 and 4400 <= q < Q <= 5000 and 3700 <= r < R <= 4400
    assert P+3*Q < DELTA and 3*r > DELTA-p-q-r
    # S1, S2 proper, S3 without P, S3 diagonal, S3 different P
    assert d+t < H and 2*(d-3700) < H and 3*g+sig < H
    assert 4*d-2*H+max(2*sig, sig+g)-p < 0
    assert d-H+max(sig, g) < 0 and d+P+sig-H < 0
    if not (7*t < 3*H and 5*t-2*H+eps < sig):
        return None
    # S2 c=Pr starting at a=P+R+eps. Above that point release both q copies.
    if not (7*d+5*Q < 4*H and 3*d+5*Q < 2*H):
        return None
    # S2 c=P. Seek a choice of subpositions for the two copies q,r.
    if not P+R+eps < p+q+r:
        return None
    for i in range(3):
        for j in range(3):
            if 2*d+R+eps-H < i*q+j*r and 7*d+3*g+i*Q+j*R < 4*H:
                return t, sig, i, j
    return None


def initial():
    pars = 32800, 4400, 3700, 200, 200, 200
    t, sig, i, j = conditions(*pars, eps=10)
    assert (t, sig) == (33010, 7190)
    u = utop(*pars)
    v = c3(t, sig, 10, 10)
    c = c45(t)
    fee = upper((v+c)*u, F)
    print("test", t, sig, i, j, "C3", fmt(v), "C45", fmt(c), "U", fmt(u), "fee", fmt(fee))
    assert 100*(v+c) < 31*F




def altc(t, sig, eps=2):
    # Theta exponent b. In four-large-prime case all leaves lie below b,
    # and the center lies above b, so the same C4 remains valid.
    b = H-2*t+sig-eps
    assert b > 3*t-H and H*2-3*t > 2*b and 0 < b < t
    # J=integral_b^t 2/3*(1/x+1/(H-x)) dx. On each interval,
    # bound log(v/u)=2atanh((v-u)/(v+u)) via Taylor through degree 9.
    e = t-b
    def log_upper(plus):
        assert 0 < e < plus
        s = sum(upper(2*F*e**j, j*plus**j) for j in range(1,10,2))
        return s + upper(2*F*e**11, 11*plus**9*(plus**2-e**2))
    return upper(2*(log_upper(t+b)+log_upper(2*H-t-b)), 3)

def sweep(width=50, step=25, eps=2, cap=1000):
    tot = kept = 0
    harmonic = h_kept = 0
    row = {}
    for p in range(32800, 34400, width):
        for q in range(4400, 5000, width):
            for r in range(3700, 4400, width):
                box = p, q, r, width, width, width
                tot += 1
                harmonic += utop(*box)
                sol = conditions(*box, eps=eps)
                if sol is None:
                    continue
                t, sig, i, j = sol
                h = altc(t, sig, eps)
                if sig > max(((3*t-H-1)//3//step+1)*step, 5*t-2*H+step)+eps:
                    h = min(h, c3(t, sig, step, eps))
                c = h + c45(t)
                if 1000*c > cap*F:
                    continue
                kept += 1
                u = utop(*box)
                h_kept += u
                key = p//100
                n, total, mx, w = row.get(key, (0, 0, 0, 0))
                row[key] = n+1, total+upper(c*u, F), max(c, mx), w+u
    fee = 0
    for p, (n, v, m, u) in row.items():
        fee += v
        print(p, n, fmt(v), fmt(m), fmt(u))
    print("kept/total", kept, tot, "U_all", fmt(harmonic), "U_kept", fmt(h_kept), "fee", fmt(fee))
    return kept, tot, fee


if __name__ == "__main__":
    initial()
    n, total, fee = sweep(25, 25)
    assert (n, total) == (7386, 43008) and fee * 10**6 < 2720*F
