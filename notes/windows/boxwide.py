"""Third pass. Run python boxwide.py next to box.py. Prices are upward
integer bounds. The sweep changes the base exponent and clears caches.
"""
from functools import cache
import box

F, upper = box.F, box.upper


@cache
def rows(t, step):
    # Return sums of f and f*B over b>=b0. Here f is one upward rounding
    # of eta*Delta^2/den. Since the multiplier (4B-r)/r is positive,
    # this also upper bounds the cost after the subtraction.
    h = box.H
    m, l = 3*t-h, h-2*t
    ans = []
    for a in range(0, (m+2)//3, step):
        A = a+step
        lo, hi = a//step, (m-a-1)//(2*step)
        v = [None]*(hi+1-lo)
        f = g = 0
        for j in range(hi, lo-1, -1):
            b, B = j*step, (j+1)*step
            assert b>=a and 2*b+a<m and t-A-B>0
            c = upper(F*h*step**2, (t-A-B)*(t-B)*(l+a+b))
            f += c
            g += c*B
            v[j-lo] = (f,g)
        ans.append((lo, hi, A, v))
    return ans


@cache
def c3_fast(t, sig, step, eps):
    assert sig < box.H-2*t and 5*t-2*box.H+step+eps < sig
    result = 0
    for lo, hi, A, v in rows(t,step):
        r = sig-A-eps
        assert r>0
        j = max(lo, r//step)
        if j <= hi:
            f,g = v[j-lo]
            result += upper(4*g-r*f, r)
    return result


def whole(h, width=10, step=25, eps=2, verbose=True):
    old = box.H
    box.H = h
    box.c3.cache_clear()
    c3_fast.cache_clear()
    counts = [0]*5
    fees = [0]*5
    utop = [0]*5
    if h == 85901:
        assert box.conditions(32800,4400,3700,1600,600,700,eps) == (34402,7699,0,2)
    for p in range(32800,34400,width):
        rows.cache_clear()
        for q in range(4400,5000,width):
            for r in range(3700,4400,width):
                P,Q,R = p+width, q+width, r+width
                d = P+Q+R
                if 2*d<h:
                    counts[0]+=1
                    continue
                u = box.utop(p,q,r,width,width,width)
                sol = box.conditions(p,q,r,width,width,width,eps)
                if sol is None:
                    # Brun-Titchmarsh on each residue progression.
                    c = upper(F*(h+d), h-d)
                    mode = 4
                else:
                    t,s,i,j = sol
                    c = box.c45(t)
                    if 2*s>3*t-h:
                        mode = 1
                    else:
                        e = box.altc(t,s,eps)
                        mode = 2
                        if s > max(((3*t-h-1)//3//step+1)*step, 5*t-2*h+step)+eps:
                            v = c3_fast(t,s,step,eps)
                            if v<e:
                                e = v
                                mode = 3
                        c += e
                counts[mode] += 1
                fees[mode] += upper(c*u,F)
                utop[mode] += u
    if verbose:
        print(h, "low/full/semiprime/Selberg/BT", counts)
        print("fees", [box.fmt(v) for v in fees], "sum",box.fmt(sum(fees)))
        print("U", [box.fmt(v) for v in utop])
    else:
        print(h, "sum",box.fmt(sum(fees)))
    rows.cache_clear()
    box.H = old
    box.c3.cache_clear()
    return counts,fees


def barrier():
    from fractions import Fraction as Q
    assert 2*419 + 40 - 818 == 60 and 7*419 + 3*85 + 2*40 == 4*817
    assert 7*419 + 3*334 > 4*817
    # 2*atanh(x)>2x+2x^3/3 for 0<x<1.
    def log_lower(a,b):
        x = Q(a-b, a+b)
        assert 0<x<1
        return 2*x+2*x**3/3
    minimum = Q(1236,398)*Q(15000,755)*log_lower(344,334)*log_lower(50,45)*log_lower(44,40)
    assert minimum > Q(1827,100000)
    print("BT price lower witness", box.fmt(minimum.numerator*F//minimum.denominator))
    # As the upper corner is approached, c=P and release two r copies
    # force h > (7d+3g+2r)/4 for a strict uniform margin.
    assert 2*438+44-859>50 and 7*438+3*94+2*44==4*859


if __name__ == "__main__":
    barrier()
    for h, modes, upper_bound in (
        (85901, [569610,62439,0,39951,0],398),
        (85000, [390600,86034,40,184867,10459],5117),
        (84400, [264601,101313,44401,215541,46144],14917),
        (84300, [243656,103890,54184,214554,55716],17266),
    ):
        counts, fees = whole(h)
        assert counts == modes and sum(counts)==672000
        assert (upper_bound-1)*F < sum(fees)*10**6 < upper_bound*F
