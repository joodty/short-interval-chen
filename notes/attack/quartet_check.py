"""Integer certificates for the four-prime application of primes.md (2).

Python 3.9+, run with -I -B -X utf8. All exponent inputs use millionths.
The script checks inequalities, support and a positive-volume exponent box.
It does not prove analytic estimates, prime counts or asymptotic densities.
"""

from fractions import Fraction


S = 10**6
Y_MIN, Y_MAX = 50000, 60000
NARROW = (248500, 249500, 250500, 251500)
RADIUS = 100
ROWS = (
    # side, h_min, d_min, delta, pair_min, d_max, extended_d_max,
    # prime centre of the seven-factor example, greedy prime ceiling
    ("near", 817000, 408490, 494500, 453000, 420000, 423900, 58400, 43000),
    ("far", 871250, 371240, 498000, 469000, 390000, 399800, 53070, 29800),
)


def require(test, *data):
    if not test:
        raise ArithmeticError(data)


def inequalities(side, h_min, lower, pair_min, upper):
    # The affine tests below attain minima at vertices. At the near end
    # x=h up to o(1); at the far end h_min<=h<=x<=1. The inequalities
    # have fixed slack, so dyadic constants and rounding can be absorbed.
    vertices = [(h_min, h_min), (S, S)]
    if side == "far":
        vertices.append((h_min, S))
    # For the entire residual layer in blocks (11), the last prime has
    # exponent > theta, hence every prime exceeds a fixed positive power.
    # The one use of .16 in primes section 3 can use that power instead.
    cap, theta = (430000, 40000) if side == "near" else (422500, 47000)
    require(upper <= cap and theta >= 40000, side, "residual lower bound")
    gaps = {}
    for h, x in vertices:
        total = 2*h - x  # a+b
        zeta = x-h
        a_min = Fraction(pair_min*x, S) - zeta
        for d in (lower, upper):
            for y in (Y_MIN, Y_MAX):
                rho = d-y
                # primes.md section 7. If d+y>=b, the first exponent
                # uses a+b exactly. The second is maximised at a=b.
                # In the other branch both are maximised at a=a_min.
                current = {
                    "y": y,
                    "a-rho": a_min-rho,
                    "-E1 below b": 2*a_min+Fraction(zeta-3*rho, 2)-2*y,
                    "-E2 below b": a_min-Fraction(rho, 2),
                    "-E1 at/above b": Fraction(4*total+zeta-7*d-5*y, 2),
                    "-E2 at/above b": Fraction(3*total-5*d-3*y, 2),
                }
                for key, value in current.items():
                    require(value > 0, side, h, x, d, y, key, value)
                    gaps[key] = min(value, gaps.get(key, value))
    print(side, "pair min", pair_min, "d max", upper, "gaps (ppm)",
          ", ".join(key+"="+str(value) for key, value in gaps.items()))


def support(side, lower, delta, upper, centre, greedy):
    # Seven distinct unmarked prime factors, all in centre +/- 1 ppm.
    lo, hi = centre-1, centre+1
    d_min, d_max = 7*lo, 7*hi
    require(lower < d_min <= d_max <= upper, side, d_min, d_max)
    require(Y_MIN <= lo <= hi <= Y_MAX, side, "single-prime witness")
    require(hi < 95000, side, "unmarked")
    even_gap = min(delta-(j+2)*hi for j in (2, 4, 6))
    # Any inserted prime at least as large as the last original one,
    # including a marker, forces the eighth prefix to fail. Thus the
    # remaining multipliers form the upper Rosser tail of direct 1.2.
    tail_gap = d_min+3*lo-delta
    require(min(even_gap, tail_gap) > 0, side, even_gap, tail_gap)
    require(2*lo > 3, side, "direct suffix at the last prime")
    # Direct 1.2: all four rows start above these bounds.
    require(d_max < (439693 if side == "near" else 396593), side, "direct boxes")
    require(side == "far" or d_max < 440200, side, "parity")
    require(lo > greedy, side, "greedy ceiling")
    # blocks section 6: the nine-factor example has different arity.
    # The other two examples have a largest prime in the following band.
    other, radius = (67500, 10) if side == "near" else (55557, Fraction(1, 10))
    require(hi < other-radius, side, "blocks examples")
    cap = 408900 if side == "near" else 371500
    require(d_max <= cap, side, "blocks table")
    print(side, "seven primes: d", d_min, d_max, "six-factor witness",
          6*lo, 6*hi, "even gap", even_gap, "tail gap", tail_gap)


def prime_box():
    # Prime exponents here are relative to R, not N. For the broader
    # application one uses p_min > Y_v from blocks (11) in primes section 3.
    # Even .19 times .817 is below .16, so .16 cannot be used there verbatim.
    require(sum(NARROW) == S, NARROW)
    require(all(a+RADIUS < b-RADIUS for a, b in zip(NARROW, NARROW[1:])),
            "ordering")
    require(190000 <= min(NARROW)-RADIUS < max(NARROW)+RADIUS <= 310000,
            "broad band")
    for i, j in ((0, 3), (1, 2)):
        require(NARROW[i]+NARROW[j] == S//2, "pair", i, j)
        require(S//2-2*RADIUS >= 490000, "narrow band")
    # Narrow support automatically has p_min>N^.16 and exceeds every
    # theta in blocks' menu, including the special examples.
    require((min(NARROW)-RADIUS)*817000 > 166660*S, "narrow minimum")
    require(max(NARROW)+RADIUS < 340000, "below X")
    # Vary the first three coordinates independently by +/-20 ppm.
    # For m in I, log_R m = 1+o(1), hence the fourth stays interior.
    inner = 20
    require(3*inner < RADIUS, "fourth-coordinate slack")
    require((NARROW[-1]-RADIUS)*52 > 128750*100, "last length exponent .48")
    print("Narrow pairs", S//2-2*RADIUS, S//2+2*RADIUS,
          "inner three-coordinate volume", Fraction(2*inner, S)**3)


if __name__ == "__main__":
    for name, h0, low, level, pair, high, extended, prime, cutoff in ROWS:
        inequalities(name, h0, low, pair, high)
        inequalities(name, h0, low, 490000, extended)
        support(name, low, level, high, prime, cutoff)
    prime_box()
