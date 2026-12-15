"""Finite endpoint checks for the additional direct prime families.

Python 3.9+, standard library only.  Run python -I -B -X utf8 extra_check.py.
Exponents, including printed margins, are exact multiples of 10^(-6).
Each coordinate in the last three boxes has its full stated half-width.
Checks the arithmetic inequalities, not the analytic inputs.
"""
from fractions import Fraction as F


S = 10**6
EPS = 30
MARGIN = 1
# h*, x*, high-modulus floor, sieve exponent
NEAR = (817000, 817000, 408490, 494500)
FAR = (871250, 1000000, 371240, 498000)


def check(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def positive(label, *gaps):
    check(min(gaps) >= MARGIN, label, gaps)


def parameters(row, split, high):
    h, x, floor, delta = row
    loss = x-h
    rho = 2*h-x
    sigma = F(3*split-x, 2)
    a = split-loss
    positive("threshold", 3*split-x, 2*x-5*split, h-split-high,
             floor-sigma, delta-high, high-floor, rho//2-a,
             12*(x-2*split)-x)
    # Use T=T0*x_actual/x*.  Near x_actual=h_actual increases, so
    # T+d-h and the lower Type III endpoint decrease; the upper rises.
    # Far x_actual<=1, h_actual>=h*. Check the opposite x slopes.
    if row == NEAR:
        check(split < x and sigma < 2*x and 2*sigma < 2*x)
    else:
        check(split < x and 2*x+sigma > 0 and x+2*sigma > 0)
    check(rho-2*floor == 20 and rho % 2 == 0)
    return rho, sigma, a


def triple(row, split, d):
    h, x, _, _ = row
    sigma = F(3*split-x, 2)
    return 4*(d+x-h)-2*x+sigma, 2*x-2*sigma-3*(d+x-h)


def spectral(rho, h, q, diff, t_minus_e):
    return 2*q-S-t_minus_e+max(S//2-q,S-rho)+max(S-h,diff)


def greedy(row, split, high, beta, marker):
    h, _, floor, delta = row
    rho, sigma, amin = parameters(row, split, high)
    check(marker <= amin-2*EPS)
    slack = F(EPS, 2)
    # d>=floor.  X stops strictly before consuming all factors.  Both
    # copies of Y together can reach the target 2d-rho+gap+slack.
    ymin = floor-rho//2+EPS
    target_min = 2*floor-rho+EPS+slack
    capacity_min = EPS-slack
    positive("prefix", ymin, target_min, capacity_min, slack, EPS)
    check((ymin, target_min, capacity_min) == (20, 25, 15))
    gap = EPS+beta
    extra = beta+slack
    emax = 2*high-rho+gap
    qmax = 4*high-2*amin-rho+3*gap+extra
    diffmax = 4*high-2*rho+3*gap+extra
    # 2Q+max(K,1/2-Q)-D' is nondecreasing in D' (slopes 1,0).
    # Keep Q and D' linked when taking the maximum.
    worst = spectral(rho,h,qmax,diffmax,extra)
    positive("greedy Type II", rho//2-2*emax, S-h-diffmax, -worst)
    for d in (floor,high):
        for ac in (amin,rho//2):
            for gap0 in (EPS,gap):
                y = d-ac+gap0
                threshold = 2*d-rho+gap0+slack
                positive("capacity",y,threshold,2*y-threshold)
                for extra0 in (slack,extra):
                    t = 2*d-rho+gap0+extra0
                    q = 2*y+t
                    diff = q+2*ac-rho
                    check(q<=qmax and diff<=diffmax)
                    check(spectral(rho,h,q,diff,extra0)<=worst)
    # D3 uses B+d-2p at the SAME d.  With A>0 every checked gap
    # is affine in d, so the two endpoints cover the entire interval.
    for d in (floor, high):
        a,b = triple(row,split,d)
        positive("hyper D3", a, b-max(0,a)-(delta-d), b+d-2*marker,
                 d-max(0,a), d-b)
        z = b-200
        positive("greedy target",z-(delta-d)-a,z+d-2*marker,d-z)
    a,b = triple(row,split,high)
    expected = ((337505,173905,87860,-2005,75150,700) if row==NEAR
                else (320425,120305,60660,-2715,72020,128730))
    actual = (qmax,diffmax,2*emax,worst,b-a-(delta-high),b+high-2*marker)
    check(actual==expected,actual,expected)
    print("greedy", high, "sigma", sigma, "A,B", a,b,
          "Q,diff,2E,W2,D3 gaps", *actual)


def support(row, values, radius):
    _, _, floor, delta = row
    n = len(values)
    lo, hi = sum(values)-n*radius, sum(values)+n*radius
    check(n%2==1 and list(values)==sorted(values,reverse=True))
    positive("unmarked support", lo-floor,delta-hi,95000-values[0]-radius,
             lo+3*(values[-1]-radius)-delta)
    for j in range(2,n+1,2):
        positive("even prefix", delta-sum(values[:j])-j*radius
                 -2*(values[j-1]+radius))
    return lo, hi


def counterexample(row, split, high, beta, p):
    # Five distinct primes can lie in the same small exponent interval.
    # A positive failure of this split does not disprove any prime bound.
    h = row[0]
    rho, _, ac = parameters(row,split,high)
    radius = 1
    lo,hi = support(row,[p]*5,radius)
    positive("excluded by beta",p-radius-beta,high-hi,
             ac-EPS-3*(p+radius),4*(p-radius)-ac+EPS)
    # Since X takes the first three, V = 2d-rho+ac-u+EPS/2.
    vmin = 2*lo-rho+ac-3*(p+radius)+F(EPS,2)
    vmax = 2*hi-rho+ac-3*(p-radius)+F(EPS,2)
    count = 2 if row==NEAR else 1
    positive("t prefix",vmin-(count-1)*(p+radius),count*(p-radius)-vmax)
    qmin = (4+count)*(p-radius)
    emin = 7*(p-radius)+ac-rho
    diff = qmin+2*ac-rho
    value = spectral(rho,h,qmin,diff,count*(p+radius)-emin)
    positive("failed sufficient test",diff-(S-h),value)
    print("five-factor counterexample",lo,hi,"W2 lower",value)


def family(row, split, values, radius, mid, first_y, first_z, triple_y):
    lo,hi = support(row,values,radius)
    rho, _, amin = parameters(row,split,hi)
    a,b = triple(row,split,hi)

    def mass(indices, sign):
        return sum(values[int(i)-1]+sign*radius for i in indices)

    check(len(set(triple_y))==len(triple_y))
    triple_gap = min(mass(triple_y,-1)-a,b-mass(triple_y,1))
    positive("Type III",triple_gap)
    print("box", lo,hi,"T3",triple_y,"gap",triple_gap)
    for left,right,inner,z1,z2 in ((amin,mid,first_y,first_z,""),
                                   (mid,rho//2,"1","1","1")):
        check(left<right and len(set(inner))==len(inner))
        for z in (z1,z2):
            check(set(z)<=set(inner) and len(set(z))==len(z))
        # Position labels are one-based. The first block X is the
        # complement of Y.  Repetition between z1 and z2 is permitted.
        xs = ''.join(str(i) for i in range(1,len(values)+1)
                     if str(i) not in inner)
        u,y = mass(xs,1),mass(inner,1)
        tmin,tmax = mass(z1+z2,-1),mass(z1+z2,1)
        q = 2*y+tmax
        e = u+2*y-rho+right
        value = spectral(rho,row[0],q,q+2*right-rho,tmin-e)
        # For ac in [left,right], u<ac is tightest on the left.
        # All other inequalities are tightest on the right.
        gaps = (left-u,mass(inner,-1),tmin-e,rho-right-2*e,-value)
        positive("Type II interval",*gaps)
        # Also solve the two branches separately as in direct (6).
        # This verifies even the stronger original 30 ppm reserve.
        b0 = u+2*y-rho
        z0 = 2*q-S-tmin+b0+max(S-rho,S//2-q)
        for reserve in (MARGIN,EPS):
            lower = u+reserve
            upper = min(tmin-b0-reserve,F(rho-2*b0-reserve,3),
                        -z0-S+row[0]-reserve,F(rho-q-z0-reserve,3))
            check(lower<=left and right<=upper, "direct (6)",
                  left,right,lower,upper)
        print("interval", left,right,"Y/z1/z2",inner,z1,z2 or "-",
              "gaps", *gaps)


if __name__ == "__main__":
    greedy(NEAR,326700,408950,43000,326150)
    greedy(FAR,399940,371500,29800,271100)
    counterexample(NEAR,326700,408950,43000,81750)
    counterexample(FAR,399940,371500,29800,74280)
    family(NEAR,325000,[67500]*2+[54800]*5,10,352000,"34","4","567")
    family(NEAR,325000,[45389]*9,F(1,10),392000,"12","12","6789")
    family(FAR,399920,[55557]*3+[51144]*4,F(1,10),319000,"45","5","4567")
