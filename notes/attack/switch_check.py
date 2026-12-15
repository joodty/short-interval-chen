"""Exact finite checks for switch.md. Uses the Python standard library only."""
from fractions import Fraction as R
from math import gcd, isqrt, lcm
from itertools import product
from collections import Counter

one = R(1)
cap = R(".814")
rA, rB = R(".65"), R(".35")
b0, u0 = R(".095"), R(".346")
scale = 10**18


def up(t):
    return -((-t * scale).__floor__())


def sqrt_lower(t):
    return R(isqrt((scale**2 * t).__floor__()), scale)


def log_upper(t):
    assert 1 <= t <= 4
    w = (t - 1) / (t + 1)
    return 2 * (sum(w**k / k for k in range(1, 24, 2)) +
                w**25 / (25 * (1 - w*w)))


def round_up(t):
    return str((10**12 * t).__ceil__()) + "e-12"


def contraction():
    # Bound b^(-3/2) by .65 b^(-1) + (5/13) b^(-2).
    assert R(13, 20)*R(5, 13) == R(1, 4)
    n = 1200
    total = 0
    peak = 0
    for i in range(1, n+1):
        z = R(i, 3*n)
        q = z/(1-2*z)
        r = min(q, R(1, 3))
        j = 81*r**4/4 + log_upper(max(one, 3*q))
        k = j + 81*r**5/5 + max(0, q-R(1, 3))
        integrand = (R(13, 20)*j/(1-z) + R(5, 13)*k/(1-z)**2)/z
        total += up(integrand/(3*n))
        if z >= R(1, 5):
            denom = R(max(3*n//5, i-1), n)**4
            peak = max(peak, R(total, scale)/denom)
    assert peak < cap and log_upper(R(3)) < R("1.1")
    print("transfer upper", round_up(peak))


def spectrum(near, fixed_p, h, x, delta, t2, highp, lowp, reserve):
    if fixed_p:
        outer = x*(t2-lowp)+reserve+delta
        eta = x*t2+reserve+delta-h
        gap0 = 2*eta-delta
        inner = x*highp
        assert outer < h
        gap1 = outer-h
    else:
        gap1 = R("-.00010")
        assert x*t2+u0+R(".00002") < h+gap1
        eta = x*t2+reserve+delta-h
        inner = eta+R(".00012")
        gap0 = 2*eta-rA*delta
        assert rA+rB == 1 and R(".57")*delta < 3*b0
        assert rA*(delta-b0) < 3*b0 and rB*delta+reserve < 3*b0
    slopes = (2*inner+R(".5")+x/2-3*h/2, inner+R(".25")-h/2)
    assert max(gap0, gap1, *slopes) < 0
    # At the near minimum h=.817 all slope constraints are most stringent.
    # In the far case x=1 and h=.87125 are the worst endpoints.
    if near:
        assert x == h and t2 < 1 and highp < R(".5")
    print("fixed p" if fixed_p else "mixed",
          "squared normalized exponent gaps", gap1, gap0, *slopes)


def integrated(delta, reserve):
    # Outward-rounded sums, separately for the marked root, terminal
    # prefixes after a marker, and the lower sieve's terminal prefixes.
    ct = 4*cap/((1-cap)*rA*sqrt_lower(rB*reserve))
    n = 2000
    root = upper = lower = mass = 0
    for i in range(n):
        w = (u0-b0)/n
        p = b0+i*w
        d = delta-p-w
        ratio = min(one, 3*b0/d)
        mass += up(w/p*max(one, 3*b0/d))
        root += up(w/p*8/(rA*d*(reserve+rB*d)))
        upper += up(w/p*ct*ratio**4/(d*sqrt_lower(d)))
        w = b0/n
        p = (i+1)*w
        d = delta-p
        lower += up(w*ct*81*p**3/(d**5*sqrt_lower(d)))
    m = R(mass, scale)
    assert m < R("1.46")
    # log(3) > 1 from the first two positive terms of the atanh series.
    assert 2*(R(1, 2)+R(1, 2)**3/3) > 1
    assert R(4, 3)/b0 < 15 and (R(4, 3)-1+2*m/3)/b0 < 15
    assert 1 > 2*m/3
    root, upper, lower = (R(v, scale) for v in (root, upper, lower))
    plus = 8/(R(".57")*delta*(reserve+rB*delta))
    minus = (root+upper)/2 + lower
    print("mass", round_up(m), "root, marked tail, base tail",
          *(round_up(v) for v in (root, upper, lower)))
    print("plus/minus densities", round_up(plus), round_up(minus))
    return max(plus, minus)


def windows():
    for near, h, x, delta, t, t2, fixed, fixed2, p, p2, sig, eps in [
        (True, ".817", ".817", ".4945", ".576", ".5760020",
         ".584", ".584011", ".192", ".193", ".002", ".0098"),
        (False, ".87125", "1", ".498", ".525", ".52500048",
         ".52540", ".525407", ".1529", ".1533", ".0007", ".00125")
    ]:
        h, x, delta, t, t2, fixed, fixed2, p, p2, sig, eps = map(
            R, (h, x, delta, t, t2, fixed, fixed2, p, p2, sig, eps))
        print("near" if near else "far")
        assert 1-t < 1-(h-R(".3475"))/x
        assert fixed2-p < 1-fixed2 and fixed-p2 > p2
        assert h*p > b0 and R(".817")*R(".2") > b0
        assert 1-t2 > R(1,3) and t2 < R(2,3)
        spectrum(near, True, h, x, delta, fixed2, p2, p, sig)
        i = (p2-p)*(fixed2-fixed)/(p*(fixed-p2))
        cost1 = 2*i*(30/sig + 15/(1-fixed2))
        assert cost1 < R(".004407" if near else ".004222")
        spectrum(near, False, h, x, delta, t2, R(0), R(0), eps)
        constant = integrated(delta, eps)
        amin = max(R(".2"), t-R(1, 3))
        i = (t2-t)*log_upper((t2-amin)/amin)/t
        cost2 = 2*i*(constant + 15/(1-t2))
        assert cost2 < R(".004506" if near else ".004438")
        print("twice absolute cost, fixed p and mixed",
              round_up(cost1), round_up(cost2))


def arithmetic():
    # Verify the exact rational phase identity, the gcd used at the
    # second zero frequency, and the multiplicity of nonzero k.
    N, J = 103*2, 5
    js = [j for j in range(-J, J+1) if j]
    cases = 0
    for b1,b2,c1,c2 in product((1,3,5,15),(1,3,5,15),
                               (1,7,11,77),(1,7,11,77)):
        r, q = lcm(b1,b2), lcm(c1,c2)
        counts = Counter()
        for j1,j2 in product(js,repeat=2):
            k = j1*(r//b1)*(q//c1)-j2*(r//b2)*(q//c2)
            counts[k] += 1
            g = gcd(c1,c2)
            assert gcd(q,k) <= g*gcd(c1//g,j1)*gcd(c2//g,j2)
            for a,d in ((13,17),(3,7),(1,11),(5,1)):
                lhs = R(j1*N*pow(a*b1,-1,d*c1), d*c1)
                lhs -= R(j2*N*pow(a*b2,-1,d*c2), d*c2)
                rhs = R(N*k*pow(a*r,-1,d*q), d*q)
                assert (lhs-rhs).denominator == 1
                cases += 1
        step = max((r//b1)*(q//c1),(r//b2)*(q//c2))
        assert counts[0] == 2*(J//step)
        assert max(counts.values()) <= 1+2*J//step
    print("rational phase checks", cases)


def rosser():
    # Coefficient-by-coefficient finite truth table over all hit patterns.
    primes = (29,23,19,17,13,11,7,5,3)
    cases = 0
    for upper, E in product((False,True), (500,729,730,10000,100000,5000000)):
        ps = [p for p in primes if p**(3 if upper else 2) < E]
        for bits in range(2**len(ps)):
            hit = [p for j,p in enumerate(ps) if bits >> j & 1]
            sieve = 0
            error = 0
            for choice in range(2**len(hit)):
                d = 1
                count = 0
                for i,p in enumerate(hit):
                    if not (choice >> i & 1):
                        continue
                    d *= p
                    count += 1
                    last = p
                    if count % 2 == int(upper) and d*p**2 >= E:
                        break
                else:
                    sieve += (-1)**count
                    if not count or count%2 == int(upper):
                        continue
                    small = [p for p in hit if p < last]
                    if small and d*min(small)**3 >= E:
                        error += 1
            assert sieve == int(not hit)+(1 if upper else -1)*error
            cases += 1
    print("Rosser hit patterns", cases)


def shell_parameters(h,x,delta):
    g = (3*h-1-x)/4
    assert g <= h/2-R(".25")
    theta = g-R(".0002")
    ell = x-h+delta-theta+R(".0001")
    top = x-h+R(".3475")
    beta = theta-delta+R(".3461")
    assert 0 < 2*beta < theta < ell < top < x/2
    assert top > R(".34")*x and R(".05") < x-2*ell < theta
    assert x-top-ell > beta and x-ell < 4*theta
    assert x-top > theta and top+R(".34603") < h-R(".00005")
    assert x-ell-beta+R(".34603") < h-R(".00005")
    assert 2*(x-ell+delta-h) < delta
    assert x-ell+delta-h+R(".00005") < theta
    assert theta < delta-theta and theta < R(".37124")
    assert 2*x/3+g < h and 2*(x-ell)-x < theta
    assert theta < (x-top)/2 and x-ell < x
    return theta, ell, x-top, x-ell


def shell_mass():
    # Only the two shortest limiting windows for the mass statement.
    for near,h,x,delta in [(True,R(".817"),R(".817"),R(".4945")),
                           (False,R(".87125"),one,R(".498"))]:
        theta,y,t1,t2=shell_parameters(h,x,delta)
        n = 1200
        step=(t2-t1)/n
        lower=0
        for k in range(n):
            u=t1+k*step
            w=u+step
            lo=2*w-x
            assert 0<lo<theta<u/2
            # At fixed lo < theta, (t-lo)/(t-theta) decreases in t.
            z=theta*(w-lo)/(lo*(w-theta))
            assert z>1
            # log(z) = 2 atanh((z-1)/(z+1)).
            q=(z-1)/(z+1)
            loglo=2*sum(q**i/i for i in range(1,22,2))
            lower+=(scale*x*step*loglo/(w*(x-u))).__floor__()
        lower=R(lower,scale)
        assert lower > R(".01407" if near else ".01440")
        print("minimal-window shell theta, Y exponent, mass lower",theta,y,lower)
    for h in [R(".817"),R(".826")]:
        shell_parameters(h,h,R(".4945"))
    for h,x in product((R(".87125"),R(".895")),(R(".975"),one)):
        shell_parameters(h,x,R(".498"))
    p1,p2,q1,q2=map(R,(".140",".153",".392",".423"))
    assert R(".9995")-p2-q2>q2
    assert R(".8715")-p1-q1<R(".3475")
    assert q2+R(".448")<R(".87125")-R(".0002")
    assert p2 < R(".1532375")
    assert R(".8715")-p1-q1 < R(".340")
    assert R(".8715")-p1-q1 < R(".498")-R(".154")
    low=R(".9995")*(p2-p1)*(q2-q1)/(p2*q2*(1-p1-q1))
    assert low>R(".013")
    print("second-region mass lower",low)


def small_integer_checks():
    # Exact check of the inverse identity when a has only a tiny smooth
    # cofactor apart from its large primes. No asymptotic input.
    tiny = (1,2,3,4,5,6,7,8,9,10)
    big = (101,103,107,109)
    count=0
    def mobius(n):
        d=2
        sign=1
        while d*d<=n:
            if n%d==0:
                n//=d
                sign=-sign
                if n%d==0:
                    return 0
            d+=1
        return sign if n==1 else -sign
    for v,mask in product(tiny,range(1,16)):
        m=v
        countbig=0
        for j,p in enumerate(big):
            if mask>>j&1:
                m*=p
                countbig+=1
        for cut in (10,27,55,100):
            z=mobius(m)
            for k in range(1,cut+1):
                if m%k==0:
                    z+=sum(mobius(d)*mobius(k//d) for d in range(1,k+1) if k%d==0)
            assert z == (1+(-1)**countbig)*mobius(v)
            count+=1
    print("tiny cofactor identities",count)


def shell_identity():
    # Finite model of (25)-(28), then regroup exactly the residual
    # terms for a fixed marker with threshold B on the product p*q.
    left, right, X, Y, T, V, B = 60000, 65000, 220, 100, 7, R(5, 2), 300
    assert 1<V**2<T<Y<X and X*X<left and right<T*Y*Y
    assert left>V*X*Y and right<T**4*Y
    assert right<B*X and right<B*Y*V
    factors = [[] for _ in range(right+1)]
    mu = [1]*(right+1)
    for p in range(2, right+1):
        if not factors[p]:
            for m in range(p,right+1,p):
                factors[m].append(p)
                mu[m]*=-1
            for m in range(p*p,right+1,p*p):
                mu[m]=0

    def divisors(m):
        # m is squarefree throughout this test.
        d=[1]
        for p in factors[m]:
            d+=[p*t for t in d]
        return d

    def inv(a):
        return mu[a]+sum((-2)**len(factors[j]) for j in divisors(a) if Y*j<=a)

    def log_coeff(m,cut):
        # Independently expand log_* U from the ordered partitions.
        ds=divisors(m)
        hist={1:1}
        total=R(0)
        for i in range(1,len(factors[m])+1):
            hist={d:sum(hist.get(d//e,0) for e in ds if 1<e<cut and d%e==0)
                  for d in ds}
            total+=R((-1)**(i+1)*hist[m],i)
        return total

    samples=Counter()
    for m in range(left+1,right+1):
        if not mu[m]:
            continue
        samples["squarefree"]+=1
        band=[r for r in divisors(m) if Y<=r<X]
        if not band:
            continue
        samples["band"]+=1
        linear=double=leftover=0
        for r in band:
            a=m//r
            linear+=inv(a)
            for s in band:
                if a%s==0:
                    double+=(-2)**len(factors[a//s])
            v=1
            for p in factors[a]:
                if p<=T:
                    v*=p
            if v<V and a//v>B:
                leftover+=inv(a)
                if inv(a):
                    samples["v="+str(v)]+=1
        assert 2*(log_coeff(m,X)-log_coeff(m,Y)) == 2*linear-double
        paired=0
        for p,q in product(factors[m],repeat=2):
            if T<p<q<Y and p*q>B:
                b=m//(p*q)
                paired+=2*sum(mu[v] for v in divisors(b) if v*Y<=b)
        assert paired==leftover
    assert samples["v=1"]>0 and samples["v=2"]>0
    print("full shell checks",dict(samples))


def cubic_tables():
    # x=1,h=.87125 maximize the lower endpoint and minimize the upper
    # endpoint, the enlarged endpoint, and both widths.
    h = R(".87125")
    x = R(1)
    top = x-h
    for kind,ds,ss in [("Weil",".4355","0"),("Weil",".4255",".020"),
                       ("FKM",".4426","0"),("FKM",".4340",".020"),
                       ("FKM",".4325",".0235")]:
        d=R(ds)
        s=R(ss)
        a=4*(d+top)-2*x+s
        b=2*x-2*s-3*(d+top)
        u=b+top
        margins=[d-a,b-a,b]
        if kind=="Weil":
            margins.append(u-d)
        else:
            margins.extend([u-R(".346"),u-a-R(".095")])
        assert min(margins) >= R(".0004")
        assert 2*s < 2*h-x-R(".695")
        print(kind,d,s,"a,b,expanded",a,b,u,"least gap",min(margins))
        for i in range(257):
            lam=top*i/256
            lo=4*(d+lam)-2*x+s
            hi=2*x-2*s-3*(d+lam)
            for real in ((d,) if kind=="Weil" else
                         (max(0,a+R(".0001")),min(d,u-R(".0001")))):
                w=min(real,max(R(0),real-lam,(lo+hi)/2))
                assert R(0) <= real-w <= lam
                assert lo < w < hi


def cubic_fourier():
    checks=0
    for p in (3,5,7,11,13):
        for a,h in product(range(1,p),range(p)):
            # p(p-1) times the transformed local kernel, subtract the
            # claimed right side in the cyclotomic group algebra.
            c=Counter()
            for z in range(1,p):
                c[h*z % p]+=1
                for r,t in product(range(1,p),repeat=2):
                    c[(r+t+a*z*pow(r*t,-1,p)+h*z)%p]+=p-1
            if h:
                c[0]+=p
                for r in range(1,p):
                    c[(r-a*pow(h*r,-1,p))%p]-=p*(p-1)
            assert len({c[i] for i in range(p)}) == 1
            checks+=1
    print("cubic local Fourier checks",checks)
    bins=0
    for y0,c0 in product((2,3,5,8,21),(1,2,7)):
        for n in range(1,y0+1):
            for c in range(c0,2*c0):
                indices=Counter(n*y**3*c//(y0**3*c0) for y in range(y0,2*y0))
                assert max(indices) < 16*n
                assert max(indices.values()) <= 1+R(y0,3*n)
                bins+=1
    print("fixed-c cubic bin checks",bins)


def sparse_frequency():
    # Keep exact signs in the two-frequency determinant.  The zero
    # determinant is handled separately in the analytic estimate.
    checked = 0
    for h,j in product((5,11,16),(1,3,5)):
        for t in (1,2,3,6,19):
            count=0
            weighted=0
            for u,v in product(range(h,2*h),repeat=2):
                for a,b in product(range(-j,j+1),repeat=2):
                    if a and b and 0 < abs(a*v-b*u) <= t:
                        count+=1
                        weighted+=gcd(u,a)*gcd(v,b)
            assert count <= 32*t*h*j
            harmonic=sum(R(1,i) for i in range(1,min(2*h,j+1)))
            assert weighted <= 32*t*h*j*harmonic**2
            checked+=1
    print("short nonzero determinant windows", checked)
    p1,p2,q1,q2 = map(R,(".154",".1625",".373",".378"))
    d=R(".456")
    h=R(".87125")
    theta_max=(3*R(".8715")-1-R(".9995"))/4-R(".0002")
    assert p1 > theta_max+R(".0002")
    assert p1+q1 > R(".8715")-R(".498")+theta_max-R(".0001")
    assert p2+2*q2 < R(".9995")
    assert q2+d < h
    assert 2*(p2+q2+d-h)<d
    gain = (h-q2-d)/2
    first=2*p2+1-3*h/2
    second=p2+R(".25")-h/2
    assert max(first,second)<gain and gain-first == R(".0005")
    mass=R(".9995")*(p2-p1)*(q2-q1)/(p2*q2*(1-p1-q1))
    assert mass>R(".0014")
    print("sparse mixed gain, two old costs, mass lower",gain,first,second,mass)


def ratio_bins():
    p1,p2,t1,t2 = map(R,(".154",".184",".527",".537"))
    h=R(".87125")
    d=R(".456")
    theta_max=(3*R(".8715")-1-R(".9995"))/4-R(".0002")
    assert t1 > R(".8715")-R(".498")+theta_max-R(".0001")
    assert 2*t2-p1 < R(".9995")
    assert 2*(t2+d-h) < d
    for u,t in product([p1,p2],[t1,t2]):
        v=t-u
        gain=(h-v-d)/2
        nu=h-v-d-R(".0002")
        assert 0<nu<R(".9995")-R(".8715")
        assert nu<2*gain
        first=2*u+1-3*h/2-nu/2-gain
        second=u+R(".25")-h/2+nu/2-gain
        assert first < R("-.001") and second < R("-.001")
    mass=R(".9995")*(p2-p1)*(t2-t1)/(p2*(t2-p1)*(1-t1))
    assert mass>R(".008")
    print("binned mixed rectangle, mass lower", mass)
    # The larger region uses the additional holomorphic estimate (40a).
    cap,t2,x=map(R,(".722",".565",".9995"))
    assert 2*t2-p1==R(".976") and 2*(t2+d-h)<d
    for t in (t1,t2):
        for u in (p1,cap-t):
            v=t-u
            gain=(h-v-d)/2
            nu=h-v-d-R(".0002")
            assert 0<nu<min(x-R(".8715"),2*gain)
            assert u<v and v<R(".473")
            first=2*u+1-3*h/2-nu/2-gain
            second=u+R(".25")-x/2+nu-gain
            assert first==u+t-R(".722025") and first<0
            assert second==3*u/2-t/2-R(".042325") and second<0
    area=((cap-t1-p1)**2-(cap-t2-p1)**2)/2
    mass=x*area/((cap-t1)*(t2-p1)*(1-t1))
    assert mass>R(".022")
    print("binned mixed trapezoid, mass lower",mass)
    # Far Type II uniform conditions. Check bounds for both possible
    # terms of the small-phase maximum and the unrestricted-frequency gap.
    d0,d1,a,b = map(R,(".37124",".3978",".27119",".47131"))
    k,z=R(".2575"),R(".12875")
    threshold=R(".5")+z/2-k
    assert threshold == R(".306875")
    assert R(".3067")-threshold+R(".000025")<0
    assert R(".4998")<R(".5")
    assert 2*R(".3067")+b-3*d0-R(".015")<0
    assert 2*R(".3067")/3<R(".37125")
    assert b-d0<z
    y=R(".084")
    center=R(".37125")
    assert y+R(".0001")<z
    assert 3*y+d1-center-threshold+R(".000005")<0
    assert 5*y+R(".0001")<R(".5")
    assert 9*y+R(".0001")-2*center-R(".015")<0
    assert 2*(y+d1-center)<center
    # A specific support with two equal-scale small prime factors.
    y=d1-R(".27116")
    delta=b-d1
    nu=delta-R(".00005")
    q=3*y
    a0=q-R(".5")-delta/2
    high=a0+k-z/2-nu/2
    low=a0+nu+(R(".5")-q)/2+max(R(0),q-(b-a)-2*z)/2
    assert high==R("-.00044") and low==R("-.023335")
    print("far Type II binned example high, low",high,low)


def simultaneous_bins():
    # The two class restrictions of section 12.  The derivative of
    # e*y^3/(E*Y^3) in y on this box is at least 3/Y.
    checks=0
    for c,Y,E in product((1,3,5,7,13,15,21,35), (35,99,215), (1,3,5)):
        roots=Counter(pow(y,3,c) for y in range(c) if gcd(y,c)==1)
        jmax=Y//c
        for J in sorted({1,max(1,jmax//2),jmax}):
            for e in range(E,2*E):
                if gcd(e,c)!=1:
                    continue
                bins=Counter()
                for y in range(Y,2*Y):
                    if gcd(y,c)!=1:
                        continue
                    t=pow(e*y**3,-1,c)
                    j=(J*e*y**3)//(E*Y**3)
                    assert 0<=j<16*J
                    bins[t,j]+=1
                assert max(bins.values())<=max(roots.values())*(1+R(Y,3*J*c))
                checks+=1
    print("simultaneous arithmetic and real bin checks",checks)
    for ds,ss,expected in [
        (".4426","0",(".00055",".0185",".1653")),
        (".434",".020",(".00075",".0015",".1425")),
        (".4321",".0235",(".00355",".0005",".1393"))
    ]:
        d,s=R(ds),R(ss)
        lam=R(".12875")
        a=4*(d+lam)-2+s
        b=2-2*s-3*(d+lam)
        eps=R(".0001")
        margins=(b-a,b+lam-a-2*(R(".498")-d),b+lam+d-R(".692"))
        assert margins==tuple(map(R,expected))
        assert min(margins)>eps and b>0 and d-a>eps
        assert 4*(R(".37124")+lam)-2+s+eps>0
        print("ordinary Weil with common factor",d,s,*margins)


def complete_correlations():
    # Exact (47) at a prime.  Vectors are integer coefficients modulo
    # X^p-1.  At a primitive p-th root, constant vectors evaluate to 0.
    # Each kernel is scaled by p(p-1). The unit A is 1 by substitution.
    for p in (3,5,7,11,13):
        def corr(a,b):
            out=[0]*p
            for i,j in product(range(p),repeat=2):
                out[(i-j)%p]+=a[i]*b[j]
            return out
        kernel=[[0]*p for _ in range(p)]
        for z in range(1,p):
            kernel[z][0]=1
            for r,s in product(range(1,p),repeat=2):
                kernel[z][(r+s+z*pow(r*s,-1,p))%p]+=p-1
        total=[0]*p
        for B in range(1,p):
            base=[corr(kernel[z],kernel[B*z%p]) for z in range(p)]
            for k in range(p):
                val=[sum(base[z][(j-k*z)%p] for z in range(p))
                     for j in range(p)]
                squared=corr(val,val)
                total=[x+y for x,y in zip(total,squared)]
        expected=(p*(p-1))**4*p*(p-R(p,p-1))**2
        assert expected < (p*(p-1))**4*p**3
        total[0]-=expected
        assert len(set(total))==1
    print("exact additive Parseval, scaled local kernels",5)

    # Check the CRT factors including the e, y and y' contributions,
    # both signs of a dual frequency, and non-coprime y,y'.
    N=2*103
    cases=0
    common=0
    for c,y,yp in product((3,5,15,21),(7,11,35,55,77,143),(7,11,35,55,77,143)):
        if gcd(c,y*yp)!=1:
            continue
        g=gcd(y,yp)
        m=lcm(y,yp)
        P=c*m
        assert P==lcm(c*y,c*yp)==c*y*yp//g
        for sign,j in product((-1,1),(-3,1,15,22)):
            jp=j*pow(m,-1,c)%c
            jm=j*pow(c,-1,m)%m
            assert (R(j,P)-R(jp,c)-R(jm,m)).denominator==1
            for v,e in ((y,2),(yp,4)):
                for block,other in ((c,v),(v,c)):
                    A=sign*pow(e*other**3,-1,block)
                    for p in (3,5,7,11,13):
                        if block%p==0:
                            raw=N*sign*pow(e*(c*v//p)**3,-1,p)
                            factored=N*A*pow(block//p,-3,p)
                            assert (raw-factored)%p==0
            cases+=1
            common+=int(g>1)
    assert 0<common<cases
    print("CRT multiplicative and additive factors",cases,common)

    # Count pairs where k' depends on y'.  Hold c,y,e,e' fixed before
    # projecting the existing k sum.  Include k'=0 and large g.
    checked=zero=large=0
    for c in (3,5,7,15,21):
        roots=max(Counter(pow(z,3,c) for z in range(c) if gcd(z,c)==1).values())
        for J in (1,3,5):
            Y=37*J
            K=8*c
            assert Y>=J*c and K>=c
            for y in range(Y,2*Y,7):
                if gcd(y,c)!=1:
                    continue
                mult=Counter()
                for yp in range(Y,2*Y):
                    if gcd(yp,c)!=1 or J*y**3//Y**3!=J*yp**3//Y**3:
                        continue
                    g=gcd(y,yp)
                    B=pow(yp,-3,c)
                    mi=pow(lcm(y,yp),-1,c)
                    for k in range(1,K//g+1):
                        kp=k*mi%c
                        mult[g,B,kp]+=1
                        zero+=int(kp==0)
                        large+=int(g>R(Y,J))
                for (g,B,kp),count in mult.items():
                    assert count<=roots*(1+R(Y,3*J*g*c))*(1+R(K,g*c))
                    checked+=1
    assert checked and zero and large
    print("multiplicity of variable k' after CRT",checked,zero,large)


def averaged_boundaries():
    d0,d1,smax=map(R,(".37124",".4427",".02375"))
    assert 7*d1>R("3.09875")
    assert R("1.61375")-2*smax-3*d1>R(".238")
    assert d0-R(".2406")-smax>R(".10")
    assert R(".5019")-d1-2*smax>R(".011")
    assert R(".12875")-(R(".498")-d0)>R(".0002")
    for d,s in [(R(".4426"),R(0)),(R(".434"),R(".020")),
                (R(".4325"),R(".0235"))]:
        lam=R(".12875")
        a=4*(d+lam)-2+s
        b=2-2*s-3*(d+lam)
        eps=R(".0001")
        r=b+lam-eps
        real_min=r-(R(".498")-d)
        cmax=d-real_min
        assert cmax==R(".36935")-b
        assert r>R(".346") and real_min>a+eps
        assert a+eps-cmax==d-R(".2405")-s
        assert 1-2*d-2*lam-s+a+eps-cmax==R(".5020")-d-2*s
        assert R(".5020")-d-2*s>=R(".0225")
        for i in range(257):
            freq=lam*i/256
            for size in (real_min,r):
                w=max(a+eps,size-freq)
                assert 4*(d+freq)-2+s<w<2-2*s-3*(d+freq)
                assert 0<=size-w<=freq
                assert min(w,1-2*d-2*freq-s+w)>d-size
        print("averaged Weil",d,s,real_min,cmax)


def full_support_bands():
    # The largest scale lambda=x-h is the worst for each inequality
    # in (50).  The two first examples deliberately stop below x-h.
    for row in [
        (".498","1",".0734","0",".0002"),
        (".498",".9995",".063",".0235",".0005"),
        (".4945",".8654","0","0",".0001"),
        (".498","1",".0734","0",".0002")
    ]:
        top,x,lam,s,gap=map(R,row)
        assert 4*x-7*(top+lam)-3*s==gap
        assert top+lam+s<x-R(".346")
        for d in (R(".37124"),top):
            a=4*(d+lam)-2*x+s
            b=2*x-2*s-3*(d+lam)
            assert d-a>(d-lam+s)/2>0
            assert b>(d+lam-s)/2>0
            assert b+lam-a-2*(top-d)==gap+5*(top-d)+lam
            assert b+lam+d>R(".692")
            assert b+lam>max(a,0)+2*(top-d)
        print("whole-support packet",top,x,lam,s,gap)
    assert R(".692")-2*R(".498")+R(".37124")>0
    assert 1-R(".9266")==R(".0734")
    assert (3+7*R(".498"))/7<R(".9266")
    assert 7*R(".4945")/4<R(".8654")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    arithmetic()
    rosser()
    contraction()
    windows()
    shell_mass()
    small_integer_checks()
    shell_identity()
    cubic_tables()
    cubic_fourier()
    sparse_frequency()
    ratio_bins()
    simultaneous_bins()
    complete_correlations()
    averaged_boundaries()
    full_support_bands()
