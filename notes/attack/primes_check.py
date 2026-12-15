"""Rational endpoint and exact finite local checks for primes.md. Python >= 3.9."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import gcd, lcm


def check(ok):
    if not ok:
        raise ValueError("check failed")


def table():
    for name, x, h, low, hi, c0, c1, top, expected in [
        ("near", ".817", ".817", ".40849", ".441", ".405", ".406", ".4945",
         ("-.001683", "-.134366", "-.0005", "-.067683")),
        ("far", "1", ".87125", ".37124", ".4115", ".368", ".370", ".498",
         ("-.00025", "-.0985", "-.000375", "-.01775")),
    ]:
        x, h, low, hi, c0, c1, top = map(F, (x, h, low, hi, c0, c1, top))
        a = h-F(".501")*x
        b = h-x/2
        check(low > c1 and c0 < c1)
        z = x-h
        y = hi-c0
        bounds = (c1-a, 3*c1/2+2*y-2*a, (12*hi-5*c0-7*h+3*x)/2,
                  c1/2-a+2*max(F(0),hi+y-b))
        check(bounds == tuple(map(F,expected)) and max(bounds) < 0)
        balanced = (13*b+z)/12
        check(b/2-b+2*(2*balanced-2*b) < 0)
        gap = (12*top-13*b-z)/2
        check(gap == F(".31175" if name == "near" else ".5105"))
        print(name,"bounds",*bounds,"balanced",balanced,"top gap",gap)
    # A lower Darboux sum, log(1.495) = 2 atanh(99/499).
    w = F(99,499)
    check(2*(w+w**3/3) > F(".4"))


def actual():
    for name, lower, width, delta, low, hi, c0, c1 in [
        ("near", (".32202", ".045", ".038", ".018", ".0179"),
         ".00001", ".4945", ".40849", ".441", ".405", ".406"),
        ("far", (".324", ".045", ".042"), ".0001",
         ".498", ".37124", ".4115", ".368", ".370"),
        ("both", (".324", ".045", ".042"), ".0001",
         ".4945", ".40849", ".4115", ".368", ".370"),
    ]:
        width, delta, low, hi, c0, c1 = map(F, (width,delta,low,hi,c0,c1))
        u = tuple(map(F,lower))
        v = tuple(x+width for x in u)
        k = len(u)
        check(k % 2 == 1 and all(v[i+1] < u[i] for i in range(k-1)))
        check(v[1] < F(".095") < u[0] and v[0] < F(".33"))
        check(low < sum(u) <= sum(v) <= hi)
        j = 3 if name == "near" else 2
        check(c0 <= sum(u[:j]) < sum(v[:j]) <= c1)
        check(all(sum(v[:i])+2*v[i-1] < delta for i in range(2,k,2)))
        check(sum(u)+3*u[-1] > delta)
        print(name,"support",sum(u),sum(v),"exclusion gap",sum(u)+3*u[-1]-delta)


def local():
    # Multiply the single-prime kernel by p. Equality at a primitive pth
    # root of unity is equivalent to a constant coefficient difference.
    count = 0
    for p in (3,5,7,11,13):
        for a,n,h in product(range(1,p),range(1,p),range(p)):
            c = Counter()
            for m in range(p):
                c[h*m % p] += p*((a-m*n) % p == 0)-1
            if h:
                c[h*a*pow(n,-1,p) % p] -= p
            check(len({c[i] for i in range(p)}) == 1)
            count += 1
    print("local Fourier cases",count)


def collisions():
    yy = [3,5,7,11,13,15,17,19,21,23,29,31,33,35]
    eq = ne = 0
    for y1,y2 in product(yy,repeat=2):
        g = gcd(y1,y2)
        D = lcm(y1,y2)
        for j in (1,3,5,7,9,11,13,15,17):
            if gcd(j,y1*y2//g**2) != 1:
                continue
            f = F(j,D)
            check(g % (D//f.denominator) == 0)
            for y3,y4 in product(yy,repeat=2):
                k = gcd(y3,y4)
                E = lcm(y3,y4)
                for h in (1,3,5,7,9):
                    if gcd(h,y3*y4//k**2) != 1:
                        continue
                    z = j*E-h*D
                    if z == 0:
                        check(E%f.denominator == 0 and E//f.denominator <= k)
                        eq += 1
                    else:
                        c = 37*41
                        t = (j*pow(D,-1,c)-h*pow(E,-1,c)) % c
                        check(gcd(z,c) == gcd(t,c))
                        ne += 1
    print("frequency pairs",eq,"equal",ne,"distinct")


def spectrum():
    kap = F(".2575")
    p = F(".3699")
    for residue in (F(".0559"), F(".048")):
        q = 4*residue
        old = q-F(".5")+max(kap,F(".5")-q)/2+max(kap,q)/2
        check(old < 0)
        print("old D1",residue,old)
    xlo=(F(".87125")-F(".3905"))/F(".501")
    check(xlo>F(".9595") and F(".499")*F(".9595")-F(".3905")>F(".088"))
    check(F(".4248")-F(".0559")==F(".3689"))
    check(F(".4254")-F(".0555")==p and p+F(".0204")==F(".3903"))
    q=4*(F(".0559")+F(".0204"))
    check(q==F(".3052") and 2*(p+q/2-F(".37125"))<F(".37125"))
    large=q+F(".5")+p/2+F(".75")-2*F(".87125")
    small=q-F(".5")+max(F(".0405"),F(".5")-q)/2+max(F(".0405"),q-F(".176"))/2
    check(large==F("-.00235") and small<F("-.032"))
    print("new D1",large,small)
    for a,b,z in [(F(".4085"),F(".4085"),F(0)),(F(".37125"),F(".37125"),F(".12875"))]:
        kap=1-a-b
        q=F(".25") if not z else F(".306875")
        large=q-F(".5")-z/2+kap
        small=q-F(".5")+max(kap-2*z,F(".5")-q)/2+max(kap-2*z,q-2*z)/2
        check(max(large,small)==0)
        print("new D1 continuous endpoint",a+q/4)


def log_upper(num,den):
    t=F(num-den,num+den)
    check(0<t<1)
    return 2*(sum(t**j/j for j in range(1,20,2))+t**21/(21*(1-t*t)))


def costs():
    scale=16000    # 400 intervals for each smaller prime
    unit=10**18
    total=0
    for i in range(640,1040):
        for j in range(i,1040):
            if 2*j-(i+1)>1152: # .072
                continue
            # Cell area 1/scale**2 divided by (i/scale)*(j/scale).
            # Remaining product is .004/(.0726*(.4214-(i+j+2)/scale)).
            n=unit*40*scale*10000
            d=726*(4214*scale-10000*(i+j+2))*i*j
            check(d>0)
            total+=(n+d-1)//d
    mass=F(total,unit)
    check(mass<F(".015517"))
    print("core inverse mass",mass)
    for t1,t2,level,budget in [
        (F(".499"),F(".501"),F(".0232"),F(".00449")),
        (F(".4998"),F(".5002"),F(".0240"),F(".00087"))]:
        log=log_upper(t2-F(".2"),F(".2"))
        check(log<F(".409"))
        l=(t2-t1)*log/t1
        j=l/(1-t2)
        check(t2+level<=F(".87125")-F(".347"))
        cost=2*mass*(2*l/level+j)
        check(cost<budget)
        print("signed core cost less than",budget,"upper rounded x1e12",
              (cost.numerator*10**12+cost.denominator-1)//cost.denominator)


def log_two_lower():
    return 2*sum(F(1,3)**j/j for j in range(1,26,2))


def improved():
    # Common denominator 80000. Side-prime cells have width 5 units.
    # The total exponent cell has width 40 units, with 8 such layers.
    unit=10**19
    bad=good=cover=0
    for i in range(640,1040):
        for j in range(i,1040):
            if 2*j-(i+1)>1152:
                continue
            for k in range(8):
                t=33712+40*k
                end=t+40
                common=i*j*(t-5*(i+j+2))
                low_delta=39840-end
                low_cover=6080-5*(j+1)
                goodspan=max(0,min(end,29600+5*(j+1))-t)
                badspan=max(0,end-max(t,29600+5*j))
                den=common*low_delta
                den2=common*low_cover
                check(min(den,den2)>0 and 40<=goodspan+badspan<=45)
                good+=(goodspan*80000*unit+den-1)//den
                bad+=(badspan*80000*unit+den-1)//den
                cover+=(goodspan*80000*unit+den2-1)//den2
    bad,good,cover=F(bad,unit),F(good,unit),F(cover,unit)
    print("mass x1e10 rounded up",*((a*10**10).__ceil__() for a in (bad,good,cover)))
    for t1,t2,level,budget in [
        (F(".499"),F(".501"),F(".0232"),F(".00297")),
        (F(".4998"),F(".5002"),F(".0240"),F(".000576"))]:
        l=j=0
        step=(t2-t1)/32
        for i in range(32):
            t=t1+i*step
            value=step*log_upper(t+step-F(".2"),F(".2"))/t
            l+=value
            j+=value/(1-t-step)
        crude=2*l/level
        cost=2*((crude+j)*bad+((1-log_two_lower())*crude+j)*good+j*cover)
        check(cost<budget)
        print("improved x1e12 rounded up",(cost*10**12).__ceil__())
    # A >= .407. The bound is checked at Q=.26 and rho=.406.
    q=F(".26")
    check(q+F(".5")+F(".406")/2+F(".75")-2*F(".87125") < 0)
    check(q/2-F(".25")+F(".12875")/2<0)
    check(q-F(".25")-(F(".87125")/2-F(".406"))/2<0)
    # A < .407, rho <= .370. Q=.304.
    xlo=F(".9266")
    check((F(".87125")-F(".407"))/F(".501") > xlo)
    check(F(".499")*xlo-F(".407")>F(".055"))
    q=F(".304")
    check(q+F(".5")+F(".370")/2+F(".75")-2*F(".87125")<0)
    check(q-F(".5")+max(1-xlo,F(".5")-q)/2+max(1-xlo,q-F(".110"))/2<0)
    check(2*(F(".406")+2*F(".065")-F(".37125")) < F(".37125"))


if __name__ == "__main__":
    table()
    actual()
    local()
    collisions()
    spectrum()
    costs()
    improved()
