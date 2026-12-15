"""Finite identities and inward rounding for adaptive.md. Python 3.9+.
No numerical assumption about cancellation in Kloosterman sums is made.
"""
from fractions import Fraction as F
from math import gcd, prod
from itertools import combinations, product


def verify(test, *where):
    if not test:
        raise ArithmeticError(where)


def modal_choice():
    # Additive prime exponents in small integer units.
    ncases = 0
    for cap in (11, 13, 16):
        for ps in combinations(range(1,18),6):
            small = [p for p in ps if p <= 4]
            big = [p for p in ps if p > 4]
            def optimum(B):
                return max(t for i in range(len(B)+1)
                           for A in combinations(B,i)
                           if (t:=sum(A)) <= cap)
            trial = optimum(big)
            for p in reversed(small):
                if trial + p <= cap:
                    trial += p
            check = optimum(ps)
            verify(0 <= check-trial < 4, ps, trial, check)
            ncases += 1
    print("Divisor selection:", ncases)


def average_zero():
    ncases = 0
    for c1,c2 in product(range(1,36), repeat=2):
        g = gcd(c1,c2)
        q = c1*c2//g
        for J in (1,4,7):
            K = (c1+c2)*J//g
            B = 1+2*J*g//max(c1,c2)
            full = sum(gcd(q,abs(k)) for j,r in product(range(-J,J+1),repeat=2)
                       if j*r and (k:=(j*c2-r*c1)//g))
            divisor_count = sum(q % d == 0 for d in range(1, q+1))
            verify(full <= 2*B*K*divisor_count, c1,c2,J)
            ncases += 1
    print("Second zero mode with multiplicities:",ncases)


def finite_identity():
    # Work in the convolution algebra through M with exact rational entries.
    M = 721
    pairs = [(a,b,a*b) for a in range(1,M+1)
             for b in range(1,M//a+1)]
    unit = [0,1]+[0]*(M-1)
    one = [0]+[1]*M
    mu = unit.copy()
    for j in range(1,M+1):
        for k in range(2*j,M+1,j):
            mu[k] -= mu[j]
    def mul(f,g):
        ans=[0]*(M+1)
        for a,b,ab in pairs:
            ans[ab] += f[a]*g[b]
        return ans
    def logstar(U):
        base = U.copy()
        base[1] -= 1
        power = unit
        ans = [0]*(M+1)
        for i in range(1,M.bit_length()):
            power = mul(power,base)
            ans = [y + F((-1)**(i-1)*z,i) for y,z in zip(ans,power)]
        return ans
    target = logstar(one)
    ncases = 0
    for X in range(3,14):
        J = [int(n>=X) for n in range(M+1)]
        U = [u-j for u,j in zip(one,J)]
        right = logstar(U)
        step = [0]*(M+1)
        term = mu
        for i in range(1,9):
            step = [y+F(z,i) for y,z in zip(step,term)]
            term = mul(mul(term,mu),J)
        verify([a+b for a,b in zip(right,mul(step,J))] == target, X)
        ncases += M
    print("Convolution logarithm:",ncases)


def mass():
    scale = 10**18
    total = count = 0
    h = 50  # 50 / 10^6
    for a in range(252000+h,271801,h):
        t3 = 494500-a
        for u in range(158200,408600-a+2*h-1,-h):
            verify(a-h + u-h >= 408600, a,u)
            if 2*t3 <= 3*u:
                continue
            total += scale*2*(2*t3-3*u)*h*h//(3*a*u*u)
            count += 1
    bottom = F(total,scale)
    factor = 3*F(56,100)/F(8601,100000)
    verify(bottom > F("0.00024784638"))
    verify(factor*bottom > F(".00484"))
    # exp(-EulerGamma) > 0.56 via H_256-log(256) and log(1/.56).
    # log(256/.56) = 8 log 2 + log(25/14), atanh series from below.
    def loglower(q):
        r=(q-1)/(q+1)
        return sum(2*r**k/k for k in range(1,41,2))
    verify(sum(F(1,n) for n in range(1,257))
           < 8*loglower(F(2))+loglower(F(25,14)))
    print("Inward grid:",count,"integral >=",bottom)
    print("Harmonic coefficient mass / B exceeds",
          (factor*bottom*10**10).__floor__(), "/ 10^10")


def corners():
    for h,x,lo,cap in [(".817",".817",".40849",".1583"),
                       (".87125","1",".37124",".1532375")]:
        h,x,lo,cap = map(F,(h,x,lo,cap))
        g = min((3*h-1-x)/4,h/2-F(1,4))-F(".0002")
        top = x-h+F(".3464")
        verify(g == cap)
        verify(2*top < x)
        print("g",g,"floor on log_N X_v",x-h+lo-g+F(".0003"),
              "ceiling",top)
    verify(F(".2718")+F(".0004") < F(".817")/3)


if __name__ == "__main__":
    corners()
    mass()
    modal_choice()
    average_zero()
    finite_identity()
