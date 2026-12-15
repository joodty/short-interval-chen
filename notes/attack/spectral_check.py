"""Exact arithmetic checks for spectral.md, Python 3.9+, standard library.

The phase comparisons are in Q/Z or the group algebra Z[Z/qZ].
The spectral estimates, limits and asymptotic error terms are not automated.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod


def check(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def divisors(ps):
    return [(prod(sub), (-1)**k)
            for k in range(len(ps)+1) for sub in combinations(ps,k)]


def zero_frequency():
    count = 0
    for v,mu in divisors((3,5,7,11,13,17,19)):
        ds = divisors([p for p in (3,5,7,11,13,17,19) if v%p==0])
        for a in [*range(1,1000),v]:
            coeff=sum(mu*mus for s,mus in ds if gcd(a,s)==1)
            check(coeff == mu*(a%v==0), (a,v))
            count += 1
    print("Combined zero frequency:",count)


def greedy():
    # Integers in 0.005 units; marker already placed if present.
    count,high = 0,0
    for delta in (99,100):
        for marker in (0,20,41,57,69):
            for length in range(1,6):
                for logits in combinations(range(4,20,2),length):
                    exps = ([marker] if marker else [])+list(reversed(logits))
                    if sum(exps)>delta:
                        continue
                    if any(sum(exps[:i])+2*exps[i-1]>delta
                           for i in range(2,len(exps)+1,2)):
                        continue
                    for bits in product((0,1),repeat=len(exps)):
                        keep=[i for i,b in enumerate(bits) if b]
                        sigma=sum(exps[i] for i in keep)
                        d=0
                        for i in keep:
                            if i>0 or not marker:
                                check(sum(exps[j] for j in keep if j<=i)+exps[i]<=delta)
                            if d+exps[i]<=69:
                                d+=exps[i]
                        count+=1
                        if sigma>69:
                            high+=1
                            check(sigma-69<=sigma-d<=delta-69)
    check(high>0)
    print("Deleted prefix and greedy split:",count,"high:",high)


def ratios():
    count=0
    N=64
    for c1,c2 in product(range(3,36,2),repeat=2):
        g=gcd(c1,c2)
        q=lcm(c1,c2)
        J=11
        freq=[i for i in range(-J,J+1) if i]
        mult=Counter()
        for j1,j2 in product(freq,repeat=2):
            k=(j1*c2-j2*c1)//g
            mult[k]+=1
            d=1+abs(j1+j2)%13
            a=1+abs(7*j1+j2)
            if gcd(a,d*q)>1:
                continue
            lhs=(j1*N*pow(a,-1,d*c1)*(q//c1)
                 -j2*N*pow(a,-1,d*c2)*(q//c2))
            check((lhs-N*k*pow(a,-1,d*q))%(d*q)==0)
            check(j1*(q//c1)-j2*(q//c2)==k)
            count+=1
        step=max(c1,c2)//g
        check(mult[0]==2*(J//step))
        check(max(mult.values())<=1+2*J//step)
    print("Merged residue and real phases:",count)


def finite_completion():
    # Sum over all additive frequencies. Every nonconstant residue sum
    # is a multiple of 1+z+...+z^(Q-1).  Prime Q is used in this test;
    # an independent composite check uses Ramanujan sums below.
    for q in [3,5,7,11,13,17,19]:
        for n in [0,1,2,3,14,77,91]:
            for a in range(q):
                coeff=Counter((n*pow(z,-1,q)+h*(z-a))%q
                              for z in range(1,q) for h in range(q))
                if a:
                    coeff[n*pow(a,-1,q)%q]-=q
                check(len({coeff[i] for i in range(q)})==1)
    count=0
    def mu(x):
        sign=1
        for p in range(2,x+1):
            if x%p==0:
                sign=-sign
                x//=p
                if x%p==0:
                    return 0
            if x==1:
                break
        return sign
    for Q in range(2,101):
        # Apply the field trace to the finite transform. The traced
        # roots of unity are integer Ramanujan sums.
        lookup=[sum(d*mu(Q//d) for d in range(1,Q+1) if Q%d==0 and t%d==0)
                for t in range(Q)]
        for n in range(-40,41):
            a=(2*n+5)%Q
            lhs=sum(lookup[(n*pow(z,-1,Q)+h*(z-a))%Q]
                    for z in range(Q) if gcd(z,Q)==1 for h in range(Q))
            rhs=Q*lookup[n*pow(a,-1,Q)%Q] if gcd(a,Q)==1 else 0
            check(lhs==rhs)
            count+=1
    print("Finite completion, composite-modulus trace test included:",count)


def parameters():
    for name,h,x,delta in [
        ("near",F(".817"),F(".817"),F(".4945")),
        ("far",F(".87125"),F(1),F(".498")),
    ]:
        beta=F(".3465")
        cap=F(".347")
        gamma=delta-beta
        tau=x-h
        kappa=1+x-2*h
        first=2*gamma+F(".5")+x/2-3*h/2
        second=gamma+F(".25")-h/2
        total=max(first,second)
        check(cap-beta==F(".0005"))
        check(2*delta-3*cap<=F("-.045"))
        check(h-cap>x/2)
        diagonal=x/2+beta-h
        zero=3*(x/2+delta-h)-delta
        expected=(F("-.062"),F("-.2365")) if name=="near" else (F("-.02475"),F("-.11775"))
        check((diagonal,zero)==expected)
        print(name,"joint row",diagonal,zero)
        check(total==(F("-.0105") if name=="near" else F("-.003875")))
        check(kappa>=2*tau)
        print(name,"step",h-cap,"diagonal",beta-cap,
              "zero mode",2*delta-3*cap,"spectral",first,second)
        # Stress-test the independent losses of the two frequencies
        # and of a common divisor. The proof uses affine monotonicity.
        for i,j,k in product(range(12),range(23),range(16)):
            c=gamma*i/11
            loss=c*k/15
            t=F(j,40)
            w=max(F(0),kappa-t)
            gain=max(F(0),tau-t/2)
            bound=2*c-loss-F(".5")-gain/2+max(w,F(".5")-2*c+loss)/2+w/2
            check(bound<=total)
    print("PASS. No numerical evaluation of Kuznetsov or of a prime discrepancy.")


def crt_rows():
    N=1500
    count=0
    for a,d in product(range(1,31),range(1,32)):
        if gcd(N,d)!=1:
            continue
        left=50+a*d%100
        right=left+110+(a+2*d)%137
        val=F(0)
        rows=F(0)
        for c in range(1,26):
            if gcd(N,c)!=1:
                continue
            s=c*d
            weight=F(c%7-3,4)
            actual=sum((N-n)%s==0 for n in range(left+1,right+1) if n%a==0)
            val+=weight*(actual-F(right-left,a*s)*int(gcd(a,s)==1))
            if gcd(a,s)==1:
                b=N*pow(a,-1,s)%s
                calc=(right-b*a)//(s*a)-(left-b*a)//(s*a)
                rows+=weight*(calc-F(right-left,a*s))
        check(rows==val)
        count+=1
    print("Joint varying intervals with noncoprime factors:",count)


if __name__=="__main__":
    parameters()
    greedy()
    zero_frequency()
    crt_rows()
    ratios()
    finite_completion()
