"""Exact checks for parity.md. Python 3.9+, standard library only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, prod


def test(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def odd_multiplicities():
    # Addition is XOR. Bits index residues modulo p.
    count=collisions=0
    for p in (3,5,7,11,13,17,19):
        mask=(1<<p)-1
        for u in combinations_with_replacement(range(p),5):
            bits=1
            for j in u:
                bits ^= ((bits<<j)|(bits>>(p-j)))&mask
            test(bool(bits)==all(u),p,u,bits)
            count+=1
            if bits and 2**len(u)>p:
                collisions+=1
    print("All multiplicities even iff a step vanishes:",count,
          "normal despite repeated shifts:",collisions)


def several_blocks():
    # Nine shifts from periods prime to Z. Not all corner shifts are distinct.
    count=0
    for Z in (3*5*7,7*11*13,17*19,5*13*17):
        shifts=[j for j in range(2,80) if gcd(Z,j)==1][:9]
        for hs in product((1,2,5,7,11,17),repeat=4):
            v=[p*h for p,h in zip(shifts,hs+(1,2,3,4,5))]
            residues={0}
            for a in v:
                residues ^= {(r+a)%Z for r in residues}
            for p in (3,5,7,11,13,17,19):
                if Z%p:
                    continue
                odd=0
                for a in residues:
                    odd ^= 1<<(a%p)
                test(bool(odd)==(prod(v)%p!=0),Z,p,hs)
            count+=1
    print("Composite periods, nine shifts:",count)


def exponents():
    x=F(".817")
    d=F(".4403165")
    sigma=F(".061949875")
    slo=F(".189216")
    shi=F(".1892161")
    cutoff=F(".00008")
    mu=F(".000033")
    r=F(".0635")
    z=F(".0925")
    beta=F(".0000001")
    eps=F(".00000001")
    t=(x+2*sigma)/3
    zero=4*d-2*x+sigma-slo
    nonzero=(3*d+shi-2*x+2*sigma)/2
    test(zero==F("-.000000125") and nonzero==F(".000032675"))
    test(nonzero<mu<cutoff/2)
    test(x+slo-2*d-sigma-cutoff>r and d+shi<F(".629533"))
    test(slo-cutoff>z+beta)
    lengths=[F(".06349")-2**j*mu for j in range(1,10)]
    test(min(lengths)>beta and sum(lengths)-9*beta==F(".5376831"))
    test(sum(lengths)-9*beta>F(".629533")-z)
    test(min(r-(z+beta)/2,z/2)>512*mu)
    test(t==F(".31363325") and 5*t<2*x and t+d<x)
    Q=4*d-2*t-x+4*beta+F(7,2)*eps
    test(Q==F(".316999935"))
    test(4*d-2*x+4*beta+F(7,2)*eps<F(".183"))
    test(2*(2*d-x+beta+eps)<x/2)
    test(F(".4402")-x/2>F(".031"))
    k=5000001
    test(F(".00000008")<F(".440315")/k<F(".440316")/k<beta)
    test(F(".440316")+2*beta<F(".4945"))
    print("Q / diagonals / residual nonzero (10^-9):",
          Q*10**9,zero*10**9,(nonzero-mu)*10**9)
    print("Nine shift lengths (10^-6):",[int(10**6*u) for u in lengths])


def ceilings():
    old=F(80*817-9000,128000)
    test(old==F(".4403125"))
    # Worst exponents at the old boundary. w0=0 is the relaxed choice.
    base=F(".063625")
    j=F(".6295")
    test(9*base<j)
    least={}
    for k in range(1,11):
        test(F(k+1,2**(k+2)-2)<F(1,2))
        top=(k+2)*base-j
        coef=8*(2**(k+2)-2)-2*(k+2)+8
        test(coef>0)
        least[k]=min(base/(8*2**(k+1)-2),top/coef)
    test(least[8]==F(".00675")/8164)
    test(least[9]==F(".070375")/16354)
    test(least[10]==base/16382)
    test(max(least.values())==least[9])
    cap=old+least[9]
    test(F(".4403165")<cap<F(".440316804"))
    print("Relaxed k=9 endpoint:",cap,"< 0.440316804")


if __name__=="__main__":
    odd_multiplicities()
    several_blocks()
    exponents()
    ceilings()
