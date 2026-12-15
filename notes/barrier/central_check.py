"""Endpoint and support obstruction in central.md. All bounds are rational."""
from fractions import Fraction as F
from itertools import combinations


def check(b):
    if not b:
        raise ValueError("central region check failed")


def log_lower(a, b):
    # log(a/b), a >= b > 0.
    v = (a-b)/(a+b)
    check(0 <= v < 1)
    return 2*sum(v**j/j for j in range(1, 16, 2))


def integral(d, grid=3000):
    # parameter t is the sum of the two smaller prime exponents
    lo,hi=d*grid,(1-d)*grid
    check(lo.denominator == hi.denominator == 1 and grid % 15 == 0)
    total = 0
    for i in range(int(lo),int(hi)):
        left, right = F(i,grid),F(i+1,grid)
        # The ratio increases up to 8/15 and decreases thereafter.
        t = left if left < F(8,15) else right
        lower = max(F(1,5),t-F(1,3))
        vmax = min(max(F(1,2),left),right)
        total += int(10**12*log_lower(t-lower,lower)/(vmax*(1-vmax)*grid))
    return F(total,10**12)


def corners():
    for name,h,x,v,cut in [
        ("near", F(".817"), F(".817"), F(".4945"), F(".480")),
        ("far", F(".87125"), F(1), F(".498"), F(".444")),
    ]:
        u=cut*x
        e1=u+2*v+1-3*h
        e2=3*u+v-2*h
        optimum=(h-(1+4*v)/7)/x
        check(optimum<cut)
        free=(e1+2*e2)/6
        actual=min(e1+x/5,e2)/2
        check(actual>free>0)
        mass=integral(cut)
        check(mass>F(".064") if name=="near" else mass>F(".16"))
        # log(5/3) = 2 atanh(1/4), with a geometric bound on the tail.
        y=F(1,4)
        ratio=2*(y+y**3/3+y**5/5+y**7/(7*(1-y*y)))
        check(ratio<F(".511"))
        loss=1-h/x
        cost=max(4*(1-cut)*ratio/(F(".2")-loss),
                 2*F(".8")*ratio/(cut-loss))
        check(cost<(F("5.4") if name=="near" else 16))
        print(name, "multiplicity upper", cost)
        print(name, "formal threshold",optimum,"continuous gap",free,
              "divisor gap",actual,"integral lower",mass)


def splits():
    # Enumerate unordered prime exponent triples on a grid strictly inside
    # the two regions.  Use limiting 1/3 cutoff, no equality case.
    scale=600
    for cut in (F(".480"),F(".444")):
        count=0
        for p in range(scale//5+1,scale//3):
            for q in range(p+1,scale//3):
                if not cut*scale < p+q < (1-cut)*scale:
                    continue
                r=scale-p-q
                indices=(p,q,r)
                check(r>q)
                keep=[]
                for size in range(4):
                    for factors in combinations(indices,size):
                        a=sum(factors)
                        b=scale-a
                        if min(a,b)*3 <= scale:
                            continue
                        ka=int(p in factors and 3*(a-p)<scale)
                        kb=int(p not in factors and 3*(b-p)<scale)
                        value=(-1)**size*(1+ka-kb)
                        if value:
                            keep.append((factors,value))
                check(keep==[((p,q),2)])
                count+=1
        print("cut",cut,"grid triples",count)
        check(count>0)


if __name__=="__main__":
    corners()
    splits()
