"""Arithmetic and domain checks for triple_test.md. Run with Python -B."""
from fractions import Fraction as Q
from itertools import combinations


def bounds():
    # For w: 1/16 - T (3/4-T)^2 = (1-T)(4T-1)^2/16.
    assert (1,-9,24,-16)==(1,-(1+8),8+16,-16)
    assert Q("15.95")/16<1
    assert 371100+30<371240<371300 and 498000+437400+30<1000000
    assert 498100-371100==4*31750
    # For G use each grid box's top endpoints, in 10^-5 units.
    n=100000
    a,B,C=3175,6325,6320
    assert 9500-a==B
    assert (49790-37130)-(37130-37110)==2*C
    plus=minus=0
    for i in range(n):
        S,T=i+1,n-i
        P=S*max(0,S-a)
        plus=max(plus,T*P+2*B*C*S+B*B*T)
        minus=max(minus,C*P+2*B*T*S+C*B*B)
    hi=Q("15.95")*plus/n**3
    lo=Q("15.95")*minus/n**3
    print("G upper, -G upper",float(hi),float(lo))
    assert hi<Q("2.358") and lo<Q(".9804")


def correction():
    # Grid for the first failed odd prefix of length 3.
    n=600
    D=9*n
    A=3*n
    L=0
    for i in range(n,A):
        for j in range(i+1,A):
            h=max(j+1,D-j-3*i+1)
            if h>=A:continue
            assert D< h+j+3*i and D<=9*i and i+1<=j and j+1<=h<A
            r=A-h
            s=A+h
            L+=10**22*2*D*r*(3*s*s+r*r)//(9*s**3*i*(i+1)*(j+1))
    J=Q(L,10**22)
    assert J>Q(".09716")
    print("3-prime extra lower",float(J))
    return J


def grid():
    # Check the full range at all box corners by monotonicity.
    h=125
    # Exact prefix sums modulo h. This evaluates every z-lower sum.
    agg=[0]*498001
    for a in range(1,len(agg)):
        agg[a]=10**12*h**3//a+(agg[a-h] if a>=h else 0)
    cells=lo=0
    for x in range(20000,95000,h):
        for y in range(x+h,95000,h):
            z0=max(371300-2*x,498100-5*x)
            z1=min(345900-h,497900-3*y-4*h,437400-2*y-3*h,371100-y-2*h)
            if z0>z1:continue
            count=(z1-z0)//h+1
            end=z0+(count-1)*h
            assert 31750<=x and x+h<=y and y+h<=95000
            assert z0>181300 and end+h<=345900
            assert 2*x+z0>=371300 and 5*x+z0>=498100
            assert 2*y+end+3*h<=437400 and 3*y+end+4*h<=497900
            assert y+end+2*h<=371100
            assert x+y+z0>=371300 and x+y+end+3*h<=437400
            assert 4*x+y+z0>=498100
            cells+=count
            g0=498000-x-y-z0
            assert g0-count*h>0
            lo+=agg[g0]-agg[g0-count*h]
    V=Q(lo,10**24)
    C=Q("31.9")*Q("1.68")*V*(1+correction())
    A=Q(".995")*C
    print("boxes, V, C, .995 C",cells,float(V),float(C),float(A))
    assert cells==15282415 and V>Q(".0003013885")
    assert C>Q(".01772") and A>Q(".017632")
    assert A-Q(".0176")>Q(".00003")


def square():
    for a in [(Q(".043"),Q(".05"),Q(".058"),Q(".069")),()]:
        for k in range(len(a)+1):
            for hits in combinations(a,k):
                val=(sum(hits)-Q(1,4))**2
                expanded=Q(1,16)+sum(t*t-t/2 for t in hits)
                expanded+=sum(2*t*y for t,y in combinations(hits,2))
                assert val==expanded


if __name__=="__main__":
    bounds()
    square()
    grid()
