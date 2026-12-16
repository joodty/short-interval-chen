"""Disjoint smooth-tail accounting. Integer/fraction checks, Python 3.10+."""
from fractions import Fraction as F
from math import isqrt
assert __debug__
n = 3000
M = 10**110
vals = [M]*(n+1)
total = n*M
for i in range(n+1,27*n+1):
    val = -(-total//i)
    vals.append(val)
    total += val-vals[i-n]

def fmt(v):
    return f"{float(v):.13g}"

core = [(340000,16),(100000,17),(30000,19),(10000,20),(1000,22),(100,24),(25,25),(1,28)]
bands = [(3712400,12)] + core
cost = 0
for j,(num,r) in enumerate(bands):
    gap = F(num,10**7)
    b = gap/r
    assert b < F(95,1000) and r>=4
    if j: assert b<prev_b
    prev_b=b
    prices = 8*4/gap*F(vals[(r-1)*n],M) * (F(13,100)/b)
    if j: prices *= (F(1,2)/b)**2
    cost += prices
    print('gap, r, min beta, price:', fmt(gap),r,fmt(b),fmt(prices))
print('total',fmt(cost))
assert cost < F(13,10**10)
# At the quoted zeta's, the entire old A is included.
assert F(87125-2400,200000)-F(1,10**6)-F(38845,10**5) > F(34,1000)
assert F(87125-3600,200000)-F(1,10**6)-F(38845,10**5)>F(1,100)
# Coarser valid check across any zeta <= .09.
assert F(87125-9000,200000)-F(1,10**6)-F(38845,10**5)>F(1,1000)
assert F(1,20000)>F(2,24000000)
# Every proper divisor of the bare test box is then low if zeta <= .08
assert F(87125-8000,200000)-F(1,10**6)>F(344+50,1000)
# Explicit smallest cost obstruction to (5) on the x=1 far window.
H=F(87125,100000); z=1-H; rho=H-z
p=F(328,1000); y=F(81,1000); d=p+y
a=F(350,1000); B=rho-a
E=p+2*y-B
margin=F(7,2)*d+F(3,2)*y+E/2-2*rho-z/2
print('far E >=',fmt(E),'(5) >',fmt(margin))
assert E==F(975,10000) and margin==F(52375,10**6)
# Exemplary near corner p in (.343,.344), q in (.049,.050), r in (.043,.044)
p=F(343,1000); y=F(92,1000); d=p+y
a=F(360,1000); H=F(817,1000)
E=p+2*y-(H-a)
margin=F(7,2)*d+F(3,2)*y+E/2-2*H
print('near E >=',fmt(E),'(5) >',fmt(margin))
assert margin==F(615,10000)
# Independent elementary lower bound for the singular constant.
X=10000
sing=F(X-1,X)
for i in range(3,X+1,2):
    if all(i%j for j in range(3,isqrt(i)+1,2)):
        sing*= 1-F(1,(i-1)**2)
assert sing>F(66,100)
print('odd prime product >',fmt(sing))
