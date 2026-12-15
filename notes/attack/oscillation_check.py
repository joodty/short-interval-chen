"""Exact arithmetic checks for oscillation.md. Standard library only.

They test the local identities and inequalities, not the analytic estimate.
"""
from fractions import Fraction as F
from math import gcd, lcm
from random import Random


def verify(test, witness):
    if not test:
        raise ArithmeticError(witness)


def check_pairs():
    rng = Random(532401)
    counts = [0, 0, 0]
    for _ in range(40000):
        g, c = rng.randint(1, 80), rng.randint(1, 80)
        x, y = rng.randint(1, 70), rng.randint(1, 70)
        z = gcd(x, y)
        x, y = x//z, y//z
        d, e = g*c*x, g*c*y
        j = rng.choice((-1,1))*rng.randint(1, 80)
        k = rng.choice((-1,1))*rng.randint(1, 80)
        if rng.randrange(12)==0:
            j, k = x, y
        q = g*c*x*y
        a, b = j*y, k*x
        m = a-b
        n = 2*rng.randint(1, 100000)
        verify(lcm(d,e)==q and F(j,d)-F(k,e)==F(m,q), (d,e,j,k))
        if not m:
            counts[0]+=1
            continue
        counts[1 if j*k>0 else 2]+=1
        verify(gcd(q,m)<=gcd(g*c,m)*gcd(a,b), (q,g,c,a,b))
        verify(gcd(q,n*m)<=gcd(q,m)*gcd(n,d)*gcd(n,e), (q,n,m))
        s = rng.randrange(2,900)
        while gcd(s,q)>1:
            s+=1
        # Reciprocal part of the conjugate pair and its real correction.
        t = rng.randrange(1,n)
        left = F(j*n*pow(d,-1,s)-k*n*pow(e,-1,s),s)-F(t*m,q*s)
        right = -F(n*m*pow(s,-1,q),q)+F((n-t)*m,q*s)
        verify((left-right).denominator==1, (d,e,s,j,k))
    verify(min(counts)>0, counts)
    print("Equal ratio, nonzero same sign, nonzero mixed signs", counts)


def parameter_table():
    # Varying h,x are reduced to the indicated vertices in the text.
    # Each tuple is (endpoint, h_min, x_max_at_h_min, delta, t_max,
    # optional y lower bound). Here y=log_R(g), t=log_R(pq).
    eps = F("0.00001")
    margin = F("0.0006")
    rows = [
        ("near wing",".817",".817",".4945",".493",None),
        ("far wing",".87125","1",".498",".452",None),
        ("far extension",".87125","1",".498",".4553",".2445"),
        ("near middle",".831",".831",".4945",".501",None),
        ("far middle",".94","1",".498",".501",None),
    ]
    for name, hs, xs, vs, ts, fixed_min in rows:
        h,x,v,t = map(F,(hs,xs,vs,ts))
        y = F(fixed_min) if fixed_min else t/2
        verify(h-v-margin-x/3>0,name)
        verify(3*t<3 and 3*t-y/2<2,name)
        e1 = -margin+2*eps
        e2a = 3*t*x+F(3,2)*v+F(1,2)-3*h+margin/2+9*eps
        e2b = (3*t-y/2)*x+v-2*h+9*eps
        e3 = x/3+2*v-2*h+6*eps
        values = (e1,e2a,e2b,e3)
        verify(max(values)<-F(".0004"), (name,values))
        print(name,"squared exponents x 10^8",*(10**8*q for q in values))
    for h,x,v in [(F(".817"),F(".817"),F(".4945")),
                  (F(".87125"),F(1),F(".498"))]:
        # Weighted obstruction at t=1/2, with all auxiliary losses omitted.
        threshold = (h-(1+3*v)/6)/x
        deficit = x/2-h+(1+3*v)/6
        verify(deficit>0, deficit)
        print("Necessary t threshold, center deficit", threshold, deficit)


def log_lower(r):
    t = (r-1)/(r+1)
    verify(0<t<1,r)
    return sum(2*t**(2*j+1)/(2*j+1) for j in range(12))


def mass():
    a,b,c = F(".2"), F(".2445"), F(".499")
    near = 4*F(".013")*log_lower((F(".480")-a)/a)
    far = (4*F(".008")*log_lower((F(".444")-a)/a)
           +4*F(".0033")*log_lower((F(".452")-b)/a))
    middle = 4*F(".002")*log_lower((c-a)/a)
    for amount,lower in zip((near,far,middle),(".01749",".00684",".00321")):
        verify(amount>F(lower),(amount,lower))
        print("Triple mass lower x 10^8",amount*10**8//1)


if __name__ == "__main__":
    check_pairs()
    parameter_table()
    mass()
    print("PASS")
