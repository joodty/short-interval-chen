"""Directed integer checks for Chen-20261214-SoloArithmetic.md.

No LP solver is used to check the weights. Python 3.10+ without -O.
The finite checks do not verify the analytic estimates.
"""
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod, floor
from fractions import Fraction as F
from array import array
from ChenAster9145 import log_bounds, S as LOG_SCALE, up

M = 10**6
H, D, D4 = 908000, 468700, 407800
R, A = 52, 4
W = 10**14
WEIGHT = {
    (): M,
    (4,): 679141, (5,): 626218, (6,): 623782, (7,): 623782,
    (8,): 596103, (9,): 500000, (10,): 403897, (11,): 376218,
    (12,): 376218, (13,): 376218, (14,): 373782, (15,): 320859,
    (4,4): 358282, (4,5): 305359, (4,6): 302923, (4,7): 302923,
    (4,8): 275244, (4,9): 179141, (4,10): 83038, (5,5): 252436,
    (5,6): 250000, (5,7): 250000, (5,8): 222321, (5,9): 126218,
    (6,6): 247564, (6,7): 247564, (6,8): 219885, (7,7): 247564,
    (4,4,4): 112267, (4,4,5): 84588,
}



def direct_geometry():
    # Exponents in millionths, with strict margins for dyadic rounding.
    m0=F(A*M,R)
    beta=308000
    delta=40
    eps=10
    cut=405000
    cap=F(6*H-8*D-700,5*H)
    low=F(H,2)-10
    assert 0<5*cap<2 and (1-2*cap)*H>F(M,5)
    assert D+cap*M<H-10000 and low>cut+delta
    assert 12*D-5*cut+5*delta-4*H<-100
    assert 4*D-cut+delta-2*H<-100
    assert 2*m0 < D-beta
    for p in WEIGHT:
        assert F((sum(p)+len(p))*M,R)<=beta
        if len(p)<=2:
            assert score(p)<=M
    # The Type II short branch increases with alpha, except for b-D.
    # We always have b >= mu/2-z >= H/2, and here b=r-a >= H-cut.
    E=2*D-H+delta
    assert H-cut-D>eps+20
    assert 8*E<D-100
    for mu in [F(H),F(M)]:
        alpha=cap*mu
        for z in [F(0),(mu-H)/2]:
            a=alpha-z
            Y=D-a+delta
            V=max(0,8*E-2*alpha+z+D+eps)
            assert a>beta+delta+20
            assert 8*E+beta+eps<2*alpha-100
            assert 8*E<alpha-100
            assert alpha-Y-max(2*(E+eps),Y/2)-V-4*E>100
            for d in [low,F(D)]:
                # Type III. z can be used as the endpoint for lambda.
                s=(2*alpha-d-4*z)/3
                assert 20000<s<d-beta-100
                assert 2*d-D-s>330000
                assert d+z-alpha>70000
                assert mu-5*alpha/6-4*(d+z)/3-(D-d)/2>100
    # b-D < m0+40 gives 2*alpha-z >= L.
    L=2*(H-D-m0-40)
    assert L-D-delta-max(m0,2*(E+eps))-max(0,8*E-L+D+eps)-4*E>100


def reflection_geometry(i,value,j):
    for h in [F(H), F(M+H,2), F(M)]:
        z,r,u = M-h,2*h-M,min(M,2*h-H)
        D0=value*u/H
        assert D4*u/H<=r/2-100 and value>D4
        assert 0<D0<550000
        for alpha in [F(i),F(i+500)]:
            a,b=alpha-z,h-alpha
            Y=D0-a+40
            if j==5:
                assert 12*D0-5*a+5*40-4*r<-100
                continue
            if j in [2,4]:
                assert a>2*D0/3+40+20
                m0=D0/5
            else:
                m0=D0/3
            if j in [3,4]:
                assert b-D0>m0+40
            assert b-D0>40
            E=2*D0-r+40
            assert 8*E<min(D0,alpha)-100
            t=[Y,max(2*(E+10),m0),max(2*(E+10),m0),
               max(2*(E+10),Y/2),max(2*(E+10),Y/2)][j]
            V=max(0,8*E-2*alpha+z+D0+10)
            assert alpha-Y-t-V-4*E>100


def levels():
    result = []
    counts = Counter()
    for i in range(333000, 500000, 500):
        caps = []
        for h in [F(H), F(M+H,2), F(M)]:
            z, r, u = M-h, 2*h-M, min(M, 2*h-H)
            for alpha in [F(i), F(i+500)]:
                a, b = alpha-z, M-z-alpha
                base = [(alpha+8*r)/16,8*r/15,b]
                y = [(3*alpha-2*z+4*r)/10,(5*alpha-3*z+12*r)/27]
                twice = [(2*alpha-z+6*r)/13,(4*alpha-2*z+14*r)/30]
                half = [(5*alpha-3*z+8*r)/19,(9*alpha-5*z+24*r)/53]
                third = [(6*alpha-3*z+12*r)/28,(12*alpha-6*z+36*r)/79]
                fifth = [(10*alpha-5*z+20*r)/46,(20*alpha-10*z+60*r)/131]
                row = [base+y, base+twice+third, base+twice+fifth+[3*a/2],
                       base+twice+half+[3*b/4],base+twice+half+[3*a/2,5*b/6],
                       [(4*r+5*a)/12]]
                caps.append(tuple(min(part)*H/u for part in row))
        cap, j = max((min(cell), j) for j,cell in enumerate(zip(*caps)))
        value = floor(cap)-160
        for row in caps:
            assert value+160 <= row[j]
        reflection_geometry(i,value,j)
        result.append(value)
        counts[j] += 1
    assert len(result) == 334
    return result, counts


def sieve_grid(n):
    # Lower s*g(s), upper s*h(s), rounded in units 1/W.
    size = 7*n+1
    G = array('Q',[0])*size
    U = array('Q',[4*W])*size
    gl, uh = array('Q',[0])*size, array('Q',[4*W])*size
    for i in range(2*n+1,size):
        j = i-n
        G[i] = G[i-1]+uh[j-1]//j
        gl[i] = gl[i-1]+up(U[j],j-1)
        if i>3*n:
            uh[i] = uh[i-1]+G[j-1]//j
            U[i] = U[i-1]+up(gl[j],j-1)
    return G,U


def convolution(v,u):
    out = [0]*(len(v)+len(u)-1)
    for j,x in enumerate(v):
        for k,y in enumerate(u):
            out[j+k] += x*y
    return out


def row_factorial(p):
    return prod(factorial(v) for v in Counter(p).values())


def direct(ns=160000,nb=512):
    # Each exponent bin is subdivided into nb cells. The product d t_i/t_i
    # masses are grouped by the sum of the lower grid coordinates.
    G,U = sieve_grid(ns)
    spectrum = {}
    price = [0]*4
    for p,w in WEIGHT.items():
        j = len(p)
        assert tuple(sorted(p)) == p and all(i>=A for i in p)
        assert 0 < w <= M and (sum(p)+j)*M <= 308000*R
        do_upper = j%2
        vector = [1]
        for i in p:
            if (i,do_upper) not in spectrum:
                vals = []
                for k in range(i*nb,(i+1)*nb):
                    l,u = log_bounds(k+1,k)
                    vals.append(up(u*W,LOG_SCALE) if do_upper else l*W//LOG_SCALE)
                spectrum[i,do_upper] = vals
            vector = convolution(vector,spectrum[i,do_upper])
        for k,v in enumerate(vector):
            dh = D*R*nb - M*(sum(p)*nb+k)
            dl = dh-j*M
            assert dl>0
            s0 = ns*dl//(A*M*nb)
            s1 = up(ns*dh,A*M*nb)
            assert 0 < s0 <= s1 <= ns*7
            f = row_factorial(p)
            if do_upper:
                price[j] -= up(w*U[s1]*R*nb*v,dl*W**j*f)
            else:
                price[j] += w*G[s0]*R*nb*v//(dh*W**j*f)
    return price


def score(p):
    return sum((-1)**j*sum(WEIGHT.get(t,0) for t in combinations(p,j)) for j in range(4))


def partitions(n,a):
    if n==0:
        yield ()
        return
    for j in range(a,n//2+1):
        for q in partitions(n-j,j):
            yield (j,)+q
    if n>=a:
        yield (n,)


def triple(p,weight,profile,fine=1536):
    # x<=y<=w, y=1-w-x. w ranges over cells [l,r]/V.
    i,j,k=p
    V=R*fine
    total=0
    for l in range(max(k*fine,V//3),(k+1)*fine):
        r=l+1
        small,large=2*(V-r),2*(V-l)
        x=max(2*i*fine,2*V-4*r,small-2*(j+1)*fine)
        y=min(2*(i+1)*fine,V-l,large-2*j*fine)
        if y<=x:
            continue
        assert 0<x<y<small
        lower=min(l,V-r)
        upper=min(r,V-l,V//2)
        lo=(lower*M//V-333000)//500
        hi=min(333,(upper*M//V-333000)//500)
        if lo<0:
            d=D4
        else:
            assert 0<=lo<=hi<334 and hi<=lo+1
            d=min(profile[lo],profile[hi])
        c=log_bounds(y*(small-x),x*(small-y))[1]
        total+=up(weight*4*H*V*c*W,M*l*(V-r)*LOG_SCALE*d)
    return total


def exp_up(t):
    assert 0<=t<2
    return 1+t/(1-t/2)


def multiple(p,t,weight):
    # Coarea volume and a symmetric upper bound for the bin integral.
    m=len(p)
    vol=F(sum((-1)**i*comb(m,i)*(t-i)**(m-1) for i in range(t)),factorial(m-1))
    assert vol>0
    r=F(t,m)
    v=r*(1-r)
    c=[1/(k+r) for k in p]
    avg=sum(c)/m
    var=v*m/(m-1)*sum((u-avg)**2 for u in c)
    B=(max(c)-min(c))*m*v
    U=m*v/(2*p[0]**2)
    gain=exp_up(U)*(1+exp_up(B)*var/2)
    value=F(4*H*weight*W*R,D4*M*row_factorial(p))*prod(c)*vol*gain
    return up(value.numerator,value.denominator)


def loss(profile,fine=1536):
    costs=Counter()
    count=Counter()
    for t in range(1,R//A):
        for p in partitions(R-t,A):
            if len(p)<3 or t>=len(p):
                continue
            w=score(p)
            if w<=0:
                continue
            if len(p)==3:
                debit=triple(p,w,profile,fine)
            else:
                debit=multiple(p,t,w)
            costs[len(p)]+=debit
            count[len(p)]+=1
    print('positive bins',dict(sorted(count.items())))
    return dict(sorted(costs.items()))


def run():
    assert __debug__
    direct_geometry()
    profile,counts=levels()
    print('H D D4 R A',H,D,D4,R,A)
    print('switch',min(profile),max(profile),dict(sorted(counts.items())))
    gain=direct()
    print('direct',gain,sum(gain))
    costs=loss(profile)
    print('debit',costs,sum(costs.values()))
    net=sum(gain)-sum(costs.values())
    print('net >=',net,'/',W)
    assert 150*net>W


if __name__=='__main__':
    run()
    H, D, D4 = 906000, 467600, 405800
    run()
