"""Arithmetic checks for anchor.md. All quadrature bounds use integers."""
from functools import lru_cache
from range_check import grid, geometry, shapes, rebate, threshold, D, delta, F, scale, up

from leaf_pair_check import bound, saving
from leaf_tilt_check import charge
M=6000
step=12
E=step*M
start=M//9
def sq(x):
    return max(x,0)**2

def neg(d,u,L):
    # 12 times the area of the negative part with sum d, cutoff L and threshold 2u.
    assert L*3>=d and u>=0
    def R(t):
        return sq(d-3*t)-3*sq(d-2*t-L)+3*sq(d-t-2*L)
    m=min(d//2,2*u,L)
    assert d%2==m%2==0
    n=R(2*u)-R(0)+6*m*(d-m)-4*(sq(d-L)-sq(d-L-3*m//2))+3*(sq(d-2*L)-sq(d-2*L-m))
    assert 0<=2*n<=d*d
    return n

def cost(A,i):
    # A/E <= (q+r)/H, t=r/H in [a/E,b/E]; integrate the entire cell.
    a=i*step
    b=a+step
    assert 0<a<b<A
    if 3*a>=E:
        return up(scale*E*step,a*(A-b))
    d=E-3*a
    u=max(A-2*b,0)
    L=(d+A)//3
    assert 3*L==d+A
    # n=3, separated positive and negative areas.
    n=neg(d,u,L)
    loss=27*scale*n*max(E-3*b,0)**2//(12*d*d*E*E)
    pos=0
    if 6*u<d:
        t=max(a,2*A-3*b)
        assert 0<3*t<E
        pos=up(scale*E*(d-6*u)**2,12*t*t*(E-2*t))
    assert 0<=loss<scale
    return up((scale+pos-loss)*E*step,a*(A-b))

@lru_cache(None)
def row(i):
    # i/2000 is the lower endpoint of (q+r)/H
    A=i*step*3
    assert 5*A>2*E
    data=[0]
    for j in range(start,3*i//2+16):
        data.append(data[-1]+cost(A,j))
    return data
def price(u,d,e):
    y=d-u-100
    h=delta-d
    m=delta-e
    i=2000*y//h
    assert 878<=i<=2000
    bot=max(M*(d-371100)//h,M*(3*y-delta+u)//(3*h),start)
    top=up(M*(e-u),2*m)
    if bot>=top:return [0]*len(levels)
    arr=row(i)
    assert top-start<len(arr)
    last=arr[top-start]
    return [up(2*100*(e-d)*D*(last-arr[a-start]),u*m*m)
            if (a:=max(bot,10*M//level))<top else 0 for level in levels]

levels=(30,40,43,45,46,47,48,49,50,55,60,70,80,90)
def check():
    stats=[[0]*len(levels) for _ in range(4)]
    cnt=hits=0
    base=[0]*len(levels)
    for u,s,L,sig,g,o in grid():
        assert g>=o
        geometry(u,s,L,sig,g)
        c=sum(shapes(F(s,D))[1])
        ct=charge(s)
        assert ct<scale and c<scale
        i=(u>=290000)+(u>=300000)+(u>=307500)
        for d in range(371240,g,50):
            e=min(d+50,g)
            U=threshold(u,e) if u<307500 else L
            C=c-rebate(u,U)
            C2=ct-saving(u,bound(u,e))
            hits+=C2<C
            assert 0<=C2<=c and 0<=C<=c
            for j,value in enumerate(price(u,d,e)):
                stats[i][j]+=min(C,C2)*value
                base[j]+=C*value
            cnt+=1
    sc=scale**2
    print('old leaf + convolution',*[up(v*10**12,sc) for v in base])
    print('improved',hits)
    print("cells",cnt,"ratio rows",row.cache_info().currsize,"units 1e-12")
    print("columns",*levels)
    for r in stats:print(*[up(v*10**12,sc) for v in r])
    sums=[up(sum(vals)*10**12,sc) for vals in zip(*stats)]
    print("total",*sums)
    assert cnt==118407 and hits==118227
    assert sums==[1440039307,8971450171,11940204314,13826126602,14706249084,
                 15545222340,16315595062,17078276690,17775880487,20901100770,
                 23381953297,27209550880,29996139477,32145455193]
    for zvec in ((90,50,43,40),(90,60,45,40),(90,50,45,43),(90,60,45,43),(90,70,45,43)):
        fee=sum(stats[i][levels.index(z)] for i,z in enumerate(zvec))
        if zvec==(90,50,43,40):assert up(fee*10**12,sc)==11667087081
        print("piecewise",zvec,up(fee*10**12,sc))
if __name__=="__main__":
    check()
