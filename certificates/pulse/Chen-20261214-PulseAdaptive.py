"""Directed integer checks for Chen-20261214-PulseAdaptive.md.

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
H, D, D4 = 870000, 463900, 369800
R, A = 68, 4
MARKERS, WIDTH = 4, 8
BIN = 512
W = 10**14
WEIGHT = {
    (): M, (4,): 809725, (5,): 769979, (6,): 693305,
    (7,): 653348, (4, 4): 619450, (8,): 613390, (4, 5): 579704,
    (9,): 595983, (4, 6): 503030, (5, 5): 539958, (10,): 563425,
    (4, 7): 463073, (5, 6): 463284, (11,): 530885, (4, 4, 4): 435105,
    (4, 8): 423115, (5, 7): 423326, (6, 6): 386610, (12,): 500000,
    (4, 4, 5): 403383, (4, 9): 405708, (5, 8): 383369, (6, 7): 346652,
    (13,): 469115, (4, 4, 6): 316141, (4, 5, 5): 389210, (4, 10): 373150,
    (5, 9): 365962, (6, 8): 306695, (7, 7): 306695, (14,): 436575,
    (4, 4, 7): 296265, (4, 5, 6): 286561, (4, 11): 340610, (5, 5, 5): 355403,
    (5, 10): 333404, (6, 9): 289288, (7, 8): 266737, (15,): 404017,
    (4, 4, 4, 4): 241035, (4, 4, 8): 256307, (4, 5, 7): 251655, (4, 6, 6): 259760,
    (4, 12): 309725, (5, 5, 6): 254366, (5, 11): 300864, (6, 10): 256730,
    (7, 9): 249330, (8, 8): 226780, (16,): 404017, (4, 4, 4, 5): 223261,
    (4, 4, 9): 238900, (4, 5, 8): 227942, (4, 6, 7): 219803, (4, 13): 278840,
    (5, 5, 7): 231870, (5, 6, 6): 233263, (5, 12): 269979, (6, 11): 224190,
    (7, 10): 216772, (8, 9): 209373, (17,): 386610, (4, 4, 4, 6): 128475,
    (4, 4, 5, 5): 206648, (4, 4, 10): 207544, (4, 5, 9): 211663, (4, 6, 8): 179845,
    (4, 7, 7): 179845, (4, 14): 246300, (5, 5, 8): 213069, (5, 6, 7): 193305,
    (5, 13): 239094, (6, 6, 6): 190275, (6, 12): 193305, (7, 11): 184232,
    (8, 10): 176815, (9, 9): 191966, (18,): 346652, (4, 4, 4, 7): 78266,
    (4, 4, 5, 6): 63841, (4, 4, 11): 178152, (4, 5, 5, 5): 145927, (4, 5, 10): 186679,
    (4, 6, 9): 162438, (4, 7, 8): 139887, (4, 15): 213742, (5, 5, 9): 173541,
    (5, 6, 8): 153348, (5, 7, 7): 153348, (5, 14): 206554, (6, 6, 7): 189265,
    (6, 13): 162420, (7, 12): 153348, (8, 11): 144275, (9, 10): 159408,
    (19,): 306695, (4, 4, 4, 8): 18134, (4, 4, 6, 6): 47943, (4, 4, 12): 147267,
    (4, 5, 11): 153692, (4, 6, 10): 129880, (4, 7, 9): 122480, (4, 8, 8): 99930,
    (4, 16): 213742, (5, 5, 10): 152198, (5, 6, 9): 135940, (5, 7, 8): 113390,
    (5, 15): 173996, (6, 14): 129880, (7, 13): 122463, (8, 12): 113390,
    (9, 11): 126868, (10, 10): 126850, (20,): 230021, (4, 4, 13): 120492,
    (4, 5, 12): 114104, (4, 6, 11): 97340, (4, 7, 10): 89922, (4, 8, 9): 82523,
    (4, 17): 193305, (5, 5, 11): 116324, (5, 6, 10): 102111, (5, 7, 9): 95983,
    (5, 8, 8): 73432, (5, 16): 173996, (6, 15): 97322, (7, 14): 62032,
    (8, 13): 55394, (9, 12): 47780, (10, 11): 52486, (21,): 190275,
    (4, 4, 14): 94590, (4, 5, 13): 96607, (4, 6, 12): 71961, (4, 7, 11): 60180,
    (4, 8, 10): 53418, (4, 9, 9): 65151, (4, 18): 156378, (5, 5, 12): 81948,
    (5, 6, 11): 70194, (5, 7, 10): 64696, (5, 8, 9): 56025, (5, 17): 144026,
}



from functools import lru_cache

def avenues(H,D):
    # a is the worst lower endpoint of the two-factor range.
    K=M-H
    E=2*D-H+40
    t=max(2*E+20,88236)
    J=max(K,2*D-H+80+500+t)
    a=max((4*D+160+t+E-M+K+J+200+3)//4,
          (2*D+80+E-500000+J+200+1)//2,288000)
    maxA=(H-200400)//2
    # New triple route, affine constraints at all extremizers.
    # beta3 limit on residual mark, Umin for the selected prefix.
    A3=min((22*H-28*D-K-2800)//18,maxA)
    if a>maxA:
        return None
    assert D>H//2 and D+maxA<H-5000
    return a,A3


PATHS=Counter()


@lru_cache(None)
def verify_layer(h,dmax,Amin):
    # Verify the bounds used for a fixed Rosser layer. Units are 10^−6.
    low=F(h,2)-10
    assert low>323540 and dmax>low
    assert low-h//2+40>=30 and 0<Amin<h//2-250 and 2*Amin<h-200000
    assert dmax+Amin<h-5000
    E=2*dmax-h+40
    assert 0<E and 2*E<low
    t=max(2*(E+10),88236)
    # Use the selection threshold min(a,h/2) minus 40. The 500
    # is unused slack in the second spectral maximum.
    Y=dmax-Amin+40
    for first in [M-h,F(M,2)-2*Y-t]:
        last=max(M-h,2*dmax-h+80+500+t)
        assert 4*Y+t+E-M+first+last<=-190
    B3=(10*h-12*dmax-(M-h)-6*Amin-800)//4
    U3=3*h-3*dmax-3*Amin-200
    for mu in [F(h),F(M)]:
        tau=Amin+(mu-h)/2
        assert 5*tau<2*mu and mu-2*tau>200000
        smax=(3*tau-mu)/2
        for lam in [F(0),(mu-h)/2]:
            for d in [low,F(dmax)]:
                gap=dmax-d
                # smax<0 means this triple cell is empty. Compare
                # with smax itself, since all tests are monotone.
                assert smax<d-100
                ell=4*(d+lam)-2*mu+smax
                upper=2*mu-2*smax-3*(d+lam)
                assert upper-ell-gap>=650
                assert B3+ell<=d-190 and U3<=upper-190
    PATHS['triple']+=1
    return True


@lru_cache(None)
def okay(H,d,prefix,total):
    # prefix is a tuple of all marks after possibly moving one.
    # total denotes a rigorous upper bound for the residual total.
    D=d
    geom=avenues(H,D)
    if not geom:
        return False
    a,A3=geom
    a=max(a,total+120)
    if a>A3:
        return False
    B3=(10*H-12*D-(M-H)-6*a-800)//4
    U3=3*H-3*D-3*a-200
    if total<=B3:
        return verify_layer(H,D,a)
    # If some recorded marks disappear in forming q,
    # intersect a fixed subset with the remaining marks.
    # We need enough unmarked mass outside this subset and
    # the selected part cannot exceed the upper bound U3.
    for mask in range(1,1<<len(prefix)):
        low=high=rest=0
        for k,j in enumerate(prefix):
            if (mask>>k)&1:
                low+=j*M
                high+=(j+1)*M
            else:
                rest+=(j+1)*M
        if high<=U3*R and (rest<=B3*R or total*R-low<=B3*R):
            return verify_layer(H,D,a)
    return False


@lru_cache(None)
def choose(H,dtop,p,top):
    upper=up(top*M, R*BIN)
    moved=bool(p) and (p[0]+1)*M<=88236*R
    rest=up((sum(p)-p[0]+len(p)-1)*M,R) if moved else 0
    for d in range(dtop,H//2,-500):
        if upper<=323540 and okay(H,d,p,upper):
            return d
        if moved and upper*R+(p[0]+1)*M<=d*R and rest<=323540 and okay(H,d,p[1:],rest):
            return d
    return H//2-10

def fee(y,t,E,C):
    Q=2*y+t
    return Q-F(M,2)-F(t-E,2)+F(max(M-H,F(M,2)-Q),2)+F(max(M-H,Q-C),2)


def reflection_geometry(i,value,j):
    for h in [F(H), F(M+H,2), F(M)]:
        z,r,u = M-h,2*h-M,min(M,2*h-H)
        D0=F(value*u,H)
        assert D4*u/H<=r/2-100 and value>D4
        assert 0<D0<550000
        for alpha in [F(i),F(i+500)]:
            a,b=alpha-z,h-alpha
            Y=D0-a+40
            if j>=8:
                E=2*D0-r+40
                if j==8:
                    t=2*Y
                if j==9:
                    assert b>D0+100
                    t=Y
                if j==10:
                    extra=max(0,D0-b+20)
                    t=Y+2*extra
                    Y+=extra
                    E+=extra
                if j in [11,12,13,14]:
                    assert b>D0+100
                    m0=D0/3
                    if j in [12,14]:
                        assert a>2*D0/3+60
                        m0=D0/5
                    if j in [13,14]:
                        assert b-D0>m0+40
                        m0=Y/2
                    t=max(2*(E+10),m0)
                assert 2*E<b-100
                assert fee(Y,t,E,b-a)<-100
                continue
            if j==6:
                assert 11*D0+240<4*r+4*alpha-3*z-100
                assert b>D0+100 and 7*D0+160<4*r-100
                continue
            if j==7:
                assert 12*D0+280<4*r+5*a+z-100
                assert b>=a and 7*D0+160<4*r-100
                continue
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


def s7(a,b,K=183000):
    # All cap values are exponents scaled by M.
    # In each strategy y <= Y and t <= max(T_i), affine in D_s.
    # The row cap may be intersected with extra linear conditions as needed.
    # safety margins from the final floor() operation.
    r=a+b
    C=b-a
    Y=(1,40-a)
    E=(2,40-r)
    Z=(1,20-b)
    def mul(k,p):return k*p[0],k*p[1]
    def add(p,q):return p[0]+q[0],p[1]+q[1]
    def cap(ys,ts,extras=()):
        ans=M
        for i in range(2):
            for j in range(2):
                A=5-2*i+2*j
                B=1-i+j
                rhs=M+b-(F(M,2) if i else K)-(-C if j else K)
                for t in ts:
                    p=add(mul(A,ys),mul(B,t))
                    ans=min(ans,(rhs-p[1])/(1+p[0]))
        return min([ans,*extras])
    two=mul(2,add(E,(0,10)))
    half=mul(F(1,2),Y)
    g=[cap(Y,[mul(2,Y)]),cap(Y,[Y],[b]),
       min(cap(Y,[Y]),cap(add(Y,Z),[add(Y,mul(2,Z))])),
       cap(Y,[two,(F(1,3),0)],[b]),
       cap(Y,[two,(F(1,5),0)],[b,3*a/2]),
       cap(Y,[two,half],[3*b/4]),
       cap(Y,[two,half],[5*b/6,3*a/2])]
    return g,cap(Y,[E])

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
                       [(4*r+5*a)/12], [(4*r+4*alpha-3*z)/11,b,4*r/7],[(4*r+5*a+z)/12,4*r/7]]
                g,opt=s7(a,b,M-H)
                row.extend([[v] for v in g])
                caps.append(tuple(min(part)*H/u for part in row))
        cap, j = max((min(cell), j) for j,cell in enumerate(zip(*caps)))
        assert isinstance(cap,F)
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
    size = WIDTH*n+1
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
    # Base 2^(8*width) exceeds each coefficient of the product.
    if len(v)*len(u)<500:
        out=[0]*(len(v)+len(u)-1)
        for j,x in enumerate(v):
            for k,y in enumerate(u):
                out[j+k]+=x*y
        return out
    width=(max(1,max(v)*max(u)*min(len(v),len(u))).bit_length()+7)//8
    width=max(width,(max(max(v),max(u)).bit_length()+7)//8)
    def pack(data):
        return int.from_bytes(b''.join(n.to_bytes(width,'little') for n in data),'little')
    raw=(pack(v)*pack(u)).to_bytes(width*(len(v)+len(u)-1),'little')
    return [int.from_bytes(raw[k:k+width],'little') for k in range(0,len(raw),width)]


def row_factorial(p):
    return prod(factorial(v) for v in Counter(p).values())


def direct(ns=160000,nb=512):
    # Each exponent bin is subdivided into nb cells. The product d t_i/t_i
    # masses are grouped by the sum of the lower grid coordinates.
    G,U = sieve_grid(ns)
    spectrum = {}
    price = [0]*(MARKERS+1)
    for p,w in WEIGHT.items():
        j = len(p)
        assert tuple(sorted(p)) == p and all(i>=A for i in p)
        assert 0 < w <= M and (sum(p)+j)*M < D*R and j<=MARKERS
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
            top=(sum(p)*nb+k+j)*M
            layer=choose(H,D,p,sum(p)*nb+k+j)
            PATHS["high" if layer>H//2 else "low"]+=1
            dh = layer*R*nb - M*(sum(p)*nb+k)
            dl = dh-j*M
            assert dl>A*M*nb
            s0 = ns*dl//(A*M*nb)
            s1 = up(ns*dh,A*M*nb)
            assert 0 < s0 <= s1 <= ns*WIDTH
            if not do_upper and dl<2*A*M*nb:
                continue
            f = row_factorial(p)
            if do_upper:
                price[j] -= up(w*U[s1]*R*nb*v,dl*W**j*f)
            else:
                price[j] += w*G[s0]*R*nb*v//(dh*W**j*f)
    return price


def score(p):
    return sum((-1)**j*sum(WEIGHT.get(t,0) for t in combinations(p,j)) for j in range(MARKERS+1))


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


def group_levels(profile):
    levels={}
    for lo in range(R+1):
        for hi in range(lo,R+1):
            l= min(lo,R-hi)
            r= min(2*hi,2*(R-lo),R)
            if l*M<333000*R:
                d=D4
            else:
                i=min(333,(l*M//R-333000)//500)
                j=min(333,(r*M//(2*R)-333000)//500)
                assert 0<=i<=j<334
                d=min(profile[i:j+1])
            levels[lo,hi]=d
    return levels


def group(p,t,levels):
    # Fix a subset of the prime labels. Its total exponent lies in [lo,hi]/R
    # on the limiting slice. A slightly wider interval costs o(1) in exponents.
    m=len(p)
    sums={0:1}
    best=D4
    for i,j in enumerate(p):
        for k in range(min(m//2,1+i),0,-1):
            sums[k]=sums.get(k,0)|(sums[k-1]<<j)
    for k,mask in sums.items():
        if not k:
            continue
        while mask:
            bit=mask&(-mask)
            s=bit.bit_length()-1
            lo=s+max(0,t-m+k)
            hi=s+min(t,k)
            best=max(best,levels[lo,hi])
            mask-=bit
    return best


def multiple(p,t,weight,d):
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
    value=F(4*H*weight*W*R,d*M*row_factorial(p))*prod(c)*vol*gain
    return up(value.numerator,value.denominator)


def loss(profile,fine=1536):
    costs=Counter()
    tab=group_levels(profile)
    count=Counter()
    for t in range(1,R//A+1):
        for p in partitions(R-t,A):
            if len(p)<3 or t>=len(p):
                continue
            w=score(p)
            if w<=0:
                continue
            if len(p)==3:
                debit=triple(p,w,profile,fine)
            else:
                debit=multiple(p,t,w,group(p,t,tab))
            costs[len(p)]+=debit
            count[len(p)]+=1
    print('positive bins',dict(sorted(count.items())))
    return dict(sorted(costs.items()))



def run():
    assert __debug__ and WEIGHT[()]==M
    assert H>817000 and D4==H-500200
    for p in WEIGHT:
        if len(p)<=2:
            assert score(p)<=M
    print('window',H,'direct',D,'resolution',BIN,flush=True)
    profile,counts=levels()
    print('levels',min(profile),max(profile),dict(sorted(counts.items())),flush=True)
    gain=direct(160000,BIN)
    print('checks',dict(sorted(PATHS.items())),flush=True)
    print('gain',gain,sum(gain),flush=True)
    costs=loss(profile,1536)
    print('debit',costs,sum(costs.values()),flush=True)
    net=sum(gain)-sum(costs.values())
    print('net >=',net,'/',W,flush=True)
    assert 100*net>W


if __name__=='__main__':
    run()
