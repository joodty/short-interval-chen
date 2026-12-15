"""Integer certificates for triple_wide.md. Run Python -B with NumPy."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from triple_check import boxes, region, dickman
from triple_band import levels, upper, up
import numpy as np

U = 10**6
H = 500
UNIT = 10**20
COST = 10**12


@lru_cache(None)
def weights(n=2):
    # Integrate linear pair weight times convex barycentric bound for the reciprocal.
    pts = Counter()
    q = 12*(2**n)
    def visit(tri,m):
        (a,b),(c,d),(e,f) = tri
        if m:
            x,y,z = ((a+c)//2,(b+d)//2),((c+e)//2,(d+f)//2),((e+a)//2,(f+b)//2)
            for t in ((tri[0],x,z),(x,tri[1],y),(y,z,tri[2]),(x,y,z)):
                visit(t,m-1)
        else:
            area = F(abs((c-a)*(f-b)-(d-b)*(e-a)),2*q*q)
            ww = [F(10*(i+j-q//2),3*q) for i,j in tri]
            for p,w in zip(tri,ww):
                pts[p] += area*(sum(ww)+w)/12
    visit(((0,q//2),(q//4,q//4),(q//2,q//2)),n)
    visit(((0,q//2),(q//3,2*q//3),(q//2,q//2)),n)
    return tuple((x,y,q,c) for (x,y),c in pts.items())


@lru_cache(None)
def simplex(t, n=12):
    # Uniform triangular subdivision of the C3 simplex.
    T = F(t, U)
    r = 3*T - 1
    total = 0
    weight = 0
    for i in range(n+1):
        for j in range(n-i+1):
            k = n-i-j
            mult = {0:6, 1:3, 2:1}[[i,j,k].count(0)]
            total += mult / ((T-r*i/n)*(T-r*j/n)*(T-r*k/n))
            weight += mult
    assert weight == 3*n*n
    return r*r*total/(18*n*n)


@lru_cache(None)
def fees(t, step):
    T = F(t, U)
    A = F(step, U)
    L = 1-2*T
    r = 5*T-2
    g = max(F(0), 7*T-3)
    assert A > T and A < 5*L and 9*L > 1
    assert L > g and T+g < 1-T and T-g >= F('.3606')
    assert 1-4*L < 1-T
    def vertex(a,b):
        x,y = L+r*a, L+r*b
        return 1/(x*y*(A-x-y))
    J = sum(w*vertex(F(a,q),F(b,q)) for a,b,q,w in weights())
    c0 = F(6,5)*r*r*J
    # Tetrahedron with vertices 0,e1,e2,e3. Average convex upper envelopes on
    # the 24 tetrahedra of its barycentric subdivision, grouped by face size.
    val = 0
    for size in (1,2,3,4):
        for dim in {size-1,min(size,3)}:
            mult = (4-size if dim==size else size)
            q0 = g/size
            val += F(mult,16)/((L+q0)**dim*L**(3-dim)*(A-3*L-q0*dim))
    c1 = 8*g**3*val/36
    c4 = (F(4,3)*g)**4 / (288*(T-g)*L**4)
    c7 = F('20.3')*20*(2*g)**6/(factorial(7)*factorial(6)*L**7)
    return simplex(t), c0, c1, c4, c7


def profile():
    u = upper(n=240, profile=True)
    assert max(u[720:2031]) == 94005295979
    print('peak profile', max(u[720:2031]))
    table = np.zeros((2031,2031), dtype=np.int64)
    for i in range(720,2031):
        table[i,i:] = np.maximum.accumulate(u[i:2031])
    return table


def scan():
    x0,y0,z0,h = np.array([b for b in boxes() if region(*b)],dtype=np.int64).T
    assert len(x0) == 44960 and np.all(h == H)
    assert int(max(x0+y0+2*H)) == 138500
    assert int(max(z0+H)) <= 270800
    table = profile()
    upper_mass = Counter()
    lower_mass = Counter()
    count = Counter()
    indexes = Counter()
    price = Counter()
    w_max = Counter()
    d_max = Counter()
    bycore = np.zeros((2,44960), dtype=np.int64)
    for ell in range(15000,42500,H):
        dmin = x0+y0+z0
        dmax = dmin+ell+4*H
        t = levels(ell,x0,y0,z0)
        meets = (dmin+3*ell <= 498000)
        valid = (dmax <= 417000)&(dmax-x0+1 < 371240)
        passed = meets&valid&(t>399940)&(t<=439900)
        active = (t<=399940)&(dmax<=397800)
        row = np.where(meets,np.where(active,0,np.where(passed,t,U)),0)
        bycore[1] = np.maximum(bycore[1],row)
        if ell<=35000:
            bycore[0] = np.maximum(bycore[0],row)
        a = np.where(x0+y0+ell+3*H+1<=153300,600000,565000)
        assert np.all(z0[passed]+H+np.where(a[passed]==600000,0,ell+H)+a[passed]<=870800)
        lo = np.maximum(720,240*(498000-dmin-3*H)//(ell+H))
        hi = 240*(498000-dmin)//ell
        assert np.all((lo[passed]<=hi[passed])&(hi[passed]<=2030))
        prof = table[lo[passed],hi[passed]]
        for raw in zip(x0[passed],y0[passed],z0[passed],t[passed],a[passed],prof):
            x,y,z,T,step,coeff = map(int,raw)
            T = max(T,400000)
            d = x+y+z+ell+4*H
            assert T+d+1<871250 and x+y+z+3*x>=498100
            hi0 = up(H**4*UNIT,x*y*z*ell)
            full = x+y+z+3*ell+6*H<=498000
            lo0 = H**4*UNIT//((x+H)*(y+H)*(z+H)*(ell+H)) if full else 0
            coef = up((2*coeff+10**7)*U*hi0,COST*ell)
            price[T,step] += coef
            count[T] += 1
            indexes[T] += full
            upper_mass[T] += hi0
            lower_mass[T] += lo0
            w_max[T] = max(w_max[T],ell+H)
            d_max[T] = max(d_max[T],d)
    agg = Counter()
    for (T,step),c in price.items():
        for i,f in enumerate(fees(T,step)):
            agg[T,i] += up(f.numerator*c,f.denominator)
    result = {}
    for threshold in (420000,424000,428300,430000,432000,434000,436400,438000,439000,439500,439900):
        ts = [t for t in count if t<=threshold]
        n = sum(count[t] for t in ts)
        nfull = sum(indexes[t] for t in ts)
        m0 = F(sum(lower_mass[t] for t in ts),UNIT)
        m1 = F(sum(upper_mass[t] for t in ts),UNIT)
        sub = tuple(F(sum(agg[t,i] for t in ts),UNIT) for i in range(5))
        w = max(w_max[t] for t in ts)
        d = max(d_max[t] for t in ts)
        print(threshold,n,'full',nfull,'w,d',w,d,'harmonic',float(m0),float(m1),
              'fees',*(round(float(s),12) for s in sub),'sum',float(sum(sub)),
              'every w through .0355 / whole',int(sum(bycore[0]<=threshold)),
              int(sum(bycore[1]<=threshold)))
        result[threshold] = (n,w,d,m0,m1,sum(sub),int(sum(bycore[0]<=threshold)),
                             int(sum(bycore[1]<=threshold)))
    return result


def margins():
    assert 2*153300+U-3*871250//2 == -275
    assert 153300+250000-871250//2 < 0
    assert 417001-2*(871250-600000) == -125499
    assert 2/(1-7*F('.128754')) < F('20.3')
    assert 16*14*F('1.1e-7')*F('.0035') < F('9e-8')
    assert 4*dickman(23)*U < F('1e-26')
    assert 3*F('3e-10')*2/(2*F('.66')*F('.015')) + F('2e-9') < F('1e-7')


if __name__ == '__main__':
    margins()
    result = scan()

    expected = [
        (420000,288071,33500,406300,106391,3291,0,0),
        (424000,392399,35500,408600,137504,4511,10,0),
        (428300,537831,38000,410800,177775,6362,778,0),
        (430000,597239,39000,411800,193774,7186,1556,0),
        (432000,684570,40000,413100,217004,8473,3064,0),
        (434000,783320,41000,413800,243005,10042,5077,0),
        (436400,922416,42500,415300,279374,12504,7720,3),
        (438000,1012100,42500,415800,302743,14285,9119,76),
        (439000,1073452,42500,416300,318702,15612,10112,226),
        (439500,1104363,42500,416800,326728,16317,10624,336),
        (439900,1135253,42500,416800,334739,17049,11141,469),
    ]
    for T,n,w,d,hh,cc,band,whole in expected:
        num,wt,dt,lo,hi,cost,b1,b2 = result[T]
        assert (num,wt,dt,b1,b2)==(n,w,d,band,whole)
        assert lo>F(hh,10**8) and hi<F('.0035')
        assert cost+F('9e-8')<F(cc,U)
