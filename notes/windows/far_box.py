"""远端 anchor §4 整盒，分格上包。仅 Python 标准库和整数/有理数。"""
from fractions import Fraction as F

M = 1_000_000
H0 = 871250
EPS = 10
SCALE = 10**19


def ceildiv(n, d):
    return -(-n // d)


def ceil_scaled(q):
    return ceildiv(q.numerator*SCALE,q.denominator)


def log_bounds(w):
    z = (w-1)/(w+1)
    assert 0 <= z < F(1,3)
    lo = sum(2*z**j/j for j in range(1,22,2))
    return lo,lo+2*z**23/(23*(1-z*z))


def composite(s):
    # 全宽三列与一列折线。上端 s 允许比具体格子大。
    k, z, L = max(F(0),5*s-2), F(1,5), 1-2*s
    m4 = k**3/48*(1/((1-3*s/2)*z**3) + 3/(2*z*L**2*(6*z-1)))
    m5 = k**4/(480*32)*(27/(L*z**4) + 5/L**5)
    a = F(245,1000)
    assert s < F(42,100)
    b2 = 2*((1-a)*log_bounds((1-a)/(1-s))[1]-a*log_bounds(s/a)[0])/(1-3*a)
    b3 = max(0,a-L)**3/(6*(1-3*a)*L*s**2)
    b4 = 2*(s-a)/(1-3*a)*m4/6
    return ceil_scaled(m4+m5),ceil_scaled(b2+b3+b4+m5/6)


def bound(zeta, step, gain=True, improved=False):
    assert 15000 <= zeta <= 36500
    x = H0+zeta
    assert 1000 % step == 0
    sig2max = 3*(344000+zeta+EPS)-x
    assert 832000+100 < H0-zeta
    assert 4*(438000+zeta)-2*x+sig2max+4 < 328000
    assert 2*(438000-21000) < H0-zeta
    assert sig2max+4 < 2*(H0-zeta-688000-2*EPS)
    assert sig2max+4 < 328000-2*zeta
    # 按 y=q_0+r_0 的格子右上角合并。每个 y 内按 r 预存前缀和。
    mass = {}
    for r in range(37000+step,44000+step,step):
        for q in range(44000+step,50000+step,step):
            y = q+r
            if y not in mass:
                mass[y] = r,[0]
            r0,L = mass[y]
            assert r-r0 == (len(L)-1)*step
            L.append(L[-1] + ceildiv(SCALE*step**2,(q-step)*(r-step)))
    upper = c1 = c3 = cb = ub = u1 = u3 = 0
    for p in range(328000+step,344000+step,step):
        T = p+zeta+EPS
        sig2 = 3*T-x
        cost3,cost1 = composite(F(T,x))
        for y,(r0,L) in mass.items():
            den = 66*(p-step)*(498000-p-y)
            upper += ceildiv(200*step*L[-1]*M,den)
            if 2*(p+y)+EPS < H0-zeta:
                continue
            # 7p+10y+2r+EPS < 4h0-3 zeta
            cut = 4*H0-3*zeta-7*p-10*y-EPS
            split = min(len(L)-1,max(0,ceildiv(cut-2*r0,2*step)))
            if split < len(L)-1:
                BT = ceildiv(2*x*SCALE,H0-p-(0 if improved else y))-SCALE
                V = ceildiv(200*step*(L[-1]-L[split])*M,den)
                cb += ceildiv(V*BT,SCALE)
                ub += V
            if not split:
                continue
            U = ceildiv(200*step*L[split]*M,den)
            cap2 = 2*(H0-2*p-y-EPS)-zeta
            if gain:
                cap2 += max(0,cap2-2*y)
            if cap2 <= sig2:
                u1 += U
                c1 += ceildiv(U*cost1,SCALE)
            else:
                u3 += U
                c3 += ceildiv(U*cost3,SCALE)
    cutoff = F(c1+c3+cb,SCALE)
    if step == 25:
        assert F(upper,SCALE) <= F(4304813,10**8)
    def out(q):
        return f"{ceildiv(q*10**8,SCALE)/10**8:.8f}"
    print(f"zeta {zeta/M:.5f}, step {step}, gain {gain}, I {improved}, "
          f"U {out(upper)}, U3/U1/UB {out(u3)}/{out(u1)}/{out(ub)}, "
          f"C3/C1/CB {out(c3)}/{out(c1)}/{out(cb)}, sum {out(c1+c3+cb)}")
    return cutoff


def endpoint():
    # §9 同一个素数上的重叠，独立于三列与单素数折线修正。
    lr = log_bounds(F(44,37))
    lq = log_bounds(F(50,44))
    assert F(3,4)*F(60,67)*lr[0] > F(116,1000)
    assert F(3,4)*F(60,66)*lq[0] > F(87,1000)
    assert lr[1] < F(174,1000) and lq[1] < F(128,1000)
    U = F(4304813,10**8)
    crude = U*(1+F(2*M,527250))
    signed = U*(1+F(2*797000,527250)+F(116*174,389250)+F(87*128,383250))
    assert crude < F(20635,100000)
    assert signed < F(17668,100000)
    print("x=1 envelope, before and after using overlaps", float(crude), float(signed))


if __name__ == "__main__":
    endpoint()
    for z,g,i in [(16000,False,False),(28750,False,False),(32750,False,False),
                  (34500,True,False),(35750,True,True),(36000,True,True)]:
        bound(z,25,g,i)
