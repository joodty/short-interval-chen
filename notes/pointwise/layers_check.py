"""Integer lower certificate for the varying roughness threshold in layers.md."""
from fractions import Fraction as F
from margin_check import Q, logs, trap, main_coefficients

def ceil(a,b):
    assert b>0
    return -((-a)//b)

def reverse_cost():
    def j(t):
        l,u=logs(t-2)
        return l//(t-1), -((-u)//(t-1))
    rho,alpha=F('.37124'),F('.095')
    a,b=trap(j,F(3),rho/alpha,5,1024)
    assert (1+b)/rho < F('3.034')
    assert logs(F(100,57))[1] < Q*57//100
    print('F*/rho in %.10f .. %.10f' % ((1+a)/rho,(1+b)/rho))

def layer(n=2000):
    assert n%100==0
    # i/n <= t <= (i+1)/n, R=k/n, H<=1-v/n.
    # All inner-loop masses are indexed as integers in units of 1/Q.
    gain=0
    buckets=[0]*7
    for i in range(n//100,65*n//100):
        b=i+1
        for k in range(1,min(i,12*n//100)+1):
            v=max(i,n-b+k)
            V=max(b,n-i+k)
            if 2*n-b<=2*V:continue
            la=logs(F(2*n-b-V,V))[0]
            A=2*n*la//(2*n-i)
            Lv=logs(F(n,v))[1]
            d=max(0,min(2*n-3*i+k,b-k))
            w=min(2*k,d)
            J2=ceil(Q*w*(2*d-w),v*(2*v+2*d-w))
            J3=min(ceil(4*k*Lv**2,(n+v)*Q),
                   ceil(Q*2*k*(3*b*b+k*k),6*n**2*(n-b-k)))
            J4=min(ceil(4*k*Lv**3,(n+v)*Q**2),
                   ceil(Q*2*k*(b**3+b*k*k),6*n**3*(n-b-k)))
            # 3.034/.21196 times (.57 J2/2 + .57 J3/6 + J4/24).
            cost=ceil(303400*(684*J2+228*J3+100*J4),21196*2400)
            value=max(0,A-cost)*(2*k-1)//(b*n*n)
            gain+=value
            buckets[i*10//n]+=value
    print('layer lower by t decile:', ' '.join('%.10f'%(v/Q) for v in buckets))
    print('layer total >=',F(gain,Q))
    return F(gain,Q)

if __name__=='__main__':
    reverse_cost()
    gain=layer()
    data=main_coefficients()
    assert gain>F('.0017201')
    for (g,c),net,allow in zip(data,('.01698','.01760'),('.0165','.0171')):
        assert g-c*(1-F('.0017201')) > F(net)
        assert F(net)-F(allow) > F('.0004')
    print('margins',*[float(g-c*(1-gain)) for g,c in data])
