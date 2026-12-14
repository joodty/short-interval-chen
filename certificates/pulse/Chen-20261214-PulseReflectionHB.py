"""Independent rational vertex check of reflection HB. All inputs in millionths."""
from fractions import Fraction as F
from itertools import product

M=10**6

def vertices(h,D0,tau,mid):
    assert h>=817000 and 2*D0<h and 5*tau<2*M and 340*(M-2*tau)>45000000
    assert tau<mid<448000
    bounds={}
    def verify(name,x):
        assert x>0,(name,x)
        bounds[name]=min(x,bounds.get(name,x))
    zmax=M-h
    low=h-500010
    K=M-h
    S=F(3*tau-M,2)
    dmin=low
    verify("sigma<d",dmin-S)
    for nu in [F(h),F(M+h,2),F(M)]:
        zeta=M-nu
        r=M-2*zeta
        D=F(D0,h)*min(M,2*nu-h)
        verify("long",nu-D-tau)
        verify("switch",r/2-2*D/3-200)
        verify("head",tau-zeta-40-D/3)
        for lam,d in product([0,zeta],[dmin,D]):
            bottom=[F(0),4*(d+lam)-2*M+S]
            top=[d,2*M-2*S-3*(d+lam)]
            for u,v in product(top,bottom):
                verify("triple",u-v-(D-d))
        for method,i,j in [(6,tau,mid),(1,mid,448000),(0,448000,500000)]:
            for alpha in (i,j):
                a=alpha-zeta
                b=nu-alpha
                Y=D-a+40
                E=2*D-r+40
                verify("zero",b-2*E)
                if method==6:
                    # y/2-E0 >= (a+2b-3D-40)/2, except for an atom p*>2y/3.
                    verify("6regular",(a+2*b-3*D-40)/2)
                    verify("6exception",b-a+40-2*D/5)
                    t=2*Y/3
                    t2=Y/3
                elif method==1:
                    verify("1regular",b-D)
                    t=Y
                    t2=0
                else:
                    # 2y-E0=b-x >= b-a+40
                    verify("0regular",b-a+40)
                    t=2*Y
                    t2=Y
                verify("small-R",K-7*(2*Y)/64)
                Q=2*Y+t
                # V2 enlarged by ignoring Q0 inside the min in V1.
                for m,n in product([K,F(M,2)-Q],[K,K+Y+t2-(b-a)]):
                    verify(f"method{method}",M+t-E-2*Q-m-n)
    return bounds

def check():
    for params in [(859000,391400,393700,402000),(858000,390400,393700,402500)]:
        b=vertices(*params)
        print(params)
        print({k:str(v) for k,v in b.items()})
    try:
        vertices(858000,390400,393700,402000)
    except AssertionError as err:
        assert err.args[0]==("method1",-1040),err
        print("rejected alternative",err)
    else:
        raise AssertionError("missed invalid cut")

if __name__=="__main__":
    assert __debug__
    check()
