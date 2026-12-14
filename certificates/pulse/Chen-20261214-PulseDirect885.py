"""Independent geometric verification of PulseArithmetic885 direct choices."""
from fractions import Fraction as F

def margin(k,v):
    assert v>0,(k,v)
    minima[k]=min(minima.get(k,1),v)

def scale_check(rho,D,beta,adapt):
    global minima
    minima={}
    rho,D,beta=map(F,[rho,D,beta])
    top=F(".32354")
    lo= rho/2-F(".00001")
    delta=F(".00004")
    low=D if not adapt else F((6*rho-5*(top+F(".0001")+F(".101")*(1-rho))-F(".0007"))*10**6//8,10**6)
    cut=F(".465")*rho
    margin("cut",min(lo-cut,rho-D-cut)-delta)
    margin("long1",4*rho-12*D+5*(cut-delta))
    margin("long2",2*rho-4*D+cut-delta)
    margin("low residual",lo-F(25,68)-F(1,17))
    for layer in (low,D):
        tau=(6*rho-8*layer-F(".0007"))/5
        amin=tau-F(".101")*(1-rho)
        if layer==D:
            margin("base marker",amin-beta-delta)
        else:
            margin("adapt upper",amin-top-delta)
        for r in (rho,1):
            for a in (amin,cut):
                E=2*layer-r+delta
                Y=layer-a+delta
                for t in [F(".088236"),2*(E+F(".00001"))]:
                    Q=2*Y+t
                    fee=Q-F(1,2)-(t-E)/2+max(1-rho,F(1,2)-Q)/2+max(1-rho,Q-r+2*a)/2
                    margin("fee",-fee)
        margin("2E",rho/2-2*(2*layer-rho+delta))
        for mu in (rho,1):
            alpha=tau+F(".399")*(mu-rho)
            margin("HB",min(2*mu-5*alpha,mu-2*alpha-F(1,5)))
            margin("I",rho-layer-alpha)
            for lam in (0,(mu-rho)/2):
                for d in (lo,layer):
                    s=(2*alpha-d-4*lam)/3
                    margin("III:s",min(s,d-top-s))
                    margin("III:d-s",2*d-layer-s)
                    margin("III:dual",d+lam-alpha)
                    margin("III:net",mu-5*alpha/6-4*(d+lam)/3-(layer-d)/2)
    print("rho", rho, "low",float(low), {k:round(float(x),8) for k,x in minima.items()})

for r,d,b,m in [(".890",".46660",".310",0),(".885",".46375",".308",0),(".880",".46090",".306",1)]:
    scale_check(r,d,b,m)
