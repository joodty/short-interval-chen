"""Scale calculations for a possible direct three-smooth-variable bound.
Only exponents and deterministic arithmetic. Does not verify distribution estimates.
"""
from math import floor

def fee(rho, Y, t, E, C):
    Q=2*Y+t
    K=1-rho
    return Q-.5-(t-E)/2+max(K,.5-Q)/2+max(K,Q-C)/2

def new(rho,D,amin,beta,m0=.088236):
    delta=4e-5
    sigma=1e-5
    c=rho-D-1e-4
    low=rho/2-sigma
    E=2*D-rho+delta
    t=max(2*(E+sigma),m0)
    Y=D-amin+delta
    short=fee(rho,Y,t,E,rho-2*amin)
    L=D-c+delta
    long=fee(rho,L,2*L,E,0)
    sigmax=1.5*amin+.25-.75*rho
    smin=4*D-2*rho+sigmax
    smax=3*(rho-D-amin)
    pre={'short':-short,'long':-long,'smax-smin':smax-smin,
         'hb':rho-2*amin-.2,'preload':amin-beta-delta,
         'I':rho-D-amin-(1-rho)/2,
         'longcut':min(c-amin, low-c),
         'low':low-beta,'dual':low-amin-(1-rho)/2,
         'smin':smin, 'smax':smax, 'sigmax':sigmax,
         'small':D-beta-smin,'either': max(D-beta-smin,smax-beta)}
    pre['split']=min(pre[x] for x in ['short','long','smax-smin','hb','preload','I','longcut','low','dual'])
    pre['all']=min(pre['split'],pre['either'])
    return pre

def fast(rho,D,beta=.0,m0=.088236):
    lo,hi=beta+8e-5,rho/2-.10005
    for _ in range(23):
        m=(lo+hi)/2
        res=new(rho,D,m,beta,m0)
        if res['short']>.00012:
            hi=m
        else:
            lo=m
    return hi, new(rho,D,hi,beta,m0)

def peak(rho,beta,m0=.088236,kind='all'):
    lo,hi=rho/2,.49
    for _ in range(25):
        D=(lo+hi)/2
        amin,r=fast(rho,D,beta,m0)
        if r[kind]>.00002:
            lo=D
        else:
            hi=D
    amin,r=fast(rho,lo,beta,m0)
    return lo, amin, r

if __name__=='__main__':
    for rho in [.89,.885,.88,.875,.87,.865,.86,.85,.84,.83,.817]:
        print("rho",rho)
        for beta,m0,kind in [(0,.058824,'all'),(.306,.088236,'split'),(.306,.088236,'all'),(.32354,.088236,'all')]:
            D,a,r=peak(rho,beta,m0,kind)
            print(f" b={beta:.6f} {kind:5s} D={D:.6f} amin={a:.6f} smin={r['smin']:.5f} smax={r['smax']:.5f} either={r['either']:.5f}")
