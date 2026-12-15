"""Exact full-tail costs. Requires numpy and adjacent triple_* files.
Run python -B triple_whole.py.
"""
from fractions import Fraction as F
import numpy as np
from triple_check import boxes, region
from triple_band import levels


def ratio(x,y,z):
    D=498000-x-y-z
    T=F(3*(371200-z-500),D)
    assert T>2
    if T>=3:return F(1)
    # 3 log(T-1)/T is increasing on [2,3].
    h=(T-2)/T
    return 6*(h+h**3/3+h**5/5)/T


def selected():
    x,y,z,h=np.array([q for q in boxes() if region(*q)],dtype='int64').T
    # The last 0.0005-wide box is used only for selecting a convenient
    # set of s. No coefficient eligibility is assumed for all of it.
    top=35000
    good=(levels(top,x,y,z)<=428300)&(x+y+z+top+2000<=409500)
    x,y,z=x[good],y[good],z[good]
    b=np.full_like(x,0)
    for ell in range(15000,35500,500):
        b=np.maximum(b,levels(ell,x,y,z))
    ix=b<=428300
    return [tuple(map(int,q))for q in zip(x[ix],y[ix],z[ix],b[ix])]


def costs():
    S=selected()
    assert len(S)==681
    upper,lower=0,0
    weighted=[F(0)]*4
    for T in (425000,426000,427000,428000,428300):
        upper,lower=0,0
        weighted=[F(0)]*4
        n=0
        for x,y,z,t in S:
            if t>T:continue
            n+=1
            assert 42000<=x and x+500<=y and y+500<=76500
            assert 235800<=z and z+500<=263800
            d=x+y+z+1500
            assert d<=373800 and d-1500>=371300
            assert 498000-z<371200
            assert 3*35300+373800<498000
            assert 2*y+3*500+z<=437400
            assert 3*(371200-z-500)>2*(498000-x-y-z)
            assert y+500<95000 and 498000-371300<3*76500
            q=ratio(x,y,z)
            hi=F(500**3,x*y*z)
            lo=F(500**3,(x+500)*(y+500)*(z+500))
            upper+=hi
            lower+=lo
            a=2*hi*10**6/(498000-d)
            h=F(2*10**6,373240)
            p=F(2*10**6,373240+x+y)
            sp=F(2*10**6,524240)
            # direct, direct + subtraction, step spectrum, step spectrum + subtraction
            for j,c in enumerate((h+p,h+p-(p-1)*q,2*sp,2*sp-(sp-1)*q)):
                weighted[j]+=a*c
        limits={425000:(48,952,746),426000:(136,2648,2071),427000:(296,5573,4349),
                428000:(535,9771,7614),428300:(681,12296,9576)}
        target,pure,hybrid=limits[T]
        assert n==target and weighted[1]<F(pure,10**6) and weighted[3]<F(hybrid,10**6)
        assert 524240+347000<871250 and 373240+498000<871250
        if T==428300:
            assert lower>F('.000100364') and upper<F('.000102366')
        print('threshold',T,'boxes',n,'harmonic bounds',float(lower),float(upper),
              'costs',*[float(q) for q in weighted])


if __name__=='__main__':costs()
