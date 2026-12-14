from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
import sys
spec=spec_from_file_location("aug",Path(__file__).with_name("Chen-20261214-PulseArithmeticAugment.py"))
aug=module_from_spec(spec)
spec.loader.exec_module(aug)
aug.install()
w=aug.w
a=w.a
M=10**6
old_top=w.top
orig=a.choose
orig_limits=aug.limits


@lru_cache(None)
def checked_limits(h,d,m,n):
    E=2*d-h+40
    Ymin=d-aug.CUT+40
    Vmax=max(0,(2*E+20-Ymin+1)//2)
    assert 2*(E+Vmax)<h//2-100
    assert d<h and Ymin>=30
    return orig_limits(h,d,m,n)


@lru_cache(None)
def cap(h):
    y=old_top(h)
    return max(d for d in range(y,y+100,10) if all(
        w.first(h,d,mu)<=w.third(h,d,mu) for mu in (h,M)))


def choose(h,dtop,p,top):
    d0=orig(h,dtop,p,top)
    if d0==dtop or d0<=h//2:
        return d0
    upper=a.up(top*M,68*a.BIN)
    movable=bool(p) and (p[0]+1)*M<=88236*68
    rest=a.up((sum(p)-p[0]+len(p)-1)*M,68) if movable else M
    for d in range(d0+450,d0,-50):
        if upper<=323540 and w.ok(h,d,p,upper):
            return d
        if movable and upper*68+(p[0]+1)*M<=d*68 and rest<=323540 and w.ok(h,d,p[1:],rest):
            return d
    return d0


def run(h,k):
    a.BIN=512*k
    orig.cache_clear()
    a.choose=choose
    w.limits=checked_limits
    w.top=cap
    return w.direct(h,160000*k)


if __name__=='__main__':
    run(858000,1)
