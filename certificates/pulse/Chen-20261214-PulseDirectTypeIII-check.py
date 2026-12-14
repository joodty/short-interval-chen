"""Exact scale check for the additional completion in PulseDirectTypeIII.md."""
from fractions import Fraction as F

def check(X,Y,t0,verbose=True):
    H,D,amin = map(F, (X,Y,t0))
    sigma_limit = 3*amin/2+F(1,4)-3*H/4
    ell = 4*D-2*H+sigma_limit
    upper = 3*(H-D-amin)
    cut = min(H/2, amin)
    delta = F(".00004")
    xi = F(".00001")
    low = H/2-xi
    E = 2*D-H+delta
    T = max(2*(E+xi), F(1,17))
    Y = D-cut+delta
    Q = 2*Y+T
    fee = Q-F(1,2)-(T-E)/2+max(1-H,F(1,2)-Q)/2+max(1-H,2*D-H+2*delta+T)/2
    assert 2*amin < H-F(".2") and D+amin+(1-H)/2 < H
    assert low-amin-(1-H)/2>0
    assert 2*E < H/2 and fee<0
    assert ell>upper
    guard = F(".00003")
    mark = F(".2")
    assert low>max(ell+guard,mark)
    assert upper>mark+guard
    # If the old upper bound minus s is no more than guard,
    # s>=upper-guard, s<=l+guard+D-d, upper_at_box>=upper+3(D-d).
    sigmin = upper-2*guard-(4*D-2*H)
    fixmax = D-upper+guard
    fixmin = low-ell-guard-(D-low)
    assert fixmin>F(".20")-F(".05")
    A = F(".088")
    start = F(".020")
    Pmax = max(start+F(1,17),fixmax-3*A/2)
    assert F(1,17)<A
    assert start+F(1,17)<fixmin
    theta = F(".001")
    lam = (1-H)/2
    gstar = min(sigmin-A-theta,start/2,(sigmin-lam)/2,sigmin-(Pmax+lam)/2)
    gain = min(theta,gstar/16)
    assert gstar>0
    assert upper+2*gain-ell-guard>guard
    if verbose:
        for key in ["H","D","amin","sigma_limit","ell","upper","E","T","Q","fee","sigmin","fixmax","fixmin","Pmax","gstar","gain"]:
            print(f"{key:16s}",float(locals()[key]))
        print("extra upper margin",float(upper+2*gain-ell-guard))

if __name__=="__main__":
    check(".870",".464145",".334224")
