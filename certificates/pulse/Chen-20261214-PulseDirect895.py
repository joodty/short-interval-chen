"""Independent direct-side scale audit for PulseArithmetic895. No analytic assertions."""
from pathlib import Path
from ast import parse, literal_eval, Assign, Name
from fractions import Fraction as F

file = Path(__file__).with_name("Chen-20261214-PulseArithmetic895.py")
tree = parse(file.read_text(encoding="utf-8-sig"))
weights, = (tuple(map(literal_eval,a.value.keys)) for a in tree.body
            if isinstance(a, Assign) and isinstance(a.targets[0], Name)
            and a.targets[0].id == "WEIGHT")
rho, D, beta, m0, delta, sigma, cut, slope = map(F, (
    ".895", ".46205", ".323540", ".088236", ".00004", ".00001", ".403", ".399"))
low = rho/2 - sigma
minimum = {}
def margin(name, x):
    assert x > 0, (name, x)
    minimum[name] = min(minimum.get(name, 1), x)

# Every possible upper endpoint of a positive row actually retained.
stats = [0, 0, 0, 0]
nb = 1024
for p in weights:
    j = len(p)
    if not j:
        continue
    for k in ([j*nb] if j%2 else range(j, j*nb+1)):
        s = F(sum(p)*nb+k, 68*nb)
        e = F(p[0]+1, 68)
        if not j%2 and (D-s < F(2,17) or (s>beta and e>m0)):
            continue
        if s>beta:
            stats[j-1] += 1
            assert j>=2
            margin("m0-smallest", m0-e)
            margin("beta-remainder", beta-F(sum(p[1:])+j-1,68))
            margin("D-s-e", D-s-e)
        margin("D-s-a0", D-s-F(1,17))

# Long Type II: both branches evaluated at the worst endpoints.
margin("long:ymin", low-cut+delta)
margin("long:mark", cut-delta-beta)
margin("long:(7a)", 4*rho-7*D-5*(D-cut+delta))
margin("long:(7b)", 2*rho-3*D-(D-cut+delta))
E = 2*D-rho+delta
margin("b-D", rho-cut-D)
margin("8E<D", D-8*E)
# Short branch b-D <= m0+delta, uniformly bound 2alpha-z from below.
bound = 2*(rho-D-m0-delta)
margin("short:(12) t=m0", bound-D-delta-max(2*(E+sigma),m0)
       -max(0,8*E-bound+D+sigma)-4*E)
for mu,z in [(rho,0), (F(1),0), (F(1),(1-rho)/2)]:
    tau = (6*rho-8*D-F(".0007"))/5 + slope*(mu-rho)
    margin("HB", 2*mu-5*tau)
    margin("Mobius", mu-2*tau-F(1,5))
    margin("Type I", rho-D-tau)
    # alpha >= tau. All minima at alpha=tau by monotonicity.
    alpha = tau
    a = alpha-z
    Y = D-a+delta
    margin("a>beta+delta", a-beta-delta)
    margin("8E<alpha", alpha-8*E)
    margin("8E+beta+sigma<2alpha", 2*alpha-8*E-beta-sigma)
    V = max(0, 8*E-2*alpha+z+D+sigma)
    margin("short:(12) t=Y/2", alpha-Y-max(Y/2,2*(E+sigma))-V-4*E)
    for lam in (0,z):
        for d in (low,D):
            s = (2*tau-d-4*lam)/3
            margin("III s*", s)
            margin("III d-beta-s*", d-beta-s)
            margin("III d-s", 2*d-D-s)
            margin("III d+lam-u3", d+lam-tau)
            margin("III gain", mu-5*tau/6-4*(d+lam)/3-(D-d)/2)
print(len(weights), "rows. Moved smallest count by parity (even in subsum bins)", stats)
for label, x in minimum.items():
    print(f"{label:27s} {str(x):18s} {float(x):.10f}")

# Check reflected profiles from the current candidate, evaluate the conditions
# in their original direction, including the low/high transition within a bin.
from runpy import run_path
from collections import Counter
source = run_path(str(file))
old = run_path(str(file.with_name("Chen-20261214-SoloArithmetic900.py")))
assert source["WEIGHT"] == old["WEIGHT"]
assert (source["H"],source["D"],source["D4"]) == (895000,462050,394800)
labels = {}
source["levels"].__globals__["reflection_geometry"] = lambda l,d,j: labels.update({l:j})
profile, use = source["levels"]()
assert len(labels) == len(profile) == 334
print("profile", min(profile), max(profile), use)
minimum.clear()
def setup(h,alpha,scale):
    z = 1-h
    a,b = alpha-z,h-alpha
    r = 2*h-1
    w = min(1,2*h-rho)
    D0 = scale*w/rho
    return z,a,b,r,D0
for l,val in enumerate(profile):
    alpha0 = F(333000+l*500,10**6)
    scale = F(val,10**6)
    assert scale>F(".3948")
    j = labels[333000+l*500]
    hs = [rho, (1+rho)/2, F(1)]
    def excess(h):
        *_,r,D0 = setup(h,alpha0,scale)
        return D0-r/2+sigma
    for h1,h2 in list(zip(hs,hs[1:])):
        x1,x2 = excess(h1),excess(h2)
        if x1*x2<0:
            hs.append(h1+(h2-h1)*x1/(x1-x2))
    for h in hs:
        *_,r,small = setup(h,alpha0,F(".3948"))
        margin("D4 low",r/2-sigma-small)
        if excess(h)<0:
            continue
        for alpha in [alpha0, alpha0+F(".0005")]:
            z,a,b,r,D0 = setup(h,alpha,scale)
            dlow = r/2-sigma
            margin("y lower", dlow-a+delta)
            Y = D0-a+delta
            E = D0+Y-b
            if j in (6,7):
                assert b>=a
                margin(f"P1:{j} E<tau",b-D0 if j==6 else b-a+delta)
                tau = (j-5)*Y
                margin(f"P1:{j} left", D0+Y+tau-4*E)
                margin(f"P1:{j} right", 2*alpha-z-D0-Y-tau-4*E)
            elif j==5:
                margin("long",4*r-7*D0-5*Y)
            else:
                margin("short E>0",E)
                margin("short b",b-D0-delta)
                m = D0/3
                if j in (2,4):
                    margin("short fifth",a-2*D0/3-delta)
                    m=D0/5
                if j in (3,4):
                    margin("short half",b-D0-m-delta)
                    m=Y/2
                t = Y if j==0 else max(2*(E+sigma),m)
                V = max(0,8*E-2*alpha+z+D0+sigma)
                margin("short 8E",min(alpha,D0)-8*E)
                margin("short 8E+sigma",2*alpha-8*E-sigma)
                margin("short 4E",alpha-Y-t-V-4*E)
for label, x in sorted(minimum.items()):
    print(f"{label:27s} {str(x):18s} {float(x):.10f}")
