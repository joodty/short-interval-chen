"""Independent affine checks for the .908 signed sieve route.
Uses only the candidate's WEIGHT map and certified profile as input data.
No Lean, LP solver, retrieval or floating-point comparisons are needed.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from pathlib import Path
from runpy import run_path

from sys import argv
def e(i):
    return F(i, 10**6)

params = [906000,467600,405800] if '906' in argv else [908000,468700,407800]
rho, level, fallback = map(e, params)
rough, marker = F(4,52), F(16,52)
tau = (6*rho-8*level-e(700))/(5*rho)
y_pad, t_pad, gap, sigma, tiny = map(e, [40, 10, 100, 10, 1])
low = rho/2-e(10)
long = e(400000)
margins = {}

def positive(label, x):
    assert x > 0, (label, x)
    margins[label] = min(margins.get(label,x),x)

def vertices(constraints):
    """Halfspaces w*mu+x*alpha+y*zeta+z>=0 over rational coefficients."""
    for triple in combinations(constraints,3):
        a = [[F(i) for i in row] for row in triple]
        for j in range(3):
            pivot = next((k for k in range(j,3) if a[k][j]),None)
            if pivot is None:
                break
            a[j],a[pivot] = a[pivot],a[j]
            a[j] = [x/a[j][j] for x in a[j]]
            for k in range(3):
                if k!=j:
                    a[k] = [x-a[k][j]*y for x,y in zip(a[k],a[j])]
        else:
            pt = tuple(-row[-1] for row in a)
            if all(sum(z*x for z,x in zip((*pt,1),row)) >= 0 for row in constraints):
                yield pt

def short(label,D,mu,alpha,zeta,Tbounds):
    a,b,r = alpha-zeta,mu-alpha-zeta,mu-2*zeta
    E0,Y = 2*D-r+y_pad, D-a+y_pad
    positive(label+' diagonal',b-D-t_pad)
    positive(label+' 8E vs D',D-8*E0-sigma-tiny)
    positive(label+' 8E vs alpha',alpha-8*E0-sigma-tiny)
    # If u=0 we take S=1. Otherwise s<=8E-2alpha+D+sigma+tiny.
    # Hence s+v <= max(0,8E0-2alpha+zeta+D+sigma+tiny).
    SV = max(F(0),8*E0-2*alpha+zeta+D+sigma+tiny)
    for T in Tbounds(Y,E0):
        positive(label+' 4E',alpha-Y-T-4*E0-SV)
    if label.startswith('dir'):
        positive(label+' nonmarker',a-marker-y_pad)

def direct():
    A = [(1,0,-2,-rho),(-1,0,0,1),(0,0,1,0),
         (-tau,1,0,0),(1,-2,0,0)]
    for mu,alpha,zeta in vertices(A):
        positive('dir I',rho-level-tau*mu)
        positive('dir II alpha',alpha-zeta-marker-y_pad)
        positive('dir II long',4*(mu-2*zeta)+5*long-12*level-5*y_pad)
    ct = []
    for side in [-1,1]:
        B = A + [(0,-1,1,long),(side,-side,-side,-side*(level+rough+gap))]
        ps = set(vertices(B))
        assert ps
        ct.append(len(ps))
        for m,a,z in ps:
            short('dir half' if side==1 else 'dir max',level,m,a,z,
                  lambda y,E:[(y/2 if side==1 else rough)+t_pad,2*E+t_pad])
    print('direct vertices by branch',ct)
    for mu in [rho,F(1)]:
        for lam in [F(0),(mu-rho)/2]:
            for d in [low,level]:
                t = tau*mu
                star = (2*t-d-4*lam)/3
                positive('dir III lower',star)
                positive('dir III upper',d-marker-star)
                positive('dir III cost',mu-5*t/6-4*(d+lam)/3-(level-d)/2)

def reflection(profile):
    possible = Counter()
    for i,scaled in enumerate(profile):
        assert scaled>=params[2]
        caps = []
        for nu in [rho,(1+rho)/2,F(1)]:
            z = 1-nu
            u = min(F(1),2*nu-rho)
            D = e(scaled)*u/rho
            positive('fallback',nu-F(1,2)-fallback*u/rho-e(10))
            for alpha in map(e,(333000+500*i,333500+500*i)):
                caps.append((D,alpha,z))
        def verify(choice):
            for D,alpha,z in caps:
                a,b,r = alpha-z, 1-alpha-z, 1-2*z
                label = 'ref'+str(choice)
                if choice==5:
                    positive(label+' long',4*r+5*a-12*D-5*y_pad)
                    continue
                if choice in (2,4):
                    positive(label+' drop',a-2*D/3-y_pad)
                if choice in (3,4):
                    positive(label+' complement',b-D-D/(3 if choice==3 else 5)-gap)
                def Tb(y,E):
                    if choice==0:
                        return [y]
                    limit = D/(2*choice+1) if choice<3 else y/2
                    return [limit+t_pad,2*E+t_pad,t_pad]
                short(label,D,F(1),alpha,z,Tb)
        ok = []
        for j in range(6):
            old = margins.copy()
            try:
                verify(j)
            except AssertionError:
                pass
            else:
                ok.append(j)
            finally:
                margins.clear()
                margins.update(old)
        assert ok, (i,scaled)
        verify(ok[0])
        possible[ok[0]] += 1
    print('first passing branch counts',sorted(possible.items()))

def weights(table):
    for p,w in table.items():
        assert 0<w<=1000000 and tuple(sorted(p))==p
        assert all(4<=z<16 for z in p)
        assert len(p)<=3 and sum(p)+len(p)<=16
        if not len(p)%2:
            assert (level-F(sum(p)+len(p),52))/rough>2
    def score(p):
        return sum((-1)**len(c)*w*prod_binom(p,c) for c,w in table.items())
    def prod_binom(p,c):
        z=1
        from math import comb
        for x in set(c):
            z*=comb(p.count(x),c.count(x))
        return z
    def walk(p,left):
        if p:
            t=52-sum(p)
            if len(p)<=2:
                assert score(p)<=1000000
            elif 1<=t<len(p) and score(p)>0:
                counted[len(p)]+=1
                if len(p)==3:
                    assert p[-1]<=32
        for i in range(p[-1] if p else 4,left+1):
            walk(p+(i,),left-i)
    counted=Counter()
    walk((),51)
    print('positive simplex cells',sorted(counted.items()))

if __name__=='__main__':
    assert __debug__
    source=run_path(str(Path(__file__).with_name('Chen-20261214-SoloArithmetic.py')))
    source['levels'].__globals__.update(zip(('H','D','D4'),params))
    print('params', params)
    direct()
    reflection(source['levels']()[0])
    weights(source['WEIGHT'])
    print('smallest strict slacks')
    for k,v in sorted(margins.items(),key=lambda x:x[1])[:10]:
        print(k,v)
