"""Numerical identities in transfer_hankel.md. Uses numpy, not a proof of asymptotic bounds."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from itertools import product
import numpy as np


def build(p):
    v=np.arange(1,p,dtype=np.int64)
    inv=np.array([0]+[pow(int(j),-1,p) for j in v])
    zeta=np.exp(2j*np.pi*np.arange(p)/p)
    a=np.arange(p)[:,None]
    k2=zeta[(v+a*inv[v])%p].sum(axis=1)/np.sqrt(p)
    k3=(k2[v]*zeta[(a*inv[v])%p]).sum(axis=1)/np.sqrt(p)
    assert np.max(np.abs(k2.imag))<1e-11
    def corr(K):
        f=K[(v[:,None]*v[None,:])%p]
        return ((f*zeta[v])@f.conj().T)/np.sqrt(p)
    raw=corr(k3)
    z=v[1:]
    # Möbius pullback, two successive ordinary Kloosterman kernels.
    G=k2[(v[:,None]*z[None,:]*inv[(1-z)%p])%p]
    H=k2[(v[:,None]*z[None,:])%p]
    via=(G@H.T)/np.sqrt(p)-p**(-2.5)
    # Actual pair of Fourier transforms.
    F=zeta[(z[:,None]*v[None,:])%p]
    D=zeta[(inv[v,None]*v[None,:])%p]
    via2=G@F@D/p-p**(-2.5)
    assert np.max(np.abs(via-raw))<1e-10
    assert np.max(np.abs(via2-raw))<1e-10
    M=corr(k3+1/(p*(p-1)))
    assert np.max(np.abs(M-np.conj(M[::-1,::-1].T)))<1e-10
    return M,v,inv


def test(p):
    M,v,inv=build(p)
    T=0.
    degenerate=0
    max4=0.
    for A,B in product(v,repeat=2):
        gamma=B*inv[A]**2%p
        delta=A*inv[B]**2%p
        tmp=M[(gamma*v[:,None])%p-1,(delta*v[None,:])%p-1]
        L=M*np.conj(tmp)
        G=L@L.conj().T
        if gamma**2*delta%p==1 and gamma*delta**2%p==1:
            degenerate+=1
        else:
            max4=max(max4,float(np.vdot(G,G).real)/p**3)
        T+=float(np.vdot(G,G@G).real)
    assert degenerate<=9
    T/=len(v)**8
    if p<=7:
        # Compute every six-cycle directly on the nonzero torus.
        grid=np.indices([len(v)]*6,dtype=np.int16)+1
        m,n=grid[:3],grid[3:]
        out=np.zeros(tuple([len(v)]*6),dtype=np.complex128)
        for a,b in product(v,repeat=2):
            x,y=b*inv[a]**2%p,a*inv[b]**2%p
            R=M[(x*inv[m])%p-1,(y*inv[n])%p-1]
            S=M[(x*inv[np.roll(m,-1,axis=0)])%p-1,(y*inv[n])%p-1]
            out+=np.prod(R*np.conj(S),axis=0)
        direct=np.mean(np.abs(out/len(v)**2)**2)
        assert abs(direct-T)<1e-10,(p,direct,T)
    print('p',p,'six-cycle energy times p^1.5',round(T*p**1.5,6),
          'largest generic fourth trace / p^3',round(max4,6),
          'exceptional dilations',degenerate)


if __name__=='__main__':
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        test(p)
