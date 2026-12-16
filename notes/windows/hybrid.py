"""Complete disjoint accounting for the BARE three-prime box only.
Requires box.py, boxwide.py, far_box.py. Unit tests pivot.py & rough.py
certify both numerical bounds used here. Do not run with -O.
"""
from fractions import Fraction
from functools import lru_cache
import box, boxwide, far_box
from box import F, upper, fmt
assert __debug__
def choose(H,Z,P,Q,R):
    # units 1e-5. Covers every h>=H and zeta<=Z. Uniform strict gaps.
    d=P+Q+R
    if 7*d+5*Q >= 4*H-3*Z or 3*d+5*Q>=2*H-Z: return None
    if 2*(d-3700)>=H-Z or 2*(P+R)>=H-Z: return None
    for s,c,key in [(4615,1054,4),(4700,1510,5)]:
        if (P+R+Z)*10000>=s*(H+Z):continue
        if d*10000+s*(H+Z)>=10000*H:continue
        return c*F//1000,key

def near_cell(h,p,q,r,w,step=25,eps=2):
    P,Q,R=p+w,q+w,r+w
    d=P+Q+R
    if 2*d<h:return 0,0
    val=box.utop(p,q,r,w,w,w)
    owner=6; c=upper(F*(h+d),h-d)
    sol=box.conditions(p,q,r,w,w,w,eps)
    if sol:
        t,s,i,j=sol
        gap=box.c45(t)
        if 2*s>3*t-h:
            owner=1;c=gap
        else:
            owner=2;e=box.altc(t,s,eps)
            if s > max(((3*t-h-1)//3//step+1)*step, 5*t-2*h+step)+eps:
                v=boxwide.c3_fast(t,s,step,eps)
                if v<e:owner=3;e=v
            c=e+gap
    opt=choose(h,0,P,Q,R)
    if opt and opt[0]<c:c,owner=opt
    return upper(c*val,F),owner

def near(h,w):
    box.H=h;box.c3.cache_clear();boxwide.c3_fast.cache_clear()
    n=[0]*7;fees=[0]*7
    priced=[];original=0
    for p in range(32800,34400,w):
        boxwide.rows.cache_clear()
        for q in range(4400,5000,w):
            for r in range(3700,4400,w):
                fee,k=near_cell(h,p,q,r,w)
                n[k]+=1
                fees[k]+=fee
                if k!=6:priced.append((fee,p,q,r))
                if p>=33400 and q>=4500 and r>=4000:
                    original+=fee
    assert sum(n)*w**3==1600*600*700
    print('near',h,'mesh',w,'BV, triple, semi, square, 65, 67, BT', n)
    print('fees',*[fmt(v) for v in fees])
    print('full',fmt(sum(fees)),'no-BT set',fmt(sum(fees[:-1])),'old obstruction new price',fmt(original))
    if h==81700:
        cnt=s=0
        for v,p,q,r in sorted(priced):
            if s+v>1649*F//100000:break
            cnt+=1;s+=v
        print('subcollection at price .01649',cnt,'of',sum(n),fmt(s))
    if w==25 and h==81700:
        assert cnt==20365 and sum(fees)*10000<620*F
    if w==25 and h==83800:assert sum(fees)*1000000<15809*F and n[-1]==0
    return n,fees

def far(zeta,step=25,gain=True):
    f=far_box
    H=f.H0;M=f.M;eps=f.EPS;sf=f.SCALE
    x=H+zeta
    sig2=3*(344000+zeta+eps)-x
    assert zeta<=37000 and 832000+100 < H-zeta
    assert 4*(438000+zeta)-2*x+sig2+4 < 328000
    assert 2*(438000-21000)<H-zeta
    assert sig2+4 < 2*(H-zeta-688000-2*eps) and sig2+4<328000-2*zeta
    assert (344000+zeta+eps)*100<42*x and sig2+4 < 236000
    assert (H-2*344010-zeta)>145000 and 2*(118000+zeta)<328000
    # broad 67-bin estimate for every replacement corner, in millionths
    assert 7*438000+5*50000<4*H-3*zeta
    assert 3*438000+5*50000<2*H-zeta
    assert (388000+zeta)*100<47*x and 47*x+43800000<100*H
    assert 2*401000<H-zeta
    fees=[0]*4
    mass={}
    for r in range(37000+step,44000+step,step):
        for q in range(44000+step,50000+step,step):
            y=r+q
            lo,L=mass.setdefault(y,(r,[0]))
            assert lo+(len(L)-1)*step==r
            L.append(upper(sf*step**2,(q-step)*(r-step))+L[-1])
    for p in range(328000+step,344000+step,step):
        t=p+zeta+eps; ss=3*t-x
        triple,one=f.composite(Fraction(t,x))
        for y,(lo,L) in mass.items():
            if 2*(p+y)+eps<H-zeta: continue
            den=66*(p-step)*(498000-p-y)
            cut=4*H-3*zeta-7*p-10*y-eps
            j=min(len(L)-1,max(0,f.ceildiv(cut-2*lo,2*step)))
            cap=2*(H-2*p-y-eps)-zeta
            if gain:cap+=max(0,cap-2*y)
            if j:
                u=upper(200*step*L[j]*M,den)
                k=0 if cap>ss else 1
                fees[k]+=upper(u*(one if k else triple),sf)
            if j<len(L)-1:
                # r suffix failed original two-column bound. Reassign once.
                u=upper(200*step*(L[-1]-L[j])*M,den)
                fees[3]+=upper(u*151,100)
    print('far zeta',zeta,'gain',gain,'triple, hinge, 65, 67',*[float(a/sf) for a in fees])
    print('sum',sum(fees),'/',sf,sum(fees)/sf)
    return Fraction(sum(fees),sf)

if __name__=='__main__':
    for h in [81700,83700,83800,84000]:
        n,v=near(h,25)
    assert sum(v)*100000<1313*F
    for z,g in [(35000,False),(37000,True)]:
        s=far(z,25,g)
        assert s<Fraction(163,10000)
