"""Endpoint and whole-interval certificates for direct.md.
All lengths in the main check are in units of 10^-6. Python 3.9+.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement

S = 10**6
# h0, x0, L, delta, exponent cap, raw split, marker cap
NEAR = (817000,817000,408490,494500,440200,313625,313550)
FAR = (871250,S,371240,498000,397800,399940,271100)
BOXES = [[194174,65690,64808,37634,34112,22701,20581],
         [82028,75037,60575,51197,46596,37553,31229,28074,27711],
         [120984,63567,55092,51847,36356,34553,34201],
         [55040,54233,53748,51556,39612,37947,36734,34376,34154]]


def check(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def parameters(row, T):
    h,x,L,delta,d,_,mark=row
    w=x-h
    r=h-w
    return w,r,S-r,S-h,F(3*T-x,2),T-w


def envelope(row):
    h,x,L,delta,d,T,mark=row
    w,r,K,k,s,a=parameters(row,T)
    check(x<3*T and 5*T<2*x and T+d<h)
    check(a-mark>=70 and r-2*L==20)
    # Nominal x_split = c - 30 and first target = 2d-r+44.
    check(2*L-r+44==24)
    check(60-44==16)
    # Every bin deviates by -2 to +1. Hence t is within 3 units.
    Q=4*d-2*a-r+111
    diff=4*d-2*r+111
    e=2*d-r+32
    check(2*e<r//2 and 41-32>=9)
    value=2*Q-S+max(K,S//2-Q)+max(k,diff)
    check(value < -200,value)
    lower=4*(d+w)-2*x+s
    upper=2*x-2*s-3*(d+w)
    check(upper-lower>700)
    check(upper-(2*mark-d)>2000)
    check(2*x-2*s-3*(L+w)<L and upper>200 and lower>0)
    print('near' if h==x else 'far', '2W2 <=',value,'T3 range',lower,upper,
          'width',upper-lower,'marker margin',upper-(2*mark-d))


def subsets(indices, exps):
    for k in range(len(indices)+1):
        for u in combinations(indices,k):
            yield u,sum(exps[i] for i in u)


def routine_interval(exps, r,K,k,splits,margin):
    # exps[i] +/- 1 ppm. Use upper endpoints for all increasing variables.
    xs,ys,z1,z2=splits
    X,Y,T1,T2=[sum(exps[i]+1 for i in u) for u in splits]
    t=T1+T2
    tmin=sum(exps[i]-1 for u in [z1,z2] for i in u)
    q=2*Y+t
    b=X+2*Y-r
    # E <= b+a. Q-Qbaseline and E are maximized simultaneously
    # by using the corresponding upper endpoints, -t by the lower end.
    z=2*q-S-tmin+b+max(K,S//2-q)
    upper=min(tmin-b-margin,(r-2*b-margin)//3,
              -z-k-margin, (r-q-z-margin)//3)
    return X+margin, upper


def word(u):
    return ''.join(str(i+1) for i in u) or '-'


def boxes(exps):
    k0=len(exps)
    fw=sum(exps)<400000
    h,x,L,delta,*_=row=FAR if fw else NEAR
    T=399920 if fw else 313950
    w,r,K,k,s,a=parameters(row,T)
    lo,hi=sum(exps)-k0,sum(exps)+k0
    margin=30
    check(lo>L and hi+T<h and 5*T<2*x and 3*T>x)
    check(k0%2 and lo+3*(exps[-1]-1)>delta)
    check(all(i-j>2 for i,j in zip(exps,exps[1:])))
    check(exps[0]+1<346000 and exps[1]+1<95000)
    check(exps[0]-1>95000 or exps[0]+1<95000)
    for j in range(2,k0+1,2):
        check(sum(exps[:j])+j+2*(exps[j-1]+1)<delta)
    A=4*(hi+w)-2*x+s
    B=2*x-2*s-3*(hi+w)
    indices=tuple(range(k0))
    gap,Y=max((min(y-len(i)-A,B-y-len(i)),i)
              for i,y in subsets(indices,exps))
    check(gap>margin)
    choices=[]
    for yi,amount in subsets(indices,exps):
        if not yi:
            continue
        xi=tuple(j for j in indices if j not in yi)
        if hi-amount>=r//2+50:
            continue
        for sub,_ in subsets(yi,exps):
            for z1,z2 in [(sub,()),(yi,sub)]:
                split=(xi,yi,z1,z2)
                mn,mx=routine_interval(exps,r,K,k,split,margin)
                if mx>=max(a,mn):
                    choices.append((mx,mn,split))
    chain=[]
    while 2*a<r:
        jump=max((c for c in choices if c[1]<=a),default=None)
        check(jump and jump[0]>a,exps,a)
        t,mn,(xi,yi,z1,z2)=jump
        chain.append(f"{a}-{min(t,r//2)}:{word(yi)}/{word(z1)}/{word(z2)}")
        a=t
    print("d",lo,hi,"T3 y",word(Y),"margin",gap,"Type II",len(chain))
    print(" ".join(chain))


def assign(weights,D):
    remain=list(D)
    for w in sorted(weights,reverse=True):
        j=max(range(len(D)),key=remain.__getitem__)
        remain[j]-=w
    return remain


def covering():
    count=0
    for seq in combinations_with_replacement(range(1,12),5):
        if any(2*x-sum(seq[:i])>3 for i,x in enumerate(seq)):
            continue
        n=sum(seq)
        for a in range(n+1):
            for b in range(n-a+1):
                rem=assign(seq,(a,b,n-a-b))
                check(min(rem)>=-1 and max(rem)<=2,seq,rem)
                count+=1
    print("Three-bin assignments",count)


if __name__ == "__main__":
    envelope(NEAR)
    envelope(FAR)
    for values in BOXES:
        boxes(values)
    covering()
