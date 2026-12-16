"""用 beta 积分逐项检查 far_square.md 中的矩多项式。"""
from fractions import Fraction as F
from math import comb, factorial as fac

def polynomial(order):
    # F(t) = f(1-t/U). 每项为 t^(2+r) (1-t/U)^(k+l-n) 的 beta 积分。
    coeff = (60, -108, 81, -23)
    ans = [F(0)] * (order+4)
    for k,c in enumerate(coeff, 3):
        for l,d in enumerate(coeff, 3):
            for i in range(4):
                for j in range(4):
                    n = i + j
                    b = order+n-3
                    if b < 0:
                        continue
                    for r in range(b+1):
                        f = c*d*comb(3,i)*comb(3,j)*comb(b,r)*(-1)**r
                        ans[b-r] += F(fac(order)*f*fac(k)*fac(l)*fac(2+r)*fac(k+l-n),
                               200*fac(k-i)*fac(l-j)*fac(3+r+k+l-n)*fac(b))
    ans[order] -= 1  # t=1 单独去掉
    return ans



if __name__ == "__main__":
    coeff = polynomial(2)
    expected = [F(-1554411,5005000),F(215217,125125),F(-112657,28875),
                F(174637,38500),F(-29417,14000),F(30631,52500)]
    assert coeff == expected
    print("J coefficients from z^2 to z^(-3)", *coeff)
    j = sum(c*F(1,2)**(2-i) for i,c in enumerate(coeff))
    assert 0 < j < F(2216,1000)
    print("J(1/2)", j, float(j))
