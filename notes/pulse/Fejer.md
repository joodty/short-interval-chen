# 同时保留两次移位的符号

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日，补充推导。这里给出比正部平均判据（项目模块 `PulseMean`）更适合尝试傅里叶方法的一条充分条件。各输入有本地 Lean 证明，以下重新安排求和和 Cauchy 的次序，整条新推导仍是纸面论证。

## 1　声明

沿用[四角稿](Conductors.md)的指标、$M_{ij}, C(h,g), \kappa$ 和失败条件。记 $L=\log N$，$U=\lfloor N^{0.203}\rfloor$，$P,S\subseteq\{0,\ldots,U\}$，$p=|P|\ge L^{29}$，$s=|S|\ge L^{154}$。令 $r_P(h)$ 是 $P^2$ 中绝对差为 $h$ 的有序对数，$r_S(g)$ 同理。定义
$$
 \mathcal W(P,S)=
 \sum_{h=1}^U\sum_{g=1}^U r_P(h)r_S(g) C(h,g).
$$
每一个充分大的失败目标都迫使
$$
 \boxed{\qquad \mathcal W(P,S)>8\kappa^2 p^2s^2 H/L^{17}.\qquad} \tag{F1}
$$
因此可只尝试一组 $P,S$。特别地取两者均为整段，此时 $r_P(h)=2(U+1-h)$ 对 $h>0$ 成立。两个核都是三角权。左右两次的零移位均已排除。不能把三角权直接拿掉，因为求和项可正可负。

## 2　先平均再选取

用一阶去对角（项目模块 `SoloDifference`）中的 differences，配合本轮对角上界（项目模块 `PulseDiagonal`）和有序对改写（项目模块 `SoloLag`）及方向对称（项目模块 `PulseOrient`），得
$$
 \sum_{h>0}r_P(h) Z_h>20\kappa p^2 H/L^6,\qquad
 Z_h=\mathrm{signal}(N,A,H,h).
$$
保留整个和。由加权 Cauchy（项目模块 `PulseWave`）的 wipe，
$$
 Z_h^2\le 8 L^5 B_h,\qquad
 B_h=\sum_j j\left(\sum_i M_{ij}M_{i,j+h}\right)^2.
$$
结合 $\sum_{h>0}r_P(h)=p(p-1)\le p^2$ 得
$$
 \sum_{h>0}r_P(h) B_h>50\kappa^2 p^2 H^2/L^{17}. \tag{F2}
$$
这里只在总和为正后才平方，完全没有假设每个 $Z_h$ 非负。

由纵向移动平均（项目模块 `PulseSlide`）的 slide、detach 和四角展开（项目模块 `PulseCorner`），对每个 $h$ 都有
$$
 s^2 B_h\le3H\left(\sum_{g>0}r_S(g)C(h,g)+sD_h\right),
 \quad D_h=\sum_{i,j}(M_{ij}M_{i,j+h})^2 .
$$
twin_bound（项目模块 `PulseTwin`） 与同一移动平均文件中的 four_finance 给出 $sD_h\le8\kappa^2s^2H/L^{17}$。对 $h$ 加权求和，代回 (F2)，得到
$$
 \mathcal W(P,S)>(50/3-8)\kappa^2 p^2 s^2 H/L^{17}
 =\tfrac{26}3\kappa^2p^2s^2H/L^{17}.
$$
因 $26/3>8$，这证明 (F1)。所有下界均只在原有窗口中求和，序列延拓到窗外的值为零。

## 3　对原问题的用途和限制

[尾项引理 (2)](Conductors.md)若成立，可对每个 $h,g$ 先删除 $E_j>N^{0.01}$ 的分母组。按 $\sum r_P\sum r_S\le p^2s^2$，总误差至多 $p^2s^2 H N^{-0.0025+o(1)}$。因此证明余下的有符号三角权和至多 $4\kappa^2 p^2s^2 H/L^{17}$ 就够了。这里未得出该上界。

与正部平均所需的 $L^{-200}$ 相比，此处只要保留 $L^{-17}$ 的相同量级和一个足够小的常数，而且可以利用不同移位之间的抵消。交代两次平均的顺序是必要的。单从“大量移位分别很大”这句话不能得到 (F1)。

## 4　等价的局部矩阵展开与一种仍待证明的上界

将 $M$ 零延拓至整数平面，取 $P=S=\{0,\ldots,U\}$，记 $q=U+1$。在每个平移 $(u,v)$ 上定义实矩阵
$$
 A_{u,v}=\big(M_{u+a,v+b}\big)_{0\le a,b\le U}.
$$
先对全部平移求和，再展开 $\|A_{u,v}A_{u,v}^{\mathsf T}\|_F^2$。每个偏移对的绝对差正好是 (F1) 的 $h,g$。把两条轴次序颠倒的项重标号，得到
$$
 \mathcal W(P,S)\le\sum_{u,v\in\mathbb Z}\|A_{u,v}A_{u,v}^{\mathsf T}\|_F^2
 \le\sum_{u,v}\|A_{u,v}\|_{\rm op}^2\|A_{u,v}\|_F^2 .
$$
第一步多计的两种零差项都是非负的平方积。第二步对每个矩阵的奇异值求和。这里 $F$ 下标是 Frobenius 范数，op 表示欧氏算子范数。又有
$$
 \sum_{u,v}\|A_{u,v}\|_F^2=q^2\sum_{i,j}M_{ij}^2
 \le128q^2H(1+\log N)^{76}.
$$
确实，非零位置个数不超过 $\sum_{l<n\le R}\tau(n)\le32H(1+\log N)^{16}$，由三次约数矩（项目模块 `PulseMoment`）即可。再用四次矩（项目模块 `PulseFour`）的 $512H(1+\log N)^{136}$ 和 Cauchy。

所以一条很直接、可能偏强的充分条件是每个小方块满足 $\|A_{u,v}\|_{\rm op}\ll q/L^{47}$，这会给出 $O(q^4H/L^{18})$，与 (F1) 矛盾。也可只要求以 $\|A_{u,v}\|_F^2$ 为权的算子范数平方平均达到同样的节省。此处没有证明这个界。它把需要抗衡的结构写成了明确的局部矩阵问题，仍须使用真实筛系数与共同分子 $N$。

### 小规模恒等式检查

以下代码对 168 个可正可负的矩阵核对含对角的等式、去掉对角后的不等式及方块覆盖次数。它仅是有限核对，未估计真实筛矩阵的奇异值。

~~~python
from random import Random
from itertools import product
rng=Random(238812)
tests=0
for n in range(2,9):
 for q in range(2,6):
  for rep in range(6):
    vals={(i,j):rng.randrange(-4,5) for i,j in product(range(n), repeat=2)}
    def a(i,j):return vals.get((i,j),0)
    def c(h,g):return sum(a(i,j)*a(i+g,j)*a(i,j+h)*a(i+g,j+h) for i,j in vals)
    r=[q]+[2*(q-t) for t in range(1,q)]
    z=sum(r[h]*r[g]*c(h,g) for h,g in product(range(q),repeat=2))
    w=sum(r[h]*r[g]*c(h,g) for h,g in product(range(1,q),repeat=2))
    total=0
    f2=0
    for u,v in product(range(1-q,n),repeat=2):
        block=[[a(u+i,v+j) for j in range(q)] for i in range(q)]
        f2+=sum(x*x for row in block for x in row)
        total+=sum(sum(x*y for x,y in zip(A,B))**2 for A in block for B in block)
    assert f2==q*q*sum(x*x for x in vals.values())
    assert w<=z==total
    tests+=1
print("Fejer expansion incl diagonal and Frobenius overlap",tests)
~~~
