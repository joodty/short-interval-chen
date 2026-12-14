# 变动大整数的 Kuznetsov 谱矩

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。供[反射单变量完成](Reflection.md)后的模数求和使用。此处给出纸面证明，未在 Lean 中形式化。本文只估计谱系数，所有连续权需由上游独立完成变量分离和 Bessel 变换。

## 1　结论与归一化

固定平凡特征，任意正整数层 $q$，$(N,q)=1$。参数 $q,N,T,Z,L$ 为正，$T,Z,L\ge1$，允许用 $N^{O(1)}$ 作统一上界。下文 $\ll_*$ 允许对每个 $\varepsilon>0$ 损失 $O_\varepsilon(N^\varepsilon)$。

用[Blomer、Harcos、Michel，§2.1，特别是 (2.11)–(2.15)](https://www.numdam.org/item/10.1016/j.ansens.2007.05.003.pdf#page=8)的归一化。写 $r_{\mathfrak a,f}(n)=\sqrt n\,\rho_{\mathfrak a,f}(n)$，$n>0$。以 $\int_T \cdot\,d\mu(f)$ 简写下列三种正测度的任一种，允许绝对常数归一化差异。

* 全纯正交归一基，偶数 $2\le k\le T$，权 $(k-1)!/(4\pi)^{k-1}$。
* 权零 Maass 正交归一基，$|t_f|\le T$，权 $1/\cosh(\pi t_f)$，含例外谱。
* Eisenstein 谱的正交归一基，$|t|\le T$，以 $dt/\cosh(\pi t)$ 积分并求和。

在谱的每个重数空间选择层外 Hecke 同时本征基，包含旧型。尖点 $\mathfrak a,\mathfrak b$ 各取无穷尖点或其 Atkin–Lehner 像，缩放矩阵先取相应的正规化 Atkin–Lehner 矩阵。允许另行平移，平移产生的单位相位并入下文数列。所有尖点下使用同一组谱向量。这里的结论是对这样的基，不对任意逐项混合后的谱向量声称绝对值界。连续谱可在每个 $t$ 单独换基，见 [Young，§§8–10](https://arxiv.org/pdf/1710.03624#page=30)。旧型和连续谱都不需要除以可能为零的第一系数。

设 $|a_z|,|b_\ell|\ll_*1$，支撑分别在 $1\le z\le Z,\ 1\le\ell\le L$。有
$$
 \begin{aligned}
 &\int_T\left|\sum_z a_z r_{\mathfrak a,f}(Nz)\right|
          \left|\sum_\ell b_\ell r_{\mathfrak b,f}(\ell)\right|\,d\mu(f) \\
 &\quad\ll_* (ZL)^{1/2}
 \left(T^2+\frac{\sqrt N}q\right)^{1/2}
 \left(T^2+\frac{Z^2}q\right)^{1/4}
 \left(T^2+\frac{L^2}q\right)^{1/4}. \tag{S1}
 \end{aligned}
$$
任一端可取共轭。Maass 及连续谱若用负号指标，可用权零的反射对称性或在负指标侧重复下述层外关系与大筛。对无穷尖点，$z\mapsto-\bar z$ 保持层和测度并交换两种指标。全纯使用正指标。估计允许 $q$ 含素数幂，且不要求 $z,\ell$ 与层互素。

## 2　两个基础估计

下文省去下标尖点。对长度 $M$ 的任意系数列采用谱大筛
$$
 \int_T\left|\sum_{n\le M}c_n r_f(n)\right|^2 d\mu(f)
 \ll_* (T^2+M/q)\sum_{n\le M}|c_n|^2. \tag{S2}
$$
这由上述 BHM (2.14) 二进分段得到。Atkin–Lehner 矩阵给出各谱空间的酉作用，对层外 Hecke 算子对易，故把正交基整体变换回无穷尖点即可。连续谱的变换在固定 $t$ 上酉，几乎处处即可。

还需要比直接取单项更强的
$$
 \int_T |r_f(m)|^2 d\mu(f)\ll_* T^2+\frac{\sqrt{m(m,q)}}q. \tag{S3}
$$
注意保留 $(m,q)$。全纯情形由 BHM (2.15) 更强的 $O_*(T^2)$ 得到。以下给出 Maass 和连续谱的证明。

令 $V\ge1$，用偶整函数
$$
 h_V(t)=V^{-2}(t^2+1/4)e^{-t^2/V^2}.
$$
在实轴及例外谱上非负，在 $V\le|t|\le2V$ 的实轴上有绝对正下界。$V=1$ 时还覆盖 $|t|\le1$ 和例外谱，这里使用 $|\Im t_f|\le7/64$，见 BHM (2.5)。仅求和非常数谱。按二进取 $V\le T$ 并使用 [Young (10.1)](https://arxiv.org/pdf/1710.03624#page=30) 的同号 Bruggeman–Kuznetsov 公式，令两指标均为 $m$。对角费用 $O(V^2)$，几何侧其余项为
$$
 \sum_{q\mid c}\frac{S(m,m;c)}{c}G_V(4\pi m/c),\qquad
 G_V(x)=2i\int_\mathbb R \frac{t h_V(t)}{\cosh(\pi t)}J_{2it}(x)\,dt .
$$
声称对 $x>0$ 有
$$
 |G_V(x)|\ll \min\{x/V,V^2/\sqrt x\}. \tag{S4}
$$

### 2.1　核估计

设 $f(t)=t\tanh(\pi t)h_V(t)$，$F(u)=\int_\mathbb R f(t)e^{2itu}dt$。将 $t$ 与 $-t$ 配对，把 $J_{2it}(x)-J_{-2it}(x)$ 除以 $\sinh(\pi t)$ 写成 $K_{2it}(ix)+K_{2it}(-ix)$ 的常数倍，得到
$$
 G_V(x)=C\int_0^\infty F(u)\cos(x\cosh u)\,du .
$$
用到 [DLMF 10.27.4、10.27.6](https://dlmf.nist.gov/10.27) 和 [10.32.9](https://dlmf.nist.gov/10.32#E9)。可先在 $K$ 的参数加上正实数 $\delta$，积分换序后再令 $\delta\downarrow0$。右端由 $F\in L^1$ 控制，左端固定 $x>0$ 时可由 $I_{\pm2it}$ 的幂级数、Stirling 与高斯衰减控制，$t=0$ 处取连续值。

令 $g(t)=t\tanh(\pi t)(t^2+1/4)$。其在 $|\Im t|\le1$ 解析，因为两处最近的极点已被消掉。在实部趋向两端时 $g$ 分别为正负三次多项式加指数衰减余项，各固定阶导数也成立。由 Leibniz 公式，
$$
 \int_\mathbb R |f(t)|dt\ll V^2,\qquad
 \int_\mathbb R |f^{(4)}(t+i\eta)|dt\ll V^{-2}\quad(\eta=0,1).
$$
确实，$g^{(4)}$ 在两条线上绝对可积。其余项用三次多项式及其导数，换元 $t=Vs$ 后每项均为 $O(V^{-2})$。类似地 $\int|t f(t)|dt\ll V^3,\ \int |(t f(t))^{(4)}|dt\ll V^{-1}$。故
$$
 |F(u)|\ll\min(V^2,V^{-2}|u|^{-4}e^{-2|u|}),\qquad
 |F'(u)|\ll\min(V^3,V^{-1}|u|^{-4}).
$$
前者对 $u>0$ 移至 $\Im t=1$ 后分部积分四次，负半轴用偶性。因此 $\|F\|_\infty+\int|F'|\ll V^2$。相位 $x\cosh u$ 的二阶导数至少 $x$，二阶导数检验给出 (S4) 的第二项。也可直接在 $u=x^{-1/2}$ 分段，右段利用一阶导数单调作一次分部积分。

另一方面，$\int_0^\infty F(u)du=0$，因为 $f(0)=0$ 且 $F$ 偶。扣掉 $\cos x$ 后，差的模至多 $x(\cosh u-1)$。在 $0<u<1/V,\ 1/V\le u\le1,\ u>1$ 上依次使用上述估计，得
$$
 \int_0^\infty |F(u)|(\cosh u-1)du\ll V^{-1}.
$$
这证明 (S4) 的第一项。若未消掉 $i/2$ 的极点，移线步骤需另行处理。

### 2.2　模数费用

用 [Weil 界](https://users.renyi.hu/~gharcos/weil.pdf)，$|S(m,m;c)|\le \tau(c)\sqrt{c(m,c)}$。每个二进段 $c\asymp C\gg q$ 上，
$$
 \sum_{\substack{c\asymp C\\q\mid c}}\sqrt{(m,c)}
 \ll \sqrt{(m,q)}\sum_{d\mid m}\sqrt d\frac{C}{qd}
 \ll_* \frac{C}q\sqrt{(m,q)}.
$$
这里用 $(m,qk)\le(m,q)(m,k)$。由 (S4)，该段费用至多常数及约数损失乘以
$$
 \frac{\sqrt{(m,q)}}q
 \min\left\{\frac{m}{V\sqrt C},\,\frac{V^2 C}{\sqrt m}\right\}.
$$
两者在 $C=m/V^2$ 相交，交点处括号为 $\sqrt m$。左右按几何级数求和，远尾的 $\tau(c)\ll_\varepsilon c^\varepsilon$ 取 $\varepsilon<1/4$ 亦可吸收。对 $V$ 求和并用正性分别保留 Maass、连续谱，得 (S3)。

## 3　直接在全谱上使用层外 Hecke 关系

若 $\sigma$ 仅有整除 $q$ 的素因子，且 $(u,q)=1$，则
$$
 r_f(\sigma u)=r_f(\sigma)\lambda_f(u).
$$
同时对 $(ab,q)=1$，
$$
 \lambda_f(a)\lambda_f(b)=\sum_{d\mid(a,b)}\lambda_f(ab/d^2),\qquad
 \lambda_f(ab)=\sum_{d\mid(a,b)}\mu(d)\lambda_f(a/d)\lambda_f(b/d). \tag{S5}
$$
第二式由第一式 Möbius 反演。这些等式来自层外 Hecke 算子的 Fourier 展开和乘积公式，参见 [BHM §2.1](https://www.numdam.org/item/10.1016/j.ansens.2007.05.003.pdf#page=7)。在 Atkin–Lehner 尖点，变换后的向量仍有相同的层外本征值。这里不假设新型，不在坏素数上用乘法性。

给定 $M\ge1$ 和支撑在 $(u,q)=1,\ u\le M$ 的 $|c_u|\ll_*1$，置 $A_f=\sum c_u\lambda_f(u)$。由 (S5)，
$$
 A_f^2=\sum_{k\le M^2}\gamma_k\lambda_f(k),\qquad
 \gamma_k=\sum_{ab=k}\ \sum_d c_{ad}c_{bd}
$$
其中 $c$ 在支撑外补零。由 $d\le M/\max(a,b)$，有 $|\gamma_k|\ll_* M\tau(k)/\sqrt k$，故 $\sum|\gamma_k|^2\ll_*M^2$。应用 (S2) 于稀疏指标 $\sigma k$，得到
$$
 \int_T |r_f(\sigma)|^2|A_f|^4d\mu(f)
 =\int_T\left|\sum_k\gamma_k r_f(\sigma k)\right|^2d\mu(f)
 \ll_* M^2(T^2+\sigma M^2/q). \tag{S6}
$$
同一公式在任一允许的尖点成立。注意 $r_f(\sigma)$ 在左边只有二次方。

## 4　四因子 Hölder

写 $z=\sigma u,\ \ell=\tau v$，其中 $\sigma,\tau$ 仅含 $q$ 的素因子，$(uv,q)=1$。将 $\lambda_f(Nu)$ 用 (S5) 的第二式展开，固定 $d\mid N$ 及 $\sigma,\tau$ 后，左边由三角不等式归约为
$$
 \int_T |r_{\mathfrak a,f}(\sigma)r_{\mathfrak b,f}(\tau)
   \lambda_f(N') A_f B_f|d\mu(f),
$$
其中 $N'=N/d$，$A_f=\sum a_{\sigma du'}\lambda_f(u')$ 长度至多 $M=Z/(\sigma d)$，$B_f=\sum b_{\tau v}\lambda_f(v)$ 长度至多 $R=L/\tau$。两者只用层外指标。空和忽略。逐点将被积式拆成下列四个非负量的四次方根之积：
$$
 |r_{\mathfrak a,f}(N'\sigma)|^2,\qquad
 |r_{\mathfrak b,f}(N'\tau)|^2,\qquad
 |r_{\mathfrak a,f}(\sigma)|^2|A_f|^4,\qquad
 |r_{\mathfrak b,f}(\tau)|^2|B_f|^4.
$$
这是精确等式，因为 $(N',q)=1$。对各自积分使用 (S3) 和 (S6)，前两项分别至多
$$
 \ll_*\sigma(T^2+\sqrt N/q),\qquad
 \ll_*\tau(T^2+\sqrt N/q)
$$
因为 $(N'\sigma,q)\le\sigma$。后两项分别至多
$$
 \ll_* \frac{Z^2}{\sigma^2d^2}(T^2+Z^2/q),\qquad
 \ll_* \frac{L^2}{\tau^2}(T^2+L^2/q).
$$
故每个分量至多为 (S1) 右侧乘 $(\sigma\tau)^{-1/4}d^{-1/2}$。剩余损耗可用
$$
 \sum_{d\mid N} d^{-1/2}\le \tau(N),\qquad
 \sum_{\sigma\mid q^\infty}\sigma^{-1/4}
 =\prod_{p\mid q}(1-p^{-1/4})^{-1}\ll_*1 .
$$
最后一步来自固定常数的 $\omega(q)$ 次幂为 $N^{o(1)}$。由此完成 (S1)。

## 5　定量检查与条件

例如 $Z=L=q=N^{0.2348+o(1)},\ T^2=N^{0.183+o(1)}$ 时，去掉 $\sqrt{ZL}$ 后 (S1) 的指数为
$$
 \tfrac12\max(0.183,0.5-0.2348)
 +\tfrac12\max(0.183,0.2348)=0.25.
$$
这比将 $\lambda_f(N)$ 一律用 $N^{7/64+o(1)}$ 后配两个二次大筛的指数 $0.183+7/64=0.292375$ 低 $0.042375$。在上游基础费用为 $0.2348-0.5$ 的均衡盒，净指数由 $+0.027175$ 变为 $-0.0152$。这里只检验谱估计代入的数值。能否获得这样的上游费用，仍取决于实际的模数分离、去重、连续相位与不均衡因子分组。

## 6　把大指标移到另一端，保留稀疏性

有更强的版本，尤其适合 $a$ 只支撑在稀疏差集上的情况。仅假设 $|b_\ell|\ll_*1$，用 $\|a\|_2$ 表示任何复数列的欧氏范数。式 (S1) 的左边满足
$$
 \boxed{\quad\ll_*\|a\|_2\sqrt L
  \left(T^2+\frac{\sqrt N}q\right)^{1/2}
  \left(T^2+\frac{ZL}q\right)^{1/2}.\quad} \tag{S7}
$$
与 (S1) 比较，$(T^2+ZL/q)^2\le(T^2+Z^2/q)(T^2+L^2/q)$。这一步同时利用了同一个谱向量的两个层外 Hecke 和。

先证双线性卷积引理。给支撑在层外正指标、长度 $M,R$ 的两个复系数列 $u,v$，则
$$
 \left(\sum_m u_m\lambda_f(m)\right)\left(\sum_n v_n\lambda_f(n)\right)
 =\sum_{k\le MR}\gamma_k\lambda_f(k),\quad
 \gamma_k=\sum_{ij=k}\sum_s u_{si}v_{sj}.
$$
所有数列支撑外补零。由 (S5) 得到等式，系数满足
$$
 \begin{aligned}
 \sum_k|\gamma_k|^2
 &\le\max_{k\le MR}\tau(k)\sum_{i,j}\left|\sum_s u_{si}v_{sj}\right|^2 \\
 &\ll_* \left(\sum_{i,s}|u_{si}|^2\right)
        \left(\sum_{j,s}|v_{sj}|^2\right)
 \ll_*\|u\|_2^2\|v\|_2^2 . \tag{S8}
 \end{aligned}
$$
第一步只对 $ij=k$ 用 Cauchy，第二步在 $s$ 上用 Cauchy，末步数每个正整数的约数。没有把 $s$ 的最大可能长度作为乘数。

沿用 §4 的 $\sigma,\tau,d,N',M,R,A_f,B_f$。将 $|\lambda_f(N')|$ 全部移到第二尖点，余下两列的乘积保留在第一尖点。Cauchy 给出
$$
 \begin{aligned}
 &\int_T |r_{\mathfrak a,f}(\sigma) r_{\mathfrak b,f}(\tau)
              \lambda_f(N') A_f B_f| d\mu(f) \\
 &\quad\le\left(\int_T|r_{\mathfrak b,f}(N'\tau)|^2d\mu(f)\right)^{1/2}
        \left(\int_T|r_{\mathfrak a,f}(\sigma) A_f B_f|^2d\mu(f)\right)^{1/2}.
 \end{aligned}
$$
这对两个不同的 Atkin–Lehner 尖点仍是精确的分配，因为两端的层外本征值相同，所有可能的共轭已在绝对值内消去。第一因子由 (S3) 至多
$\ll_* \sqrt\tau(T^2+\sqrt N/q)^{1/2}$。第二项积分中的表达式由 (S8) 写成稀疏的 $\sum\gamma_k r_{\mathfrak a,f}(\sigma k)$。其最大指标 $\sigma M R\le ZL/(d\tau)$，因此由 (S2) 与 (S8)，第二因子至多
$$
 \ll_* (T^2+ZL/(d\tau q))^{1/2}\|a\|_2 (L/\tau)^{1/2}.
$$
$\sqrt\tau$ 恰好抵消。剩余标签总数为 $N^{o(1)}$。例如对任意固定 $\varepsilon>0$，至多 $N^C$ 的 $q$ 光滑部分的个数至多
$$
 N^{C\varepsilon}\prod_{p\mid q}(1-p^{-\varepsilon})^{-1}
 \le N^{C\varepsilon}(1-2^{-\varepsilon})^{-\omega(q)} .
$$
令 $\varepsilon$ 任意小即可。除 $d\mid N$ 外，$\sigma,\tau$ 都只需这样的计数，故证得 (S7)。

若有 $a_z$ 由至多 $J^2$ 项按 $z$ 分组，每项模长 $\ll_*1$，每个 $z$ 的重数至多 $B$，则可用 $\|a\|_2\ll_*J\sqrt B$。不能仅由总数为 $J^2$ 断言 $\|a\|_2\ll_*J$。
