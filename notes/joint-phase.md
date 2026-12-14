# 共同平移后的三变量振荡积分

**joodty · v1.1.0**　[阅读指南](../RESULTS.zh.md) · [验证范围](../FORMALIZATION.md) · [MIT](../LICENSE)

> 本文为待复核的阶段研究。旧结论的分析输入与 GRH 相关依赖见[原稿说明](../PAPER.zh.md)。文中的“项目模块”沿用原环境的名称，省略 ShortIntervalChen 前缀。可独立使用的公开模块附源码链接。没有整题验收结论。

2026 年 12 月 14 日，研究稿。沿用[移动稿 §4](moving-slice.md) 记号。本文将式 (2) 的乘积估计改成三变量一起积分，并允许选取不同的分组门槛。动机来自保留共享指标。证明采用 Fourier 分析、Poisson 和[原点稿 §4.2](prime-slice.md) 引用的局部完全和估计，不使用任何未经验证的新几何命题。解析推导仍待同行复核。

## 1. 条件与结论

设 $h$ 是盒中变量尺度乘积的指数，$\tau$ 是分组门槛，$d$ 为平方自由模数 $q$ 的指数，$\lambda=\log_N T$ 为一个 Mellin 包的指数。设
$$
\begin{gathered}
 0\le\lambda,\quad \lambda+0.8712\le h\le1.00001,\quad
 0.3712\le d\le0.389,\quad 0.37h\le\tau\le0.398h,\\
 d+h/4+5\tau/8\le0.87112. \tag{1}
\end{gathered}
$$
令三个平滑变量的指数为 $u\le v\le w$，小变量乘积的指数为 $\sigma$，满足 $u+v+w+\sigma=h,\ w+\sigma\le\tau,\ \sigma\ge0$。按[可变门槛的分组](../lean/ShortIntervalChenAsterFreeSplit.lean)，五阶 Heath–Brown 截断变量至多 $h/5+o(1)$，小于 $h-2\tau\ge0.204h$，故三个大变量确实平滑。

移动稿 §4.1 未用频率抵消的基本代价指数记为 $\rho=2d-h+\sigma+5\lambda/2$。若 $\rho<-0.001$，直接绝对估计即可。否则 (1) 给出 $\lambda\ge0.001,\ d+\lambda-w\ge0.015,\ \sigma\le u$。特别地，可统一使用移动稿 §4.2 的驻相变换。得到
$$
I=\frac1T\int\chi(t/T)\sum_{r,l,c}a_r b_{lc}K_q(rl/c)
 \exp(i(F(t)-t\log(rl/c)))\,dt,\qquad
 F(t)=3t\log|t|+\kappa t .
$$
仍记 $r\asymp B,\ l\asymp U,\ c\asymp C$，其中
$$
B=N^{2(d+\lambda)-v-w},\quad U=N^{d+\lambda-u},\quad C=N^\sigma.
$$
$K_q$ 用归一化三维 Kloosterman 和加中心修正，非单位处为零；$\chi$ 支集在固定正半轴包或负半轴包，离零固定距离，$j$ 阶导数 $\ll_j N^{2\epsilon j}$。$a_r,b_{lc}$ 与 $t$ 无关、模为 $N^{o(1)}$。$\kappa$ 可以任意。

对于 $1\le W_0\le T$，本稿证明以下纸面估计
$$
\left|\frac I{BUC}\right|^2
 \ll N^{O(\epsilon)+o(1)}\left(\frac1{W_0 UC}+
             \frac{\sqrt{W_0q}}{T B}\right). \tag{2}
$$

## 2. 保留三项相位

用非负、紧支于 $(0,1)$、积分为 1 的光滑函数 $\gamma$ 作平移平均，密度为 $W_0^{-1}\gamma(s/W_0)$。先对整个积分平移 $t\mapsto t+s$，把 $a_r r^{-it}$ 留在外面，再对 $r,t$ 联合 Cauchy。$r$ 补到含原支集的固定光滑上包 $\psi(r/B)$，即在原支集上 $\psi\ge1$，支于正实轴固定紧集。$t$ 可预先选取长度 $O(T)$ 的母区间覆盖所有平移，平方后积分可回到实线。

展开后只对 $(l,c),(l',c')$ 取绝对值，内部的 $r$ 和、两个平移及 $t$ 积分仍保持在一起。写 $t'=t+s',\ \Delta=s-s'$，$R_1=l/c,\ R_2=l'/c'$ 为正有理数，$k=lc'-l'c$。积分掉 $s'$，得到 $\gamma_0(\Delta/W_0)/W_0$，其中 $\gamma_0(z)=\int\gamma(a+z)\gamma(a)\,da$。所以归一化平方至多

$$
\frac{N^{o(1)}}{(UC)^2}\sum_{l,c,l',c'} |\mathcal I(R_1,R_2)|,
$$
$$
\mathcal I=\frac1{TW_0 B}
 \iint\sum_{r}\psi(r/B)\gamma_0(\Delta/W_0)
 \chi((t'+\Delta)/T)\overline{\chi(t'/T)}
 K_q(rR_1)\overline{K_q(rR_2)}
 \exp(i\Phi)\,dt'\,d\Delta,
$$
$$
\Phi=F(t'+\Delta)-F(t')-t'\log(R_1/R_2)-\Delta\log(rR_1).
$$

有限域中的分式对应单位分母的逆元，实相位中的分式取普通正实数。$k=0$ 时，在 $t'/T$ 上相位导数的大小与 $|\Delta|$ 可比，故仅 $|\Delta|\ll N^{3\epsilon}$ 需处理。固定 $k$ 有 $O(UC N^{o(1)})$ 个四元组。由 [Deligne 界](https://www.research-collection.ethz.ch/server/api/core/bitstreams/eb48b17e-71ec-48fc-9d70-2a2d125cc33e/content#page=32)，此项至多 $N^{3\epsilon+o(1)}/(W_0UC)$。

## 3. 非零差值与三维相位

当 $k\ne0$，先光滑划分到 $|\Delta|\asymp D$，其中 $1\le D\ll W_0$，中心 $|\Delta|\ll1$ 取 $D=1$。在 $t'/T$ 上反复分部积分，只有 $|k|\ll UC D N^{3\epsilon}/T$ 需要保留。在 $r$ 变量作 Poisson。归一化的 $r$ 和引入 $q^{-1}{\cal C}_q(j)$ 的 Fourier 系数，其中
$$
{\cal C}_q(j)=\sum_{r\bmod q} K_q(rR_1)\overline{K_q(rR_2)} e_q(jr).
$$
引入 $x=t'/T,\ z=\Delta/D,\ y=r/B,\ \delta=D/T$。额外的积分测度因子为 $D/W_0$。沿 $y$ 分部积分只需 $|j|\ll qD N^{3\epsilon}/B$。更大的频率按任意次幂衰减，频率总数至多多项式增长的截断及截断后收敛的尾和均可吸收。除以大参数 $D$ 后，相位精确为

$$
\phi(x,z,y)=\frac{F(Tx+Dz)-F(Tx)}D-\frac TD x\log(R_1/R_2)
-z\log(ByR_1)-\frac{2\pi jB}{qD}y .
$$

在每一侧的非中心包中，$|z|,y,|x|,|x+\delta z|$ 都在固定正上下界之间，$x$ 与 $x+\delta z$ 同号。二阶及以上导数一致有界。按 $x,z,y$ 的顺序取 Hessian 矩阵，得到
$$
\begin{pmatrix}
 -3z/(x(x+\delta z)) & 3/(x+\delta z)&0\\
 3/(x+\delta z)&3\delta/(x+\delta z)&-1/y\\
 0&-1/y&z/y^2
\end{pmatrix},
\qquad\det=-\frac{6z}{x(x+\delta z)y^2}.
$$
此行列式不因 $j,\kappa$ 等线性系数改变，绝对值一致远离零。恒等式及非零性已在 [Hessian](../lean/ShortIntervalChenAsterHessian.lean) 中验证。

为说明统一性，将积分区域分成固定数目的小凸片，每片带紧支光滑分割，要求其上 Hessian 与中心矩阵之差的算子范数小于中心矩阵最小奇异值的一半。这可由上述行列式界和三阶导数界做到。设振幅为 $a(X)$，对单片积分平方后以位移 $\xi$ 写成交叉项。差相位 $\phi(X+\xi)-\phi(X)$ 的梯度模 $\gg|\xi|$，因为沿线段平均 Hessian 后仍有同样的可逆性。差相位的更高阶导数为 $O_j(|\xi|)$。沿差相位梯度方向分部积分四次，内层估计为
$$
\ll \min(1,(N^{2\epsilon}/(D|\xi|))^4).
$$
对 $\xi\in\mathbb R^3$ 积分开方，得 $O(N^{3\epsilon}D^{-3/2})$。中心层 $D=1$ 用平凡界。此论证允许梯度本身有任意大的常数分量。

## 4. 各频率的总费用

对于 $j\ne0$，用[原点稿 §4.2](prime-slice.md) 的 CRT 界
$$
|{\cal C}_q(j)|\ll N^{o(1)}\sqrt q\sqrt{(q,k)}.
$$
其非零局部加法扭曲使用 [Fouvry、Kowalski、Michel 推论 3.4](https://people.math.ethz.ch/~kowalski/sums-of-products.pdf)。$j=0$ 时则有精确公式
$$
{\cal C}_q(0)=\prod_{p\mid q}\left(p 1_{p\mid k}-p/(p-1)\right),
 \qquad |{\cal C}_q(0)|\ll N^{o(1)}(q,k).
$$
此处 $p$ 只遍历素因子。在任意范围 $0<|k|\le K$，$\sum (q,k)\ll K N^{o(1)}$，平方根因子同样如此。每个 $k$ 的四元组数至多 $UC N^{o(1)}$。因此非零 $j$ 部分的各层代价除去 $N^{O(\epsilon)+o(1)}$ 后至多
$$
\frac{D}{W_0}\frac{D}{T}D^{-3/2}\frac{1}{\sqrt q}\frac{qD}{B}.
$$
这里最后一项数的是非零倍数，无须再加 1。对 $D$ 求和得 $\sqrt{W_0q}/(TB)$。若 $j=0$，$y$ 相位只含 $-\Delta\log y$，振幅中只有固定的 $\psi$ 依赖 $y$。独立沿 $y$ 分部积分三次，可以把上式的 $D^{-3/2}$ 改为 $D^{-3}$，其后两个因子合并改为 $1/q$。中心层仍用平凡界。求和为 $O(1/(W_0Tq))$，因 $UC\le Tq$ 被 $k=0$ 项吸收。即得 (2)。

## 5. 如何选平移长度

令 $V=\max(0,(d+4\lambda-2\tau)/3)$，选 $W_0=N^V$。在 (1) 的区域内 $0\le V\le\lambda$。开方后两项的节省减去 $\rho$ 分别不小于

$$
A_1=h-3d/2-2\lambda-\tau/2+V/2,\qquad
 A_2=h-\tau-5d/4-\lambda-V/4.
$$

这是由 $u+\sigma\le\tau$ 和 $(v+w)/2+\sigma\le\tau$ 得到。若 $V>0$，则两者相等，均为 $h-5\tau/6-4(d+\lambda)/3\ge(4/3)(0.8712-0.87112)>0.0001$。若 $V=0$，$A_1\ge A_2\ge0.8712-\tau-5d/4>0.0001$。足够小的固定 $\epsilon$ 使所有截频、平滑及幂次损失可吸收。[Hessian](../lean/ShortIntervalChenAsterHessian.lean) 中 stationary、gain 已核验条件和余量，examples 给出三组例子。

| $\tau/h$ | Type III 可取的 $d$ 上端 |
|---|---|
| $0.3749$ | $0.3868$ |
| $0.387$ | $0.3790$ |
| $0.398$ | $0.3715$ |

单有本表不足以对素数权作出结论。还需检查同一 $\tau$ 的 Type I 和 Type II。特别是第一行的 $0.3868$ 只对三个平滑变量成立。

## 6. 一组完整的三素因子例子

令 $p,r,s$ 表示三个素数的指数而非素数值，取

$$
0.26850\le p\le0.26905,\quad
 0.0764\le r\le0.07695,\quad
 0.0252\le s\le0.0262,\quad
 0.3713\le d=p+r+s\le0.3715,\quad p+3r\le0.4999 .
$$

内点可取 $(0.2688,0.07685,0.02575)$。取 $\tau=0.398h$，Type I 加和指数小于 $0.77$，Type III 用 §5。按移动稿分薄矩形有 $a\ge0.2692,\ a+b\ge0.7424,\ a\le b$。以 $p+s+0.0001,\ p+r+0.0001$ 为分界点，依次作如下选择。

1. 最短处取 $x=p$，保留第二列的 $s$ 因子，变化部分 $t=r$，用移动稿 §6 的一次差分。
2. 中段取 $x=p+s$，余下为 $r$ 因子，按原点稿 §3.2 的共享一列完成。
3. 较长处取 $x=p+r$，余下为 $s$ 因子，按主记录 §7 的四标签完成。

[MovingTriple](../lean/ShortIntervalChenAsterMovingTriple.lean) 中 three_moving、three_sample、three_actual 已核验长度、三段及筛条件。这组模数可用移动稿 (1) 的本原偏差幂次估计。所有真因子的指数均在 $[0.0252,0.3463]$ 中，用移动稿 §5 得到以实际素数对数和为主项的幂次节省。按[不定个素因子稿 §5](dense.md) 也能以 $(R-L)/\varphi(q)$ 为主项取得任意固定次幂的对数节省。
