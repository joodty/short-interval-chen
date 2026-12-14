# 变换第二个谱系数的长度

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026-12-14，逐目标分布的附加支路。本文以[反射共振稿](ReflectionKuz.md)、[直筛非共振稿](Detuned.md)与[全谱混合二矩](Spectrum.md)为前提。新增操作是在 Kuznetsov 展开后，利用第二个加法相位的分母整除层，将长的傅里叶系数和变成较短的系数和。下文从尖点变换直接推导所用的 Voronoi 公式。仅为纸面证明。

## 1　充分条件

记号完全沿用上述三稿。取 $K=1-\rho$，其中 $\rho$ 是窗口条件中的基准指数，例如 $.817$。反射中 $X\asymp N,\ \xi=\zeta,\ R^2(1-\sqrt{X/N})\ll N^{K+o(1)}$，并有 $\zeta\le K$。直筛中 $X\le3N/4,\ \xi=(1-a-b)/2,\ 2\xi\le K$。各式都容许常数倍尺度引起的 $o(1)$。令
$$
 E_0=x+2y-b,\quad t=t_1+t_2,\quad
 Q_0=2y+t,\quad B_*=y+t_2,\quad \theta=7/64 .
$$
可优先让第二份取较小的 $t_i$。要求[模数分离稿](ArithmeticSplit.md)中两支集**任意配对均互素**。还要求 $x<a\le b,\ y>0,\ E_0<t,\ 2E_0<b$，其中严格不等式均留固定余量。令
$$
 Q_1=
 \begin{cases}
 \min\{Q_0,\ B_*+\max(K,\theta(Q_0-B_*))\} &\text{反射},\\
 \min\{Q_0,\ B_*+K+\theta\max(0,Q_0-B_*-2K)\} &\text{直筛}.
 \end{cases} \tag{V1}
$$
则[共振稿 (K13)](ReflectionKuz.md)与[非共振稿 (D1)](Detuned.md)的末项可把 $Q_0$ 改为 $Q_1$，即充分条件为
$$
 \boxed{\;
 Q_0-\tfrac12-\frac{t-E_0}{2}
 +\tfrac12\max(K,\tfrac12-Q_0)
 +\tfrac12\max(K,Q_1-(b-a))<0 .
 \;} \tag{V2}
$$
例如 $h=\rho=.87,\ \alpha=.43$ 的反射盒，$a=.30,b=.44$。取 $d=.42,\ x=.29996,\ y=.12004,\ t_1=y,\ t_2=0$。则 $E_0=.10004,\ Q_0=.36012,\ B_*=.12004,\ Q_1=.25004$。原末项使用 $Q_0$ 时总费用指数 $+.03012$，新式总费用指数 $-.01494$。这里只核对了给定模数分解的一个算术盒。

## 2　平方自由层上的相位

[共振稿 (K6)](ReflectionKuz.md)中的两份模数权可分离，且每个矩形支集内任意配对均互素。故可用[整体延拓](Lift.md)使 $s_1=1$。为明确前提，单份展开后写 $B'=R_1R_2z_1z_2$，取 $A'=0\bmod R_1z_1,\ A'=1\bmod R_2z_2$。将
$$
 1_{(n+ckA',cB')=1}e_{cB'}(jN\bar D\,\overline{n+ckA'})
$$
定义在全体 $(c,D)=1$ 的正整数上。它在原支集上与所需离散因子一致。第二次平方前原支集以外的 $c$ 可以按非负性放宽。两份展开后 $A_0\equiv A'\bmod B'$，故 $ck(A_0-A')$ 被 $cB'$ 整除。这样 (K6) 保持原形，允许 $(c,B)>1$，不再做 $s_1\mid B$ 的 Möbius 展开。若仍对不成矩形的支集逐项保留任意的 $(c,Y_0)$ 指示，则不能直接采用本步。

这给出平方自由层 $q=DB$。第二谱端在 $1/B$ 尖点，$B=B_1B_2$。取 [Pascadi 引理 3.2 的缩放](https://doi.org/10.1017/fmp.2026.10025)，即正规化 Atkin–Lehner 变换 $W_D$。移位相位为
$$
e_B(-\ell k A_0)=e_{B_2}(-\ell k\overline{B_1}).
$$
若两个 Kloosterman 参数同时换号，改用反号即可。按 [Kuz §5.1](ReflectionKuz.md) 分离之后，取 $\ell$ 的正负号分开，第二端为
$$
 \sum_{\ell>0} r_{\infty,W_D f}(\pm\ell)
 e(a_1\ell/r_1)\,W(\ell/L_*),
 \qquad r_1=\frac{B_2}{(k,B_2)}\mid q . \tag{V3}
$$
这里 $a_1$ 已约分，$W$ 是紧支于固定紧正区间的光滑模式。可以把原来的 dyadic 层作光滑分割，消除硬截断。其导数的多项式损失由 §5.1 的 Fourier 系数衰减承担。Kuznetsov 公式中的共轭只改变相位符号。$r$ 用[谱矩稿](Spectrum.md)的归一化。

## 3　尖点反演与离散谱的 Mellin 公式

以下先讨论尖点形式，连续谱另用[整体延拓稿中的 Eisenstein 估计](Lift.md)。写 $F=W_D f$，取整数 $a_1d_1-b_1r_1=1$，令
$$
 w_1=q/r_1,\quad C=r_1\sqrt{w_1},\qquad
 P=\begin{pmatrix}
 a_1\sqrt{w_1}&b_1/\sqrt{w_1}\\
 r_1\sqrt{w_1}&d_1/\sqrt{w_1}
 \end{pmatrix}.
$$
因为 $q$ 平方自由，$w_1$ 正是尖点 $a_1/r_1$ 的宽度。可在选取解时让 $d_1\equiv0\bmod w_1$，因为 $(r_1,w_1)=1$。取这种解，$P$ 本身是正规化的 Atkin–Lehner 矩阵。其他解只差平移，相位可并入系数。设 $F'=F|P$，有
$$
 P^{-1}(a_1/r_1+i y_0)=-d_1/(r_1w_1)+i/(C^2 y_0). \tag{V4}
$$
因此 $F'$ 仍是同层同一谱参数的向量，层外 Hecke 本征值不变。$P$ 与 $W_D$ 的复合也为相应的正规化 Atkin–Lehner 作用，因而适用 (S7)。

对全纯权 $k_f$，在 $a_1/r_1+i y_0$ 取 $y_0^{(k_f-1)/2}F$。若 $F$ 是 Maass 形式，则取
$$
 y_0^{-1/2}F,\qquad (2\pi i)^{-1}y_0^{1/2}\partial_x F.
$$
后两者分别产生正负 Fourier 系数的和与差。按 (V4)，这些函数变换为在新实部 $-d_1/(r_1w_1)$、新高度 $1/(C^2 y_0)$ 取 $F'$ 的同一表达式，再乘 $(C y_0)^{-1}$ 和单位常数（分别 $i^{k_f},1,-1$）。水平导数的负号来自 $(P^{-1})'(a_1/r_1+i y_0)=-1/(C^2 y_0^2)$。

对高度作 Mellin 变换。记 $D_f(s)$ 为带 $e(n a_1/r_1)$ 的正指标傅里叶 Dirichlet 级数，全纯只用正指标。Maass 两种情形分别另加或减带 $e(-n a_1/r_1)$ 的负指标级数。由指数函数的积分及 [DLMF 10.43.19](https://dlmf.nist.gov/10.43#E19)，有
$$
 G_f(s)D_f(s)=\varepsilon_f C^{1-2s}
                 G_f(1-s)D'_{f}(1-s),\qquad |\varepsilon_f|=1 ,
 \tag{V5}
$$
其中新级数用 $F'$ 及新实部。忽略不依赖 $s$ 的常数，
$$
 G_f(s)=
 \begin{cases}
 (2\pi)^{-s}\Gamma(s+(k_f-1)/2)&\text{全纯},\\
 \pi^{-s}\Gamma((s+j+it_f)/2)\Gamma((s+j-it_f)/2)&
     \text{Maass},\ j=0,1 .
 \end{cases}
$$
Maass 用两种情形作线性组合，可单独选出原来的任一符号（如需负指标，初始实部随之换号）。尖点形式在两端指数衰减，故完成的 Dirichlet 级数整，式 (V5) 的两端在任意垂直带内有足够的衰减。对未完成级数的多项式增长可在绝对收敛的右边界与经 (V5) 的左边界分别由 Stirling 验证，带内用 Phragmén–Lindelöf。对每个固定形式可先作此操作，以下上界再对谱参数取一致常数。

## 4　长度和范数

对 (V3) 作 Mellin 反演后移至 $\Re s=-A$，其中 $A$ 为足够大的固定数。用 (V5) 转到新级数的绝对收敛区。每个 $m\ge1$ 的权，除单位常数和固定相位外，为
$$
 \frac L C\,\frac1{2\pi i}\int
 \widetilde W(s)\frac{G_f(1-s)}{G_f(s)}
 \left(\frac{m L}{C^2}\right)^{s-1}\,ds,\qquad L=L_* .
 \tag{V6}
$$
在 $|t_f|\le T$ 的谱段，含全纯权 $k_f\le T$，由 Stirling，
$$
 \left|\frac{G_f(1-s)}{G_f(s)}\right|
 \ll_A (1+T+|\Im s|)^{1+2A},\quad \Re s=-A .
$$
Maass 两个 gamma 参数的指数因子成对抵消，例外实移也在同一紧范围。按 dyadic 层 $m\asymp M_*$ 分开。对
$$
 M_*\gg N^{C_2\eta}\,T^2 C^2/L
$$
的尾段，(V6) 给出 $\sqrt{L/M_*}(T^2C^2/(L M_*))^{A+1/2}$ 乘任意固定阶可控的小幂。选择足够大的 $C_2$，尾部可压到任意负幂。为避免仅凭形式说一致性，可先在该直线上分离 $m^{i\Im s}$，对每层用 (S7)，其多项式增长由取大的 $A$ 支付。若上界小于 1，此处也可仅有可忽略的尾项。

在余下的有限层逐项移回 $\Re s=1/2$。分子 gamma 的全部极点在右侧，故无残数。在此直线上 $|G_f(1-s)/G_f(s)|=1$，包括例外 Maass 参数。每个模式的系数模为 $O(\sqrt{L/M_*})$，系数中的 $m^{i\Im s}$ 与谱参数独立。故 (S7) 中原先的 $\sqrt L$ 费用不变，混合二矩中的长度可替换为
$$
M_*\ll N^{O(\eta)}T^2 q r_1/L. \tag{V7}
$$
全部 Fourier 模式和 Mellin 变量的积分只需有限阶的光滑权范数。

连续谱可以在变换前直接分离。按[整体延拓稿](Lift.md)的平方自由层估计，对两尖点各作一次 Cauchy，得谱系数向量内积至多 $N^{o(1)}\sqrt{(Z,q)(\ell,q)}/q$，因 $(N,q)=1$。对 $Z$ 用 $\sum_{m\le V}(m,q)\ll VN^{o(1)}$ 及 Cauchy，对 $\ell$ 用同一约数界。积至 $T$ 的总费用至多
$$
N^{o(1)}\|a\|_2\sqrt L\, T\sqrt{Z_*L}/q .
$$
由 $Z_*,L\ll N^{O(\eta)}q$，不超过 (S7) 中保留的 $\|a\|_2\sqrt L$ 乘 $N^{O(\eta)}T$。因此用于 (V5)–(V7) 的尖点变换无需处理 Eisenstein 极点。

## 5　按实际频率核算

暂时省去所有允许的小幂。沿用 (K4) 的长度和 (K7) 的归一化，记
$$
 u_Z=\log_N(Z_{\max}/Z_*),\qquad
 u_L=\log_N(L_{\max}/L),\qquad
 \kappa=\log_N(T^2),\qquad \delta=b-a .
$$
$u_Z,u_L$ 除小幂外非负。谱端可以按实际 Bessel 长度取 $0\le\kappa\le K$ 加任意小余量。由 $r_1\mid B_2$ 和可选第二份因子的定义，$w(r_1)\le B_*=y+t_2$。对于 (S7) 的两个最大值，保持第一个最大值的原界，第二个最大值中混合长度按原式或 (V7) 取较小者，其指数至多
$$
 \begin{aligned}
 &w(Z_*L/q)\le Q_0-\delta-\gamma-u_Z-u_L,\\
 &w(Z_*M_*/q)\le \kappa+B_*-\delta+\gamma+u_L-u_Z .
 \end{aligned}\tag{V8}
$$
这里 $\gamma=w(D)$，增加的 $\gamma/2$ 由 (K13) 证明中的 $-2\gamma-u+\omega/2\le-3\gamma/2-u/2$ 吸收。原式把 $Q$ 放宽到 $Q_0$ 时，第一个最大值的损失按 (K13) 已付，第二个只需 (V8)。以下省去 $\gamma$ 和两式共有的 $-\delta$。

### 5.1　大测试变量

设 $R=N^{\xi-(u_Z+u_L)/2}$（常数倍及小幂省略）。若两实相位中的最大值不小，按共振稿 §5.1，驻相迫使 $u_Z=u_L+o(1)$，允许固定小幂。故 (V8) 第二式至多 $K+B_*$。若两实相位都小而 $R\gg1$，只能发生在非共振直筛。用[非共振稿 (D3)](Detuned.md)，此时可取 $\kappa=2\xi-u_Z-u_L$，(V8) 第二式至多 $B_*+2\xi-2u_Z\le B_*+K$。两种情形均保留第一式的上界 $Q_0$。

### 5.2　小测试变量

若 $R\ll1$，写 $v=u_Z+u_L-2\xi\ge0$。此时两实相位均小（否则非驻相可略），可取 $\kappa=0$ 加小幂。由 [Pascadi 引理 3.4 式 (3.19)–(3.21) 和定理 3.3](https://doi.org/10.1017/fmp.2026.10025)，Bessel 变换只需 $N^{o(1)}R^{-2\theta}$ 乘可求和的谱尾，$\theta=7/64$。也可先用 Bessel 方程分部积分截到 $N^{O(\eta)}$ 范围。相对 (K11) 或其直筛版的 $R^{-1}$，节省 $N^{-(1-2\theta)v/2}$。放到第二个最大值内部相当于减去 $(1-2\theta)v$，其余固定基项仍可保守地用 $K$。

于是原长度和对偶长度分别至多
$$
 Q_0-2\xi-(2-2\theta)v,\qquad
 B_*+2\xi-2u_Z+2\theta v. \tag{V9}
$$
反射中 $\xi=\zeta$，且小实相位要求 $u_Z\ge\zeta$。故 (V9) 取小后至多
$$
 \min\{Q_0-(2-2\theta)v,\ B_*+2\theta v\}
 \le B_*+\theta(Q_0-B_*).
$$
直筛中 $2\xi\le K$，放掉 $-2u_Z$。第一条直线下降，第二条上升，交点或 $v=0$ 处的上界为
$$
 B_*+2\xi+\theta\max(0,Q_0-B_*-4\xi)
 \le B_*+K+\theta\max(0,Q_0-B_*-2K).
$$
最后一步使用右侧相应函数随 $2\xi$ 递增。结合大测试变量与原上界 $Q_0$，得到 (V1)。其余代价沿用 (K13) 与 (D1)，即得 (V2)。

## 6　适用范围

本支路确实使用了逐对互素矩形、$B_2$ 上的精确平移、Atkin–Lehner 尖点的层外 Hecke 兼容性，以及连续谱的独立估计。若任一项尚未建立，则退回原先带 $s_1$ 的 (K13)。该估计保留真实模数权的符号，不能推出任意相位的模数绝对和。

[对应 Lean 文件](../../lean/ShortIntervalChenPulseReflectionDual.lean)核对 (V8)–(V9) 到连续包络的实数不等式和 §1 数值示例。它没有形式化尖点变换。直筛在窗口移动时的进一步节省见[分尺度稿](ReflectionWindow.md)。
