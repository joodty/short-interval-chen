# 释放共同模数时保留平方自由层

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文是[反射谱稿 §3–4](ReflectionKuz.md)的一个附加论证，供变换第二个频率时使用。原来带 Möbius 的方案仍可用于 (K13)。以下是纸面推导，未在 Lean 中验证解析部分。

## 1　扩大非负平方的定义域

额外前提是[分色稿 §3.2](ArithmeticSplit.md)给出的矩形支撑。对固定的 $t_0$，每一个原有 $X_0=t_0c$ 和任一内层 $y_i$ 都互素。不能在内层留一个依赖这两个变量的互素指示然后照用下式。先消去 $X_0$ 的权，保持其原支撑。先固定 $g,d_i$ 及其拆解，再对外层变量 $c,k,n,f_1,f_2$ 作第二次 Cauchy，内层含 $z_i,j$。沿用 (K3) 后的记号，置
$$
 B'=R_1R_2 z_1z_2,\quad A'\equiv0\bmod R_1z_1,\quad A'\equiv1\bmod R_2z_2 .
$$
在原有支撑，$(c,DB')=1$。把平方内所有逆元因子与其相应掩码的乘积写成
$$
 1_{(n+ckA',cB')=1}\ e_{cB'}(jN\bar D\,\overline{n+ckA'}). \tag{L1}
$$
这是对 §2.3 中的三个互素部分 $c,R_1 z_1,R_2 z_2$ 作 CRT。指数的分母仍是 $cDB'$ 的实相位不在 (L1) 内。可外提的单位掩码已在 Cauchy 中去掉。

**先以 (L1) 定义所有 $(c,D)=1$ 处的新值，后展开非负平方。** 原支撑上没有改值。对新增的 $c$，无需从逐素数公式推演 (L1)。这允许 $c$ 与 $B'$ 有共同因子，甚至允许 $c$ 含平方因子。扩大前的算术支撑可单独依赖 $c$，扩大后仅保留光滑上包与 $(c,D)=1$。

展开两份平方，取 (K4) 的 $B=B_1B_2$ 和 $A_0$。因为两份 $B'$ 都整除 $B$ 且相应的 $A_0\equiv A'\bmod B'$，所以
$$
n+ckA_0\equiv n+ckA'\pmod {cB'} .
$$
并且 $[cR_1R_2 v,cR_1R_2 w]=cB$。反向提升两份逆元到这个公模，取共轭作差，恰得 (K6) 之前的 $N\bar D Z$ 相位和完整的单位指示。即使 $(c,B)>1$ 也完全相同。$\ell=0$ 的估计仍成立，因 $(cB,NZ)\le(c,NZ)(B,Z)$。$Z=0$ 用原来平凡估计。无须添加 $s_1\mid B$，因此 (K8) 只用 $c_1=c,s_0=B,\mathfrak q=DB$，该层平方自由，$D,B$ 只取自原来与 $N$ 互素的 $y_i$，故 $(N,DB)=1$。系数 $\sqrt D$ 不变。

## 2　尖点与加性扭转

记 $q=DB$。取 $Dl-Bh=1$，则 $q^{-1}$ 不出现在归一化矩阵中，具体矩阵是
$$
W_D=D^{-1/2}\begin{pmatrix}D&h\\q&Dl\end{pmatrix} .
$$
这正是将无穷尖点送至 $1/B$ 的 Atkin–Lehner 矩阵，见 [Kıral 与 Young §§2–3](https://arxiv.org/pdf/1710.00914)。因此 (K8) 没有另外的平移相位。(K6) 剩下的移位恰为
$$
e_B(-\ell k A_0)=e_{B_2}(-\ell k\overline{B_1})=e_r(a\ell),\qquad r=B_2/(k,B_2).
$$
约分后 $r\mid q,\ w=q/r,\ (r,w)=1$。写 $ad-br=1$，取 $j$ 使 $w\mid d+rj$。则
$$
 \begin{pmatrix}a\sqrt w&b/\sqrt w\\r\sqrt w&d/\sqrt w\end{pmatrix}
 \begin{pmatrix}1&j/w\\0&1\end{pmatrix}
 =w^{-1/2}\begin{pmatrix}aw&b+aj\\q&d+rj\end{pmatrix}.
$$
右边正是另一 Atkin–Lehner 矩阵。故在变换中涉及的尖点可取这种矩阵再平移，频率 $m$ 上多一个模为 1、与谱向量无关的因子。两次 Atkin–Lehner 作用的复合仍酉，且与层外 Hecke 作用对易。[谱矩 (S7)](Spectrum.md)的证明可逐字使用。这一论证只处理矩阵、层与相位，不代替 Voronoi 核的估计。

## 3　先直接估计连续谱

仍令 $q$ 平方自由，$(N,q)=1$。本节 $r$ 跑遍 $q$ 的约数，$w=q/r$。尖点 $1/r$ 给出一套完整代表。用以这些尖点标号的 Eisenstein 基，在无穷尖点展开。取 $s=1/2+it$，按[谱矩稿](Spectrum.md)记 $r_f(m)=\sqrt{|m|}\rho_f(m)$。对 $m\ne0$，其系数除固定的归一化常数外为
$$
 \frac{\pi^s |m|^{s-1/2}}{\Gamma(s)}\,
 w^{-s}\!\!\sum_{\substack{r\mid c\\(c,w)=1}}\frac{C_c(m)}{c^{2s}},
 \qquad C_c(m)=\sum_{u\bmod c}^* e_c(mu).
$$
先在 $\Re s>1$ 展开再亚纯延拓。这里用的是 [Kıral 与 Young (3.2)–(3.4)](https://arxiv.org/pdf/1710.00914) 与 [Pascadi 引理 3.2](https://arxiv.org/pdf/2404.04239#page=13) 在一端为零时的模数和，单位扭转不改变 Ramanujan 和。连续谱归一化与换基见 [Young §10](https://arxiv.org/pdf/1710.03624#page=30)。

对 $p\nmid q$，Euler 因子为 $F_p=(1-p^{-2s})\sum_{i=0}^{v_p(m)}p^{i(1-2s)}$。$p\mid w$ 时取 1，$p\mid r$ 时取 $F_p-1$，后者在 $p\nmid m$ 时模为 $1/p$，其余至多 $O(v_p(m)+1)$。提出 $1/\zeta(2s)$ 后，有限的 $(1-p^{-2s})^{-1}$ 因子由约数界支付。这里用[经典无条件界 $1/\zeta(1+iu)\ll\log(2+|u|)$](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B76FE45D0D92C2AD57554193984D265E/S0004972723001338a.pdf/div-class-title-bounding-zeta-on-the-1-line-under-the-partial-riemann-hypothesis-div.pdf#page=1)；$u=0$ 处取延拓值零。由 $|\Gamma(s)|^2=\pi/\cosh\pi t$ 得
$$
 \frac{|r_{\infty,E_{1/r}}(m)|}{\sqrt{\cosh\pi t}}\ll_* \frac{(m,r)}{r\sqrt w},
 \qquad
 \sum_{r\mid q}\frac{|r_{\infty,E_{1/r}}(m)|^2}{\cosh\pi t}
 \ll_* \frac{(m,q)}{q}.
$$
最后一式在上述尖点仍成立，因固定 $t$ 的换基酉。对两端分别用三角不等式及 Cauchy，利用
$\sum_{n\le L}(n,q)\le L\tau(q)$ 和 $(Nz,q)=(z,q)$，在 $|t|\le T$ 上的混合矩至多
$$
\ll_* \|a\|_2\sqrt L\ \frac{T\sqrt{ZL}}q,\qquad |b_\ell|\le1 .
$$
(K4) 给出 $ZL\le q^2 N^{O(\eta)}$，故费用至多 $T N^{O(\eta)}$。这允许在对尖点谱作 Voronoi 之前单独剥离连续谱，避免把 Eisenstein 级数的留数漏入对偶和。
