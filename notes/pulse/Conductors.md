# 四角乘积的导子与重合尾项

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文讨论单个固定的 $N$。第 1 节的相关下界有本地 Lean 证明。[约分](../../lean/ShortIntervalChenPulseRatio.lean)与[本原频率](../../lean/ShortIntervalChenPulsePrimitive.lean)已有整数形式的 Lean 证明。第 2 节的解析尾界仍为纸面推导。最后一节写出需要解决的和式。

## 1　输入

记 $l=A+\lfloor H/4\rfloor,\ R=A+\lfloor H/2\rfloor,\ T=\lfloor l^{1/3}\rfloor,\ I=(T,R]\cap\mathbb N$。沿用[单目标稿](Solo.md)中的 $L,D,c_q$ 和 $F$。即
$$
 F(m)=\sum_{L<r\le D} b_r C_r(N-m),\quad
 b_r=\sum_{q\le D,\ r\mid q}\frac{c_q}q,\quad
 |b_r|\le\frac{1+\log D}{r},\quad C_r(x)=\sum_{a\bmod r}^{*} e(ax/r).
$$
$e(t)=\exp(2\pi it)$。本稿使用 $b_r$ 仅支撑于与 $N$ 互素的平方自由数这一性质。对实际筛，基行的模数是素数连乘的约数，标记行只多乘一个不在该连乘内的素数。参见近端（项目模块 `HourNearSigned`）与远端（项目模块 `HourFarSigned`）的 coefficient 定义和[二点说明](SoloPeriod-review.md)。对其他筛系数，以下结论须另验支撑条件。

写 $U=\lfloor N^{0.203}\rfloor$。取 $1\le h,g\le U$，对 $\nu=(a,b)\in\{0,1\}^2$ 置
$$
 u_\nu=i+ag,\quad v_\nu=j+bh,\quad x_\nu=N-u_\nu v_\nu .
$$
求和域 $\mathcal R$ 定为 $i,j>T$ 且四个 $u_\nu v_\nu$ 都属于 $(l,R]$。所以 $x_\nu\in[N/4,N)$，不需处理 $C_r(0)$ 的大值。域中 $i+g,j+h\le R/T$。四个角的坐标互异，数值 $u_\nu v_\nu$ 可能重合。下文允许重合。

四角定理（项目模块 `PulseCorner`）在原命题每个充分大的失败 $N$ 上给出两个非零短移位，使
$$
 \mathcal C(h,g)=\sum_{(i,j)\in\mathcal R}\prod_\nu F(u_\nu v_\nu)
 >8\kappa^2 H/(\log N)^{17},\qquad
 \kappa=C_0^2/5529600000. \tag{1}
$$
其中 $h$ 在指定集合 $P$ 的差集中，取定 $h$ 后 $g$ 在任意再指定的集合 $S$ 的差集中，$P,S\subseteq[0,U]$，基数下限分别为 $(\log N)^{29},(\log N)^{154}$。特别地可以同时取 $h,g$ 不超过各自基数下限的上取整。这里没有素数权或其他卷积权。

## 2　整组分母的删除

令 $\mathbf r=(r_\nu)_\nu$ 为展开 (1) 的一组分母，$Q=\prod_\nu r_\nu$。称只在一个 $r_\nu$ 出现的素数为该分母的独有素数。在 $v_\nu$ 固定时定义
$$
 d_\nu=\prod_{\substack{p\mid r_\nu,\ p\ \text{独有}\\p\nmid v_\nu}}p,\quad
 E_j=\frac{Q}{\prod_\nu d_\nu},\qquad
 E_*=\prod_{p:\,k_p\ge2}p^{k_p},\quad
 k_p=\#\{\nu:p\mid r_\nu\}.
$$
$E_*$ 与求和点无关，$E_j$ 与 $i$ 无关，$E_*\mid E_j$。这里对只出现一次的 $p$，只检查**对应角的** $v_\nu$。不能把 $p\mid v_\mu$ 对另一个角 $\mu$ 也算进去而不改证明。

**尾项引理。** 对任意 $Y\ge1$，
$$
 \sum_{(i,j)\in\mathcal R}
 \sum_{\mathbf r:\ E_j>Y}
 \prod_\nu |b_{r_\nu} C_{r_\nu}(x_\nu)|
 \ \ll\ N^{o(1)} H (Y^{-1/4}+N^{-0.203}). \tag{2}
$$
$E_j$ 换作 $E_*$ 也成立。若 $(g,h)=N^{o(1)}$，则 $1/4$ 可换成 $1/2$。列方向交换 $i,j$ 和 $g,h$ 即可。$o(1)$ 一律只依赖固定的幂界，后一档另含 $(g,h)$ 引起的损耗。

### 2.1　逐点局部界

令
$$
 w=w(i,j)=\prod_{\substack{p\le D,\ p\nmid N\\ p\mid x_\nu\text{ 对至少两个角成立}}}p .
$$
先固定 $(i,j)$，并令 $\alpha=1/4$。有
$$
 \sum_{\mathbf r} E_j^\alpha
       \prod_\nu |b_{r_\nu}C_{r_\nu}(x_\nu)|
 \ll N^{o(1)}w . \tag{3}
$$
证明如下。取出四份 $1+\log D$，用 $|C_p(x)|\le(p,x)$，再将分母放宽到任意由 $p\le D,\ p\nmid N$ 组成的平方自由数。局部项由选取的角集 $J$ 决定。置 $k=|J|$ 和 $t=\#\{\nu\in J:p\mid x_\nu\}$。空集给 1，其余分三类。

* $k=1$，若 $p\mid v_\nu$，则 $p\nmid x_\nu$，费用至多 $p^{\alpha-1}\le1$。这些 $p$ 仅来自 $j(j+h)$。其余费用为 $p^{t-1}$。
* $k\ge2$ 且 $t=0$，费用至多 $p^{\alpha k-k}\le1/p$。
* $k\ge2$ 且 $t>0$，费用至多 $p^{\alpha k-k+t}$。若 $t=1$ 则不超过 1，若 $t\ge2$ 则不超过 $p$，此时 $p\mid w$。

所以非特殊素数给至多 $1+15/p$，特殊素数都整除 $j(j+h)\prod_\nu x_\nu$，每个至多损失常数倍与对应的 $w$ 因子。前者的乘积至多对数幂，例如用 $\sigma=1+1/\log D$，$p\le D$ 时 $1/p\le e/p^\sigma$，再用 $\zeta(\sigma)\le1+\log D$。后者的常数乘积受固定次约数函数控制，均为 $N^{o(1)}$。

当 $\alpha=1/2$ 时，前两类不变。第三类 $t\le2$ 仍然足够。$t\ge3$ 时，必有同一行和同一列各有两个命中。因 $p\nmid N$，命中处两个坐标都是单位，故 $p\mid h$ 且 $p\mid g$。局部至多多付一个 $p$，全局至多多付 $(h,g)$。

最后，无权总和直接被 $N^{o(1)}$ 控制，因为不含 $E_j^\alpha$ 时局部至多 16 且几乎处处为 $1+O(1/p)$。因此逐点尾项至多
$$
 N^{o(1)}\min(1,w/Y^\alpha) . \tag{4}
$$
截在 1 是必须的，否则下一步每条剩余类的端点误差会被放大。

### 2.2　行内中国剩余定理

固定 $j$。记 $k=j+h$，
$$
 \Delta_j=gh(Nh+gjk)(Nh-gjk).
$$
每个 $p\mid w$ 都整除 $\Delta_j$。若两个命中角在同一行或同一列，得 $p\mid g$ 或 $p\mid h$。若在一条对角线上，联立 $ij\equiv(i+g)k\equiv N$ 或 $ik\equiv(i+g)j\equiv N$ 即得 $Nh+gjk\equiv0$ 或 $Nh-gjk\equiv0$。

只要 $\Delta_j\ne0$，$w$ 的候选数就至多 $\tau(|\Delta_j|)=N^{o(1)}$。逐个 $p\mid w$ 指定一个命中角，它确定 $i\equiv N/v_\nu-ag\bmod p$。共有至多 $4^{\omega(w)}=N^{o(1)}$ 种指定，CRT 合并为各一条模 $w$ 的剩余类。可用的 $i$ 是连续段，设其基数为 $M_j$。因此固定行的尾项由 (4) 控制为
$$
 \ll N^{o(1)}\max_w \min(1,w/Y^\alpha)(M_j/w+1)
 \ll N^{o(1)}(M_j/Y^\alpha+1).
$$
若 $\Delta_j=0$，则 $g j(j+h)=Nh$，至多一个正整数 $j$，整行费用至多 $M_j N^{o(1)}$。

行数以及单行最大长度都不超过 $R/T\le H N^{-0.203}$，见 gap（项目模块 `SoloGap`）。又 $\sum M_j\le\sum_{l<n\le R}\tau(n)\le HN^{o(1)}$。求和即得 (2)。即使两角乘积碰巧相等，证明仍然有效。

## 3　清理后每个相位的分母

固定一组剩余分母，保留其**全部**本原分子。写
$$
 \Phi(i,j)=\sum_\nu\frac{a'_\nu}{r_\nu}\big[N-(i+ag)(j+bh)\big],
 \qquad (a'_\nu,r_\nu)=1 .
$$
当 $E_j\le Y$ 时，将 $\Phi$ 看作关于 $i$ 的一次式，其斜率约分后的分母 $d$ 满足
$$
 d\ \ge\ \prod_\nu d_\nu=Q/E_j > L^4/Y. \tag{5}
$$
证明时乘上公分母 $\operatorname{lcm}(r_\nu)$，再对每个独有且不整除对应 $v_\nu$ 的 $p$ 取模。恰有一项非零，故该 $p$ 不会被约去。所有这些 $p$ 互异。双线性项 $ij$ 的系数也满足 (5)，且对它只需 $E_*\le Y$。没有用到分子之间的随机性。

还有一个可保留完整二维系数的版本。只按 $E_*$ 删除，与 $i,j$ 无关。任意固定行中，$E_j/E_*$ 是 $j(j+h)$ 的因子，因为所补的素数互异。因此
$$
 d>L^4/(Y j(j+h)).
$$
对活动行，$j(j+h)\le (R/T)^2\ll R^{4/3}\le N^{4/3}$，用到 $R\le24T^3$。列同理。取 $Y=N^{0.01}$，即使远端也有 $4\cdot0.37124-4/3-0.01>0.1416$。于是两方向每个活动行列的周期均值都**严格等于零**，此处取周期延拓的四因子之积，窗指示不参与延拓。不能把这个零均值推到不满周期的区间。

## 4　尚需估计什么

以 $Y=N^{0.01}$ 为例，按 $E_j$ 删除的总误差为 $O(HN^{-0.0025+o(1)})$。剩余行频率的约分分母在近端至少为 $N^{1.62396-o(1)}$，远端至少为 $N^{1.47496-o(1)}$。若只用对数幂短移位，总误差还可用 $O(HN^{-0.005+o(1)})$。这里 $0.01$ 没有特别意义，可用任意固定小正数。

定义 $\mathcal C_Y(h,g)$ 为只保留 $E_j\le Y$ 的 (1)。原题的一个充分条件是，对每个充分大的合法窗口存在第 1 节的 $P$，使每个 $h\in |P-P|\setminus\{0\}$ 都有可依赖于 $h$ 的 $S$，满足
$$
 \mathcal C_Y(h,g)\le 4\kappa^2 H/(\log N)^{17}
 \qquad (g\in|S-S|\setminus\{0\}). \tag{6}
$$
这个条件尚未证明。分母大并不表示相位远离整数，例如 $1/d$ 在远短于 $d$ 的整段上几乎不变。式 (2) 的用途是先锁定可去掉的分母组，避免对某些分子单独使用绝对值后丢掉 Ramanujan 和结构。
