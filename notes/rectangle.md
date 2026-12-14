# 从局部反例到整条乘积带的联合估计

**joodty · v1.1.0**　[阅读指南](../RESULTS.zh.md) · [验证范围](../FORMALIZATION.md) · [MIT](../LICENSE)

> 本文为待复核的阶段研究。旧结论的分析输入与 GRH 相关依赖见[原稿说明](../PAPER.zh.md)。文中的“项目模块”沿用原环境的名称，省略 ShortIntervalChen 前缀。可独立使用的公开模块附源码链接。没有整题验收结论。

2026 年 12 月 13 日。研究记录，针对 L-goldbach-cut-7c10a347ab9f2a189f5c090a。未向 Jenkins 送验。记 $L=A+\lfloor H/4\rfloor$，$R=A+\lfloor H/2\rfloor$，$\ell=\log N$。题面见 [研究笔记 §1](../PAPER.zh.md)。

## 1. 局部四点上界为何不成立

以下是纸面证明，针对 [v1.0 §4 式 (1)](../PAPER.zh.md) 和 项目模块 `PrismFinal` 两条充分条件的前提。已经证明的条件蕴涵仍然正确。下述构造不满足已知的全部失败必要条件，也不给出任何失败偶数。

取任意充分大的偶数 $N$，$A=0$，$H=\lceil N^{0.817}\rceil$，$t=\lfloor\sqrt{H/3}\rfloor$，$G=\lceil N^{0.01}\rceil$，$I_0=[t,t+G)\cap\mathbb Z$。对 $r,j\in I_0$，一致地 $rj/H=1/3+o(1)$，故所有乘积都在 $(L,R]$ 内。

在 $[N^a,2N^a)$ 的三个素数带分别取 $a=0.32,0.055,0.05$。丢掉整除以下任意整数的素数：

$$
N,\qquad rj,\qquad N-rj\qquad (r,j\in I_0).
$$

每个正整数不超过 $N$，至多有 20 个不小于 $N^{0.05}$ 的不同素因子。因此各带合计删除 $O(G^2)$ 个，按素数定理，每带仍有 $\gg N^a/\ell$ 个。仅需固定比例区间上的切比雪夫素数下界。记余下的三带分别为 $P,B,C$。

取 $X\subset P$，$Y\subset\{bc:b\in B,c\in C\}$，各保留元素最多的一个以 2 的幂为端点的半开区间。区间个数有绝对上界。三带不交，素因子分解唯一。取除数标签均为 1，整个直积的像为 $S=XY$，没有按对删边。于是

$$
|S|\gg N^{0.425}\ell^{-3},\qquad N^{0.425}\le d<8N^{0.425}\quad(d\in S).
$$

对每个 $n=rj$，$(n,d)=(N-n,d)=1$。因此

$$
F_S(n)=\sum_{d\in S}\mathbf1_{(n,d)=1}
 \prod_{p\mid d}\left(\mathbf1_{p\mid N-n}-\frac1{p-1}\right)
 =-\sum_{d\in S}\frac1{\varphi(d)}=-c_N,\quad c_N\gg\ell^{-3}.
$$

左式是完整中心化权。这里一个整除事件都没有，减去均值的项本身就产生了同向偏差。对 $2\le Q\le G$，取 $I=J=[t,t+Q)$。排除 $r=s,j=k,rj=sk,rk=sj$ 合计最多删 $4Q^3$ 项。每一保留项等于 $c_N^4$。于是同时对每个 $8\le Q\le G$ 有

$$
\mathcal C(I,J)\ge \tfrac12 Q^4c_N^4\gg Q^4/\ell^{12}> Q^4/(1+\ell)^{77}.
$$

这还说明任何固定指数大于 12 的同类要求都不能在这族矩形上成立。对任意固定 $0<\varepsilon<0.01$，充分大时同一个 $S$ 同时击中所有 $N^\varepsilon\le Q\le N^{0.01}$。先按 $S$ 选择 $Q$ 不能回避。

### 1.1 核对实际筛权及截断

- $x=p\in X$ 为素数，在 $[N^{1/6},N^{1/3}]$ 内，除以自身得到 1，满足 first。$y=bc$ 平方自由，$b,c<p$。两侧均与 $N$ 互素，各自素因子个数的奇偶性和最大素因子相对于 $z=N^{0.1+o(1)}$ 的位置固定。任意固定 $k$ 下 $p>\ell^k$。见 项目模块 `AtlasLabel`、项目模块 `AtlasSides`。
- $p$ 是唯一标记，超过基础筛限而低于 $N^{1/3}$。标记行的水平为 $D_p=\lfloor N^{0.49999}/p\rfloor+1=N^{0.17999+o(1)}$，筛限为 $N^{0.17999/3+o(1)}$。$b,c$ 均在其中。$bc<D_p$，上 Rosser 检验只有第一奇数位 $b^3<D_p$，因 $0.165<0.17999$。故标记系数为 1，基础系数为 0，总系数为 $-1/2$。$pbc$ 不能整除前缀素数积，且在 $(N^{0.40849},N^{0.49999}]$ 内。见 权重（项目模块 `NovaHalfSigned`）、标记行（项目模块 `NovaHalfWeightsRows`）、剩余模数（项目模块 `NovaSmoothTail`）。
- 标签 $1,1$ 满足 Band（项目模块 `LiftBand`），每个商仍为原数。对于 Ready（项目模块 `FluxReady`）所允许的每对正整数 $u,v$，费用条件（项目模块 `LiftExpense`）给 $uv\,|S|\ell^{17}\le H$，从而 $\max(u,v)\le uv\ll N^{0.392}\ell^{-14}=o(t)$。所以取行起点 $t$、列左开端点 $t-1$ 对所有这些选择都合法。
- 项目模块 `PrismFinal` 的前提只要求 simple、coarse、Band 和截断。构造没有证明 rigid、survivor 或 obstruction，故不能否定这些带有额外条件的尝试，更不能否定原题。

## 2. 替换为全带估计

只取 $V=\lceil N^{1/20}\rceil^3$，$I=(V,R]\cap\mathbb Z$，所有模数共用。定义 $M_{ij}=\mathbf1_{L<ij\le R} F_S(ij)$，$T_{ij}=\sqrt{ij}M_{ij}$。令

$$
E=\operatorname{tr}((T^\top T)^2)
 =\sum_{j,k\in I}jk\left(\sum_{i\in I}i M_{ij}M_{ik}\right)^2.
$$

记 $E_*$ 为完全展开后只留下 $i\ne l,j\ne k,ij\ne lk,ik\ne lj$ 的和。每项为 $ijkl M_{ij}M_{ik}M_{lj}M_{lk}$。充分条件是对每个实际允许的集合族证明

$$
E_*\le R H^3/\ell^{74}.
$$

这是对整段求一次和，允许某个小块内每一项均为正。没有先对小块取绝对值。早期 NovaRect 已给出一般矩形不等式。此次把它接到新的本原中心化模数集上，整个窗口共用固定截断，并且复用现有的去重合估计。

Band（项目模块 `AsterBand`）和 Test（项目模块 `AsterTest`）中的关键步骤如下。

1. 对所有 $S$，费用条件允许 $V$，而 $R\le (R-L)V$。用于筛除素数幂、均匀选择 Vaughan 分解及两次 Cauchy 的几何条件由此都满足。
2. 设 $Z$ 为原有 primeTrace。交换有限和后，$Z$ 恰为 $M$ 与 Vaughan 系数和素数对数权的双线性和。项目模块 `NovaRectWindow` 给 $Z^4\le7680(H/R)\ell^{13} E$。
3. 对任意固定 $k,\epsilon>0$，充分大时 $E\le E_*+4\epsilon R H^3/\ell^k$。具体用 $|F_S(n)|\ll N^{1/400}$ 和 $N^{0.01}\ell^k R=o(HV)$。
4. 取 $\kappa=(\mathrm{anchor}/128)^4/7680$、$k=73,\epsilon=\kappa/8$，则上述充分条件给出 $|Z|\le\mathrm{anchor}\cdot H/(128\ell^{15})$。调用 prime_sufficient（项目模块 `LiftPrimeCriterion`）即得条件蕴涵。指数 74 来自 $4\times15+13+1$，与原题长度指数无关。

正式入口为 ChenAster.band_sufficient。其前提中的全带上界待证。沿用项目环境中的外部解析输入，未独立审计全部上游依赖。

## 3. 用六对模数的公因子作联合剔除

[Aquila 预印本 §5](https://hexagonmath.org/pdf/2612.01170v1) 分析分解模数在两次离散化中的公因子。这里不使用其素数分布结论，改为控制原矩形四个位置的**模数标签**。和 [OpenAI 的算术张量几何](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) 的联系在于把共享指标保留到最后一次联合求和。下面的证明只用有限和、同余类计数、约数估计，不假设新预印本正确，也没有直接调用其谱泛函定理。

取 $0<\delta\le 1/100$ 固定，$G=\lfloor N^\delta\rfloor$，对四个反射位置分别展开 $F$，用 $d_1,d_2,d_3,d_4$ 表示四个模数。$E_{\rm sep}$ 只保留 $E_*$ 中**所有六对** $\gcd(d_\alpha,d_\beta)<G$ 的有符号项。任意固定整数 $k\ge0$ 都有

$$
|E_* - E_{\rm sep}|=o\left(RH^3/\ell^k\right).
$$

这里仅要求 $S\subset[1,N]$ 由与 $N$ 互素的平方自由数构成。即使整个 $S$ 是根据 $N$ 和窗口临时挑出的，该式仍一致成立。它适用于完整的中心化因子，包括没有整除命中的分支。

令 $T\ge1+\log N$ 同时控制 $n\le N$ 的正整数约数个数。设 $M_d$ 为 §1 中的单个被加项。已有的 masked_multiple 在求绝对值后仍保留了 $\gcd(t,N-n)/\varphi(t)$。将它用于每个 $t\mid d,t\ge G$，并对变动的一列利用一次同余计数。对 $n<N,hb<N,b-a\le2Z,Z\ge G>0$，得到

$$
\sum_{a<j\le b}\sum_{d,e\in S,\ (d,e)\ge G}
 |M_d(n)M_e(hj)|\le48 T^7 Z/G .
$$

约数和会重复计费，但这里只上界被删项。取 $W=R-L$。当 $RG\le WV$ 时，对另一个角的行指标 $h=i$ 或 $l$，均可取 $Z=3W/i$，因为 $ij,lj\in(L,R]$ 给 $i\le3l$。剩余两角各由 $4T^2$ 控制。整带求和用 frame（项目模块 `NovaRectFrame`），四边与两条对角线用 [orbit_reduce](../lean/ShortIntervalChenNovaRectOrbit.lean) 合并，得到有限界

$$
|E_*-E_{\rm sep}|\le 165888\,W^3R(1+\log R)T^{11}/G.
$$

这里还要求 $0<V,\ G\ge1,\ L\le R\le3L,\ R<N$。固定 $\delta$ 后，$T=C_\delta N^{\delta/22}$ 足够，分母用 $G\ge N^{3\delta/4}$。新充分条件为 $E_{\rm sep}\le RH^3/(2\ell^{74})$，仍需控制不共享大因子的有符号项。

Lean 4.36.0 本地复核顺序为 Joint（项目模块 `AsterJoint`）、Frame（项目模块 `AsterFrame`）、Tensor（项目模块 `AsterTensor`）、Mix（项目模块 `AsterMix`）、Criterion（项目模块 `AsterCriterion`）。关键定理为 joint_row、six_cost、overlap_negligible、separated_sufficient。和 §2 两个模块一起编译通过，所打印的定理只列出 propext、Classical.choice、Quot.sound。

## 4. 只保留短行，按原来的向量检验误差

这里和 §3 是两条独立路线，都从 §2 出发。设 $M_{ij}=1_{L<ij\le R}F_S(ij)$，$M^-$ 再限制 $i^2\le R$，$M^{--}$ 同时限制 $i^2,j^2\le R$。把 §2 的非负质量写作 $E(M)$。精确地有

$$
E(M)+E(M^{--})=2 E(M^-).
$$

任何有贡献的矩形必有两行都不超过 $\sqrt R$ 或两列都不超过 $\sqrt R$，不然最长行与最长列的乘积已越过上限。两类总和因转置相等，交集又是平方和。这一步只有精确的因子 2。

设 $G_{jk}=\sum_i iM^-_{ij}M^-_{ik}$，$b_i(j)=j M^-_{ij}$。对任意实矩阵 $P$ 有

$$
E(M^-)=\sum_{j,k}jkG_{jk}(G_{jk}-P_{jk})+\sum_i i\,b_i^\top P b_i.
$$

因此若对所有实际支集，右边两项各自至多 $RH^3/(4\ell^{74})$，即可推出原题。第二项只要针对实际行向量检验。这里甚至允许 $P$ 非对称，复数算子则先取实部。完全不需要先估计 $P$ 的全部元素平方和。

已编译 half_identity（项目模块 `AsterHalf`）、packet_bound（项目模块 `AsterPairing`）、packet_sufficient（项目模块 `AsterPacketTest`）。最后一个把新检验接回 FrozenTarget。第一个剩余和仍未控制。

## 5. 频率图的两种剔除方式

以下将纸面解析估计与已通过 Lean 的有限代数部分分开。用 $D=\max S$ 表示模数尺度（与旧稿 §6 的列尺度不是同一符号）。实际两侧各在一个二进区间内，故 $D/4<d\le D$。有 $D\gg N^{0.37124}$ 且 $D\le N^{0.49999}$。每个 $d$ 分为两个互素因子，均不超过 $N^{1/3}$。令行号 $l\in(V,\sqrt R]$，列区间 $J_l=\{j\in I:L<lj\le R\}$，长度上界 $J=W/l+1$。移动情形 $J\gg N^{0.37125}$，原点情形 $J\gg N^{0.4085}$。

### 5.1 归一化与大筛

用 $e_d(x)=\exp(2\pi i x/d)$，将 $M_d$ 通过同余式延拓到整数。频率节点为 $v=(d,a)$，$a$ 取模 $d$ 的单位，$\nu_v=a/d\in[0,1)$。定义

$$
A_v(j)=\sum_{r\bmod d} M_d(rj)e_d(-ar),\qquad
F_S(lj)=\sum_v d^{-1}e_d(al) A_v(j).
$$

对 $p\mid d$，局部系数为 $1_{p\nmid j}(e_p(-Na\overline{d/p}\,\overline j)+1/(p-1))$，非单位频率的系数为零。故 $|A_v(j)|\le N^{o(1)}$。另一个用处是有精确恒等式

$$
\sum_{a\bmod d}^{*}\left|\sum_j z_j A_{d,a}(j)\right|^2
=\frac{d}{\varphi(d)}\sum_{\chi\bmod d}^{*}\left|\sum_j z_j\chi(j)\right|^2.
$$

右侧星号指本原特征。确实，$M_d(n)=\varphi(d)^{-1}\sum_\chi^*\overline{\chi(N)}\chi(n)$，先用加法 Parseval 再用乘法正交即得。因而对长度不超过 $J$ 的区间，$\|A\|_{\rm op}^2\ll D^2+J$，见[乘法大筛，Lecture 3](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Parkcitylectures.pdf#page=49)。该式适用于区间内任意复权。

### 5.2 以双向度数或算子范数为条件

每行 $l$ 可以独立地选取一个节点矩阵 $B_l$，并在 $J_l\times J_l$ 上取

$$
P_{jk}=\Re\sum_l l\,1_{j,k\in J_l}\sum_{v,w}
\frac{e(l(\nu_v+\nu_w))}{d_vd_w} B_l(v,w) A_v(j)A_w(k).
$$

若 $B_l$ 全为 1，就还原 $G$。若存在固定 $\sigma>0$ 使

$$
\|B_l\|_{\rm op}\le N^{-\sigma}\min(J,D^2),
$$

则 §4 第二项的绝对值 $\ll RH^3 N^{-\sigma+o(1)}$。证明如下。将 $b_i$ 限制在 $J_l$ 后，单个 $l$ 的二次型至多

$$
\ll l\|B_l\|_{\rm op}(1+J/D^2)\sum_{j\in J_l}|b_i(j)|^2
\ll N^{-\sigma} l J^2 (R/l)^2 N^{o(1)}.
$$

最后一步用到 $F_S(ij)\ll N^{o(1)}$，因为有贡献时 $ij<N$。两行能有公共列则 $i\asymp l$ 且 $|i-l|\ll lW/R$。又 $lW/R\gg N^{0.02125}$。乘回 $i$，对 $i,l$ 求和后得到 $\ll N^{-\sigma+o(1)} RW^3\sum_l l^{-1}$。

特别地，若非零项模至多 1，最大出度和入度为 $K_1,K_2$，则可取 $\|B_l\|_{\rm op}\le\sqrt{K_1K_2}$。这允许严重不对称的删边，也允许矩阵本身有抵消。旧稿 §7 对指定素数列有相近量级的对称删边。这里的增量是把它用于全带的有符号四点和，允许逐行换图、双向不同度数和稠密低范数矩阵。

固定节点 $(e,b)$ 和 $g=(d,e)$，令 $q=de/g$，用 $h$ 代表 $q(a/d+b/e)\bmod q$。则 $b(d/g)\equiv h\pmod {e/g}$。每个整数 $h$ 给至多常数个 $d$，随即唯一确定 $a\bmod d$。对 $g\mid e$ 求和只损 $N^{o(1)}$。因而每行可任取一份共同整数清单，大小至多 $N^{-2\sigma}\min(J,D^2)$，去掉全部相应的有符号分子。两端都能用这一计数。

### 5.3 只控一个方向，另一端任意

试图只控每个 $v$ 的邻居数，允许一个 $u$ 被所有 $v$ 选中。此时上面的双向 Schur 界不够。以下给出另一项纸面估计，直接针对变换后的两个频率节点。取 $m=\operatorname{den}(\nu_v-\nu_w)$ 为最简分母。对任意长度不超过 $J$ 的整数区间 $\mathcal J$，若 $m>N^{0.04}$，则

$$
\left|\sum_{j\in\mathcal J} A_v(j)\overline{A_w(j)}\right|
\ll J N^{-0.0189+o(1)}.\tag{A}
$$

证明用 [Aquila §5](https://hexagonmath.org/pdf/2612.01170v1) 中分模数的差分思路。这里有独立的简单极点判据，未直接援引该文的分布命题。

1. 将 §5.1 的两个局部乘积展开。在两侧分别选择常数项的素数积为 $t_1,t_2$，写 $t=t_1t_2$。该项系数为 $1/(\varphi(t_1)\varphi(t_2))\le t^{-1}N^{o(1)}$。选择常数以前相位的导数模数（即逆元相位非零的素数积）恰为 $m$。因为 $p\nmid N$，两侧非零局部系数抵消当且仅当分母约掉 $p$。选择以后记非零局部素数积为 $m'$，有 $m/t\le m'\le\operatorname{lcm}(d_v,d_w)$。对剩余零相位处的单位条件作容斥，得到 $r\mid\operatorname{lcm}(d_v,d_w)/m'$，代 $j=rn$，$r$ 与 $m'$ 互素。若 $r$ 或 $t$ 超过 $N^{0.019}$，用 $(J/r+1)/t$ 即可。其余项取 $X=2J/r$ 作长度上界，剩下的是

$$
\sum_{n\in\mathcal I}\prod_{p\mid m'}1_{p\nmid n} e_p(c_p/n),\qquad c_p\ne0.
$$
   以下按 $X$ 归一化，最终还有 $1/(rt)$ 的节省。所有容斥与常数项的项数都是 $N^{o(1)}$。
2. 对平方自由奇数模 $Q$，使用[Polymath，Lemma 4.2 与 §4C](https://msp.org/ant/2014/8-9/ant-v8-n9-p.pdf#page=72)。零次、一次或两次差分后，对每个好素数和任意加法线性扭曲，完全和 $\ll\sqrt p$。零次有一个简单极点。一次的非零位移给两个简单极点。二次位移 $u,v$ 模 $p$ 均非零时，四个极点候选为 $0,-u,-v,-u-v$，符号为 $+,-,-,+$。若 $u+v\ne0$，零点处的极点保留。若 $u+v=0$，零点处系数加倍且 $p$ 奇，仍非零。加上线性项无法消掉简单极点。排除的点数有界。在坏素数上用 $p$，经 CRT 和区间 Fourier 完成，未归一化和至多

$$
N^{o(1)}\sqrt{\gcd(Q,h_1h_2)}(X/\sqrt Q+\sqrt Q),
$$
   其中位移为 $h_1 a,h_2 b$，$a,b$ 都与 $Q$ 互素。少于两次时未用的 $h$ 取 1。任意 $T\ge1$ 都有 $T^{-1}\sum_{1\le h\le T}\sqrt{(h,Q)}\le\sum_{z\mid Q}z^{-1/2}=N^{o(1)}$。
3. 写 $m'=abQ$，三者两两互素。对周期 $a$ 的有界因子，用 $1\le h\le\lfloor X/a\rfloor$ 平移 $ha$。先对外层变量用 Cauchy 去掉周期因子，再展开平方。区间与自身平移的交仍是区间。若余下序列为 $g$（包含区间指示），$T=\lfloor X/a\rfloor$，则

$$
|S/X|^2\ll T^{-1}+T^{-1}\sum_{1\le h<T}X^{-1}\left|\sum_n g(n+ha)\overline{g(n)}\right|.
$$
   在第二次差分前按 $h$ 用 Cauchy，第二次去掉周期 $b$。结合上一步，得到

$$
|S/X|\ll N^{o(1)}\left((a/X)^{1/2}+(b/X)^{1/4}+(Q^{-1/2}+\sqrt Q/X)^{1/4}\right).
$$
   一次差分时去掉中间项，末项改平方根。零次则直接用 $m'^{-1/2}+\sqrt{m'}/X$。
4. 若 $m'\le N^{0.60}$，零次足够。注意 $m'\ge N^{0.04}/t$。若 $N^{0.60}<m'\le N^{0.888}$，将 $m'$ 的每个素数分给含有它的四个原始因子之一。令 $a$ 为所得四块中的最大者，则 $a\le N^{1/3}$，$N^{0.60-1/3}<Q=m'/a\le N^{0.666}$，用一次差分。若 $m'>N^{0.888}$，从第一对块取大的作 $a$，第二对取小的作 $b$，故 $a\le N^{1/3}, b\le N^{1/4}$，$N^{0.888-7/12}<Q\le N^{7/12}$，用两次差分。各分支乘回 $1/(rt)$ 后，最紧的是 $(0.37125-1/3)/2>0.0189$。这就证明了 (A)。

由有理数最简分母计数，固定一个节点，分母至多 $Q_0=\lfloor N^{0.04}\rfloor$ 的差只有至多 $Q_0^2$ 个。设每个节点 $v$ 可以选自己的任意邻居集 $U_v$，大小不超过 $K$，反向无限制。若 $|w_{vu}|\le 16/D^2$，用 (A) 控制内层能量，再向另一边用大筛，得到

$$
J^{-2}\sum_{j,k\in J_l}
\left|\sum_v\left(\sum_{u\in U_v} w_{vu}A_u(j)\right)A_v(k)\right|^2
\ll N^{o(1)} K\left(N^{0.08}+K N^{-0.0189}\right)\left(J^{-1}+D^{-2}\right).
$$

取 $K\le N^{0.195}$，右边至多 $N^{-0.00015+o(1)}$。对 §4 的原行向量用一次 Cauchy 得幂次节省。若只用平凡相关界，能保证的单向指数为小于 $0.185625$。这两种数值指可任意选择的邻居数，不能换算成原题的素数窗口。

**Lean 边界。** [conductor_count、conductor_sum](../lean/ShortIntervalChenAsterConductor.lean)、[correlation_sieve](../lean/ShortIntervalChenAsterCorrelation.lean) 和 [directed](../lean/ShortIntervalChenAsterDirected.lean) 已编译，证明了从一般相关界和一般大筛界到上述形状的有限不等式。具体的 (A)、乘法大筛的接线和渐近代入仍是纸面论证。

## 6. 同时只留四个方向上的中间频带

以下为另一条纸面归约，直接作用于 §4 的 $E(M^-)$。一次性保留同一个四变量函数，不在四次变换之间取绝对值。对 $i$ 作二进分段 $X\le i<2X$。令 $Y=R/X,\ U=XW/R,\ J=W/X$。有 $l\asymp X,\ j,k\asymp Y$，$U\gg N^{0.02125},\ J\gg N^{0.37125}$。给定 $i$ 后 $l$ 的允许长度为 $O(U)$，给定两行后两列各自是长度 $O(J)$ 的区间。反过来，给定一列后另一列的允许长度 $O(J)$，给定两列后两行各为长度 $O(U)$ 的区间。四元组个数 $\ll X U J^2=Y J U^2=W^3/R$。此处不要求四个乘积互异。

令固定 $0<\epsilon<0.005$，取

$$
Y_i=Y_l=U N^{-\epsilon},\quad Y_j=Y_k=J N^{-\epsilon},\quad
P_i=P_l=N^{3\epsilon}\max(U,D^2/J),\quad P_j=P_k=N^{3\epsilon}\max(J,D^2/U).
$$

取实偶光滑函数 $\psi$ 在 $[-1,1]$ 上为 1，支于 $[-2,2]$。用 $\mathcal P_{t,v}$ 表示只沿变量 $v$ 与 $p_t(n)=t^{-1}\widehat\psi(n/t)$ 作离散卷积。Poisson 求和给其乘子 $\psi(t\langle\theta_v\rangle)$，其中 $\langle\theta\rangle$ 为离最近整数的带符号差。核质量为 1，绝对质量 $O(1)$，第一绝对矩 $O(t)$，远离 $t$ 尺度后快于任意幂衰减。

置 $\mathcal F(i,l,j,k)=F_S(ij)F_S(ik)F_S(lj)F_S(lk)$，将四个乘积的窗口限制、行列范围、二进分段、权 $ijkl$ 全留在外面。在各块中用

$$
\mathcal F_{\rm mid}=
\prod_{v\in\{i,l,j,k\}}(\mathcal P_{Y_v,v}-\mathcal P_{P_v,v})\,\mathcal F
$$

替代 $\mathcal F$。在整段加权和上误差 $\ll RW^3 N^{-\epsilon+o(1)}$。这里 $F_S$ 按同余延拓，四变量函数具有共同有限周期，即使这个周期很大。所有保留的 Fourier 项在四个变量上同时满足

$$
1/P_v<\|\theta_v\|<2/Y_v.
$$

### 6.1 短距离平滑

先仅对四个方向施加 $\mathcal P_{Y_v,v}$。在外部权和指示函数上做反向平移。沿任意一条轴，固定其他变量时支集为一段，权的总变差 $\ll R^2$。沿行轴投影留下 $O(YJU)$ 个三元组，沿列轴留下 $O(XUJ)$ 个。逐轴望远镜相减，得加权绝对差 $\ll R W^3\sum_v Y_v/L_v$，其中行的 $L_v=U$，列的 $L_v=J$。在 $|n_v|\le L_v N^{-\epsilon/2}$ 的平移范围，所有实际乘积只改变 $o(W)$，又 $R\le 3N/4$，故 $|F_S|\ll N^{o(1)}$。尾部用 $|F_S|\le D$ 和快速衰减。

### 6.2 任何一个方向上长距离平滑都足够

展开差乘积，考虑含至少一个 $\mathcal P_{P_v,v}$ 的项。暂时改用 $F^\circ(n)=F_S(n)1_{n\ne N}$，限制所有平移绝对值 $\le N^3$，尾部可忽略。此时所有角的绝对值 $\ll N^{o(1)}$，因为 $1\le|N-n|\le N^{O(1)}$ 时约数估计仍适用。

若长平移在 $i$，记 $P=P_i$。固定其他三个平移和原来的 $i,l$。在长度 $\lceil P\rceil$ 的任意整数段和长度 $O(J)$ 的任意整数段上，矩阵 $B_{r,s}=F^\circ(rs)$ 有

$$
\|B\|_{\rm op}\ll N^{o(1)} \frac{\sqrt{(P+D^2)(J+D^2)}}{D}.
$$

确实，未挖去 $N$ 的矩阵由 §5.1 的本原乘法特征展开为两侧特征矩阵与中间对角阵的积。对角元模至多 $N^{o(1)}/D$，两侧用乘法大筛。挖去 $rs=N$ 的改动为部分置换乘常数，算子范数至多 $D$，已被上界吸收。

两个列支集各为区间，将 $i$ 平移按长度 $\lceil P\rceil$ 分段。第 $m$ 段的权对角阵范数 $\ll_A (1+|m|)^{-A}/P$。取两侧矩阵分别对应两列，可以直接估计加权乘积 $B_1^\top\operatorname{diag}(p_P)B_2$ 的算子范数。另两角和列权（除以 $O(Y)$ 后）各是平方范数 $\ll JN^{o(1)}$ 的向量。故相对平凡 $J^2$ 的节省因子为

$$
N^{o(1)}\frac{(P+D^2)(J+D^2)}{PJD^2}
=N^{o(1)}(D^{-2}+P^{-1}+J^{-1}+D^2/(PJ))\ll N^{-3\epsilon+o(1)}.
$$

对 $i,l$ 和其他平移按绝对质量求和即可。长平移在列时用 $U$ 代替 $J$，同理成立。

### 6.3 恢复恰好乘到 N 的角

不能用普通约数界处理 $N-rs=0$。把四个角看成两行两列之间的四条边。固定外部四元组，按平移后恰为 $N$ 的非空边集 $E_0$ 分类。两端都是短平移的边无法命中，超出 §6.1 平移范围的尾部已可忽略。任意命中边 $vw$ 至少有一端为长平移，故两端核的尺度 $t_vt_w\ge D^2 N^{2\epsilon}$。每个涉入变量的平移后值只能取 $N$ 的正负因子，选择数为 $N^{o(1)}$。固定这些值以后，核权至多 $\ll\prod_{v\in V(E_0)}t_v^{-1}$。每个顶点至多关联两条边，所以

$$
D^{|E_0|}\prod_{v\in V(E_0)}t_v^{-1}\le
\prod_{vw\in E_0}\frac{D}{\sqrt{t_v t_w}}\le N^{-\epsilon |E_0|}.
$$

未涉入变量按绝对质量求和。因此恢复这些角也只损允许的误差。上述论证没有使用四次低频投影的独立性。

### 6.4 还剩多宽

在最困难的 $D\asymp N^{0.49999}$ 情况，频带宽度比由 $D^2/(UJ)=D^2R/W^2$ 控制，另有 $N^{4\epsilon}$ 和常数。原点最低长度时的指数为 $0.18298$，最远移动窗口为 $0.25748$。频带依然很宽。这是当前方法的缺口量级，不能解释为已达到的 Chen 窗口指数。

## 7. 两列一起完成，越过部分模数上的大筛界线

这是独立于 §5–6 的纸面估计，处理的是**任意双线性权**，不是只删少数 Fourier 模式。利用两次 Cauchy 中不同的共享指标，第一次保留一个共同的模数因子，第二次先把两列化到同一个剩余类，再分别作 Fourier 完成。与 [0.915 预印本](https://hexagonmath.org/pdf/2612.01170v1) 的关系是分解模数、色散、共因子和局部相位的处理。此处不给其定理增加任何适用范围。下文给出独立推导，仍需同行复核。

### 7.1 命题

以下字母均为本节局部记号。设 $m,n$ 分属两个正整数区间，长度分别为 $M,L$，大小为 $N^{O(1)}$。长、短边皆可作为 $m$。只需将 $m$ 区间向两端各扩张固定小比例后，仍无乘积等于 $N$。在实际窗口里 $R\le3N/4$，可以满足此条件。把模数写成 $xy$，$x\asymp X,y\asymp Y$，$xy$ 平方自由、与 $N$ 互素。设 $D=XY$，$|\alpha_m|,|\beta_n|,|\lambda_{xy}|\le1$，这里 $\lambda_{xy}$ 允许依赖有序对。考虑

$$
T=\sum_{m,n}\alpha_m\beta_n\sum_{x,y}\lambda_{xy} M_{xy}(mn).
$$

设存在固定 $\rho>0$ 使

$$
Y\ge N^\rho,\quad X\le N^{-\rho}\min(M,L),\qquad
\frac{(XY^2/M)^2(1+XY^2/L)^2}{\sqrt X\,Y^2}\le N^{-\rho}.\tag{B}
$$

则 $T\ll ML N^{-\delta}$，其中 $\delta>0$ 只需依赖于这些固定余量和固定的多项式增长上界。可以为每个模数单独指定一种分解，其他位置设零。因而用不着证明所有模数有同一条切分规则。原有真实系数可以在完成分解后原样保留。

### 7.2 一次色散

用 $M_{xy}=M_xM_y$ 和精确展开

$$
M_x(mn)=\sum_{tc=x}\frac{\mu(t)}{\varphi(t)}
 1_{(mn,t)=1}1_{mn\equiv N\bmod c}.
$$

按 $t$ 分组，将单位条件分别并入 $\alpha,\beta$。令 $P=X/t$，当 $P$ 为常数量级时所有区间长度和计数按常数调整。$\sum_{t\ll X}1/\varphi(t)\le N^{o(1)}$，所以需对所有 $t$ 一致。固定 $t$ 的和先按 $(c,m)$ 用 Cauchy。记 $\psi_m$ 为覆盖原 $m$ 区间的光滑非负上界，支于稍扩张的区间，在 $M$ 尺度各阶导数有界。只需证明

$$
\sum_{c\asymp P,m}\psi_m\left|
 \sum_{n:\ mn\equiv N\bmod c}\beta_n\sum_y\lambda_{tc,y}M_y(mn)\right|^2
 \ll ML^2 P^{-1}N^{-\delta_1}.
$$

其中 $\delta_1>0$。在展开内平方后写 $n'=n+ck$，$|k|\ll L/P$。对角 $k=0$ 用 $\sum_y |M_y(mn)|\le N^{o(1)}$，贡献 $\ll ML N^{o(1)}$。这一步对每个 $c,m$ 只有 $O(L/P)$ 个允许的 $n$。

令 $G=N^\eta$，其中 $\eta$ 远小于 $\rho$。对 $g=(y_1,y_2)\ge G$ 的部分仍可先取绝对值。固定 $c,m,n,y_1$ 并枚举 $g\mid y_1$。第二个模数的绝对值和至多 $N^{o(1)}(g,N-mn')/g$，这是把 $g$ 上的掩码单列后对其余因子用约数界。若 $(g,mc)>1$，在 $c$ 与 $y_1$ 互素时原掩码为零。否则对 $k$ 用同余计数得

$$
\sum_{|k|\ll L/P}\frac{(g,N-mn-mck)}{g}
\ll N^{o(1)}\left(\frac{L}{Pg}+1\right).
$$

这部分相对代价 $\ll N^{o(1)}(G^{-1}+P/L)$。对角与大公因子都达到了要求。

### 7.3 第一维 Poisson 和第二次 Cauchy

留下 $g<G$，写 $y_1=ga,y_2=gb$。在 $m$ 上作 Poisson，周期 $q=cgab$。对每个整数频率 $h$，权为 $M/q$ 乘一个快速衰减的 Fourier 因子和一个平移相位，均与 $n,n'$ 无关。令 $H_t=PY^2/M$，保留 $|h|\ll N^\eta H_t$，尾部任意省幂。只要 $\eta<\rho$，$a,b>1$。由中心化，$h=0$ 或 $(h,ab)>1$ 时局部和为零。因而保留的频率数 $\ll N^\eta H_t$，即使 $H_t$ 很小也无需把它替换为 1。

完整局部和使用未归一化的离散 Fourier 变换。$c$ 上为 $1_{(n,c)=1} e_c(-hN\overline{gab}\,\overline n)$（随 Fourier 约定可同时换号）。在 $p\mid a$ 上为
$$
1_{p\nmid n}\big(e_p(-hN\overline{q/p}\,\overline n)+1/(p-1)\big),
$$
在 $p\mid b$ 上用 $n'$。在 $p\mid g$ 上是依赖 $n,n'$ 模 $p$ 的函数，绝对值 $O(1)$，由对两个局部掩码的乘积按同一个 $m\bmod p$ 求和得到。把这些局部和的积记作 $K_{c;\,y_1,y_2,h}(n,n')$。

提取 $M/P$ 后，每项权 $\ll N^{\eta+o(1)}/Y^2$。在 $c,n,n'$ 上消去有界的 $\beta_n\overline{\beta_{n'}}$，对满足 $n\equiv n'\bmod c$ 的指标用第二次 Cauchy。这些指标总数 $O(L^2)$。因而只需把下式估为 $O(N^{-\delta_2})$，$\delta_2>0$：

$$
\frac1{L^2}\sum_{c\asymp P}
\sum_{n\equiv n'\bmod c}\psi_n\psi_{n'}
\left|Y^{-2}\sum_{y_1,y_2,h}w_{c;y_1,y_2,h}K_{c;\,y_1,y_2,h}(n,n')\right|^2.
$$

这里 $|w|\ll N^{\eta+o(1)}$，且与 $n,n'$ 无关。$\psi_n,\psi_{n'}$ 是 $L$ 尺度的光滑非负上包。此时可以补回 $n=n'$，因为被加项为非负实数。这一步的顺序是双变量完成所必需的。

### 7.4 二维完成与坏素数的代价

展开后第二份参数记作 $y_3,y_4,h',g'$，$g'=(y_3,y_4)$。设 $A=\operatorname{lcm}(y_1,y_3),\ B=\operatorname{lcm}(y_2,y_4)$，定义

$$
z=h g y_3y_4-h'g' y_1y_2,\qquad
r_p=\#\{j:p\mid y_j\},\qquad T_*=\prod_{r_p\ge2}p^{r_p/2}.
$$

先取 $z\ne0$。连同条件 $n\equiv n'\bmod c$ 一起在模 $cA,cB$ 上完成。两维平滑的 Fourier 权绝对和因子为 $O((1+cA/L)(1+cB/L))$，以下局部完全和均按全部剩余类数归一化。

* $p\mid c$ 时只有 $p$ 个相等的剩余类。两个扭曲合并为一个线性项，逆元相位在 $p\nmid z$ 时非零。由 [Kloosterman 的 Weil 界](https://msp.org/ant/2014/8-9/ant-v8-n9-p.pdf#page=72) 得 $O(p^{-3/2}\sqrt{(p,z)})$。
* $r_p=1$ 时该素数只在一列出现，第一份或第二份中相应的 $h$ 或 $h'$ 是该素数的单位。逆元部分给 $O(p^{-1/2})$，常数部分至多 $1/p$。
* $r_p\ge2$ 时仅用常数上界。相对于四个 $y_i$ 各收平方根节省的基准，正好损 $p^{r_p/2}$。只有两份模数非互素时才须付这个代价。

因而除以预期的 $L^2/c$ 后，和的上界为

$$
N^{o(1)} T_* \sqrt{(c,z)}
      \frac{(1+P Y^2/L)^2}{\sqrt P\,Y^2}.
$$

这里的 $z$ 与 $c$ 无关，故对每个非零 $z$ 有 $\sum_{c\asymp P}\sqrt{(c,z)}\ll PN^{o(1)}$。对 $T_*$，将每个共享素数按恰好出现的位置集合 $I\subseteq\{1,2,3,4\}$ 分组，积为 $t_I$。固定这些互素的积后，可取四元组至多 $O(Y^4)\prod_I t_I^{-|I|}$。乘回 $\prod_I t_I^{|I|/2}$，余下的 11 个和最坏是调和和。故 $\sum T_*\ll Y^4N^{o(1)}$。这一计数无须任何独立性假设。

若 $z=0$，则 $h/(gab)=h'/(g'a'b')$。约分时分母只会丢失 $g$ 的因子，因为 $(h,ab)=1$。固定第一份，第二份未约分的分母只能是最简分母的至多 $G$ 倍。再给定 $g'\le G$ 就确定了 $y_3y_4$ 和 $h'$，剩余选择数为 $N^{o(1)}$。对这批项直接用平凡和界。综上 §7.3 的归一化二次矩至多

$$
N^{O(\eta)+o(1)}\left(
 H_t^2\frac{(1+P Y^2/L)^2}{\sqrt P\,Y^2}+\frac{H_t}{Y^2}
 \right).
$$

这里 $O(\eta)$ 来自两次 $w$、两次频率截断以及两个 $G$，例如可用 $8\eta$。两项随 $P$ 单调递增，故取 $P\asymp X$ 即可。第二项为 $P/M$。由 (B)，先选 $0<\eta<\rho/100$，再令 $N$ 充分大，得到正的幂次节省。两次开方及对 $t$ 求和保留某个正节省。这就结束纸面证明。

### 7.5 实际作用和边界

写 $a\le b$ 为两边长度的底 $N$ 对数，$d=\log_N D,\ y=\log_N Y$。在 $2d\ge a+b$ 时，(B) 等价于下列不等式均有固定正余量：

$$
0<y<d,\qquad d-a<y<\frac{4(a+b)-7d}{5}.
$$

实数开区间非空等价于 $12d<9a+4b$。这最后一步绝不保证一个整数模数真的有这样大小的因子。另有 $a>2b/3$ 才可能越过 $2d=a+b$。在平衡块上，原点 $a=b=0.4085$ 时可到 $d<10621/24000=0.44254166\ldots$，最远移动窗口 $a=b=0.37125$ 时可到 $d<1287/3200=0.4021875$。

最直接的例子是 §1 的反例族。取 $x=pc$，$y$ 因子取素数 $b$，对应指数 $0.37,0.055$。模数指数 $0.425$。在原点最短长度，$a+b=0.817$，只要较短边指数有正余量地大于 $0.37$，就有 $7(0.425)+5(0.055)=3.25<3.268$，所以这族模数在该范围内对任意有界双线性权均可处理。这给出一个真实的例子，说明局部估计失败可以和整带抵消并存。

相反，试取三素因子指数 $0.231,0.089,0.089$，总指数 $0.409$，则平衡原点要求 $y<0.081$，没有这样的非平凡因子。其最大标记和下一素因子的测试为 $0.231+3(0.089)=0.498<0.49999$。这说明不能仅凭这个 Rosser 测试消去此类障碍。也没有论证每一对合法 $X,Y$ 都包含这样的模数。

将双线性估计用于 §4 时，固定另外一行和一列，只在剩下一个角展开满足 (B) 的模数，其他三角的值是两侧有界权及一个常数，代价 $N^{o(1)}$。以 $U,J$ 为长度上界。双曲边界可将一边分成 $O(N^\xi)$ 片，每片取公共的另一边区间，丢弃的角域相对面积 $O(N^{-\xi})$。取 $\xi$ 远小于双线性节省，短区间支持可以补零。若对满足 (B) 和不满足 (B) 的模数作分拆，按四个位置望远镜替换即可。此结论仅适用于条件有余量的尺度。

已通过 Lean 的 [Window](../lean/ShortIntervalChenAsterWindow.lean) 证明了代价随 $P$ 下降、指数条件等价、实数可分解范围、两个有理端点和上述两个例子的指数计算。这里没有把两次 Poisson 或数论双线性估计称为已形式化。

### 7.6 两段真实标记模数必有可用因子

令 $w(z)=\log z/\log N$，$d\mid q$，项目半水平系数 $\operatorname{coefficient}(N,q)\ne0$。如 $p\mid d$ 是素数且 $w(p)\ge0.31$，则 $w(p)\le 1/3$，任意其他素因子 $r\mid d$ 都有 $w(p)+3w(r)\le0.49999$。这是由实际 cappedProduct 的截断直接保证的。以下结论对每个符合条件的整数都成立。

| 平衡块两边的指数 | $w(d)$ | $w(p)$ 下限 | 保证存在 $y\mid d$ 的范围 $w(y)$ |
|---|---|---|---|
| $0.4085$ | $[0.40849,0.425]$ | $0.31$ | $[0.018,0.058]$ |
| $0.37125$ | $[0.37124,0.382]$ | $0.325$ | $[0.015,0.0585]$ |

例如第一行，去掉 $p$ 后的剩余指数至多 $0.115$。若有超过 $0.058$ 的素因子，只可能有一个，去掉它后剩下的指数至少 $0.40849-1/3-(0.49999-1/3)/3>0.018$，且小于 $0.058$。若全部不超过 $0.058$，选出任意达到下限的单因子，或依次积小因子直到首次越过下限。第二行由 $w(r)\le(0.49999-0.325)/3<0.0585$ 更直接。各行最不利端点的 $7w(d)+5w(y)$ 分别不超过 $3.265,2.9665$，严格小于 $3.268,2.97$。这给 (B) 留有固定幂次余量。按 $x,y$ 分二进层只损对数。

实际支持与因子条件已在 Marker（项目模块 `AsterMarker`）、[Peel](../lean/ShortIntervalChenAsterPeel.lean)、[Families](../lean/ShortIntervalChenAsterFamilies.lean)、Actual（项目模块 `AsterActual`）编译通过。入口为 ChenAster.Peel.actual_near、actual_far。结合 §7 的纸面推导可以处理这两类平衡块。以上区间不是所有原点或移动情形的完整模数区间。

### 7.7 精确分离乘积截断

§7.5 的小片损失也可避免。先把整块按固定小比例粗分到只要与真实窗口相交，稍扩张仍不会出现 $mn=N$ 的盒子中。$1\le m,n\le N$ 时，$mn\le R$ 等价于 $n-\lfloor R/m\rfloor\in[-N,0]$。将区间指示函数在模 $2N+1$ 上作 Fourier 展开，无回绕混淆，归一化系数的绝对和由几何级数界为 $O(\log N)$。每项精确分为只依赖 $m$ 和只依赖 $n$ 的两个单位相位。再对左端相减即可。因此在固定一个矩形的另一行和另一列后，即便剩下的角有双曲线窗口，这一步也只损对数。

## 8. 把两边的截断都提高到立方根

此节是已在 Lean 接回 FrozenTarget 的另一条归约。保留 §1 的实际全网格，取

$$
Z=\lfloor L^{1/3}\rfloor,\qquad
\mathcal B(f,g)=\sum_{\substack{i,j>Z\\L<ij\le R}} f(i)g(j) F_S(ij).
$$

沿用 [NovaVaughan](../lean/ShortIntervalChenNovaVaughan.lean) 中的算术卷积，$\alpha=\mu_{\le Z}*\Lambda_{\le Z}$，$\beta=\mu_{>Z}*1$。新检验只需对每组实际支集证明

$$
|\mathcal B(\beta,\Lambda)-\mathcal B(\alpha,1)|\le\operatorname{signalFloor}(N,H)/2.
$$

这两个和的符号均保留。因为 $\alpha(i)=0$ 当 $i>Z^2$，第二个和天然只到 $Z^2$。Vaughan 恒等式中原本要按单变量计费的 $\alpha*1$ 只保留 $i\le Z$，其余 $Z<i\le Z^2$ 上，$ij>L\ge Z^3$ 强制 $j>Z$，于是可移入第二个双线性和。对每个模数的单变量代价由 $2\ell Z^2\tau(d)$ 降为 $2\ell Z\tau(d)$。对应代价总和能被目标窗口吸收，因为 $D\le N^{0.49999}$，原点 $Z\le H^{1/3}$，移动时 $Z\le N^{1/3}$。最后按原来处理素数幂的定理用 $\Lambda$ 代替目标素数权。

已编译 Cube（项目模块 `AsterCube`）、Rebalance（项目模块 `AsterRebalance`）、CubeCriterion（项目模块 `AsterCubeCriterion`）。其中 rebalance_error 给有限常数，central_error 对全部窗口给实际张量误差，central_sufficient 给条件蕴涵。未证明上述两个和之差的目标估计。

当按 §6 的相对宽度 $W/R$ 切分时，两边的有效长度至少是常数倍 $W/R^{2/3}$。故原点短边最低指数为 $0.817/3=0.272333\ldots$，移动最坏为 $0.87125-2/3=0.2045833\ldots$。这里说的是用于补零估计的尺度，实有支持可以更短。这完全避免了把原来 $V=N^{0.15+o(1)}$ 的所有小行都当作必须处理的双线性块。§2、§4 和本节是不同的充分条件，不把新的 $Z$ 偷换到旧的费用假设中。

## 9. 差分时出现重合极点的判据

在素域上从 $\delta_0$ 开始，非零位移 $u$ 对留数向量施加 $f(x+u)-f(x)$。第 $r$ 步后支集至多 $2^r$。如果 $p>2^r$，前一步的非零向量不可能是非零常数。又因 $u$ 生成素域的加法群，差分不可能恒为零。故差分后的逆元相位至少保有一个真正的简单极点，即使一些位移的子集和相同。固定 $r$ 后，较小素数只带来常数损失。[Pole](../lean/ShortIntervalChenAsterPole.lean) 中的 small_support、constant_of_period、survives 已经 Lean 核验。这是对极点系数的有限域结论，Weil 界及区间完成另需解析输入。
