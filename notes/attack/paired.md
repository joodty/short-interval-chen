# 一个共享约数，两套拆法与两档例外数

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，均待独立复核

[原题与失败标准](../pulse/Solo.md) · [筛系数](projection.md) · [两目标长窗口](distinct.md) · [双侧分箱](twins.md) · [同目标协方差](variance.md) · [复算](paired_check.py)

## 1. 结论的性质

在 $[X,2X]$ 内数**不同的偶数**。对每个偶数，只要能挑出一个失败窗口就计一次。记 $Z=\log X$。这里 $H$ 表示原题的长度参数，$I=(l,R_{\rm end}]$ 是实际计数的中间一段，$|I|\asymp H$。记 $H_0=X^h$ 为所选长度档的尺度，$H\asymp H_0$。分档时可从规定下限开始倍增，最后一档截到 $X$，允许上端有常数倍。

**所用前提。** 原题的失败沿用 [Solo](../pulse/Solo.md) 的 $10^{-4}$ 标准和该稿给出的 $-.0047$ 归约，$F_N$ 及原系数见 [projection 第 1 节](projection.md)。失败蕴含
$$
 \left|\sum_{m\in I}u(m)F_N(m)\right|\ge c H_0/Z,\qquad
 u(m)=1_{m\ {\rm prime},\,m\le 2X}\log m\quad(m\ge1),                \tag{1}
$$
其中 $c>0$ 固定，在其余整数上设 $u=0$。在任何一个长度 $O(H_0)$ 的位置盒上 $\sum |u|^2\ll H_0 Z$，见 [distinct 第 7 节](distinct.md)。数量结论也适用于满足该二矩界的同一个输入和阈值 (1)。本文的解析输入另有

* [Spectrum 的 (S7)](../pulse/Spectrum.md) 和 [switch 的 (5)](switch.md) 所用的尖点归一化及 [Pascadi 引理 3.2、命题 3.5](https://doi.org/10.1017/fmp.2026.10025)。
* [translated 的正移位变换](translated.md)、[distinct 的长窗口交叉估计](distinct.md) 及 [variance 的同目标协方差](variance.md)。最后一项只用于改善对数次数。

这些是纸面推导中的依赖，尤其是项目谱估计和失败归约尚未整链验证。按这些前提，得到下表。

|窗口范围|每档每个固定位置盒|合计所有长度和位置|
|---|---:|---:|
|近端 $R_{\rm end}\le H,\ H\ge N^{.817}$|$O(X^{.104} Z^{20})$|$O(X^{.104} Z^{21})$|
|合法位置，$H\ge N^{.87125}$|$O(Z^4)$|$O(X^{.12875} Z^4)$|

近端一档只需一个位置盒。第二行需要按起点付出 $O(1+X/H_0)$，见 [distinct (3)](distinct.md)。两行重叠时可各自使用。总计两行的并集仍为 $O(X^{.12875} Z^4)$。表里没有给出有效起点，也没有排除一个孤立的失败目标。特别地，$.104$ 和 $.12875$ 是**计数指数**，不可替代窗长的 $.817$ 和 $.87125$。

## 2. 为什么一个分母需要两套拆法

近端取 $h\ge .817$，$X^{.40849}\ll v\ll X^{.4945}$。写 $k=\log_X v$，$\log_X$ 均指以 $X$ 为底。按 [twins](twins.md) 在 $v$ 层确定
$$
            v=r_0 a_* b_*=r_0 c_* d_*,
 \qquad r=\log_X r_0,\quad \beta_*=\log_X b_*,\quad \gamma_*=\log_X c_* .
$$
四个带星号的因子只要求各自等式中的两块互素。较大目标用 $a_* b_*$，较小目标用 $c_* d_*$。在选出两个目标前已给每一项指定两套拆法。除了 $O(1/Z)$ 的二进误差，所需条件为
$$
 \begin{aligned}
 r&\le .104,\\
 2k-2r-\beta_*-\gamma_*&\le .817-r-.0001,\\
 \beta_*+\gamma_*+r/4&\le .11275-.0001 .
 \end{aligned}                                                        \tag{2}
$$
若用二进上端记录 $r$，第一行允许 $O(1/Z)$，最终只付常数。关键在于第二行约束两个**外块** $a_*,d_*$ 的积，而第三行控制两个内块。单侧强置 $b_*=1$ 时存在 [nearshift 第 5 节](nearshift.md) 的坏例子。

先在每个线性和里删除原筛分母 $n_{\rm orig}$ 满足 $\omega(n_{\rm orig})>\xi Z/\log Z$ 的项，$\xi>0$ 足够小。对真权由 [nearshift 第 4 节](nearshift.md) 删除费用为 $O(H_0 X^{-\xi/2+o(1)})$。对一般二矩输入，改对被删的场用其一范数乘点值上界 $X^{o(1)}$ 控制二范数的平方，再用一次 Cauchy，仍省固定幂。

按 $v,r_0,b_*,c_*$ 的二进大小分成 $O(Z^4)$ 组，允许再分固定个类别。此时不用秩比较。对每个位置盒、每个选定的目标只留一个见证区间，整体乘一个单位复数令 (1) 的信号同向。记目标数 $J_*$。对各组展开
$$
 K_{r_0}(N-m)=\sum_{f d_0=r_0} \frac{\mu(f)}f 1_{d_0\mid N-m}.
$$
固定 $f$，$d_0\asymp D_0=X^R$，取 $D_0\ge1,\ 0\le R\le r+O(1/Z)$。对这组和这个 $f$，按 $(d_0,m)$ 作 Cauchy。设
$$
 B_{N,d_0}(m)=1_{m\in I_N}1_{d_0\mid N-m}
       \sum_{v\ {\rm in\ group},\ r_0=f d_0}
        A_v K_{v/r_0}((N-m)/d_0).
$$
这里 $A_v$ 留下原来的归属和删除条件。因 $(v/r_0,d_0)=1$，除以 $d_0$ 不改变余核。固定 $f$ 的和（暂不乘 $\mu(f)/f$）的平方受控于
$$
        D_0 H_0 Z\sum_{d_0,m}\left|\sum_N \varepsilon_N B_{N,d_0}(m)\right|^2 . \tag{3}
$$
隐藏常数固定，$|\varepsilon_N|=1$。同一目标时，令 $t=(N-m)/d_0$。绝对值界 $O(Z^2\tau(t))$ 直接来自 $|A_v|\ll Z$ 以及所有平方自由核的绝对值和。固定 $d_0$ 后，$t\asymp X/D_0$，范围长度 $\ll H_0/D_0$，且
$$
                  h-R-\tfrac34(1-R)\ge .041-o(1).
$$
由四约数界（[distinct 第 7 节](distinct.md)），对角在 (3) 的求和符号内总共 $\ll J_* H_0 Z^7$。没有把分离费用乘给对角。

## 3. 两个不同目标和完整零频

固定 $N_1<N_2$。必须有 $d_0\mid N_2-N_1$，只有 $X^{o(1)}$ 种。令
$$
 n=(N_2-m)/d_0,\quad M=(N_2-N_1)/d_0,\quad
 \lambda=1-R,\quad W'=H_0/D_0=X^{h'},\quad h'=h-R.
$$
因此 $1\le M\ll X^\lambda,\ n,n-M\asymp X^\lambda$。对两窗口的交集，下面要证每个 $d_0$ 的交叉和 $\ll W'X^{-\nu}$，其中 $\nu>0$ 固定。

先在两侧分别取 $w_i=(v_i/r_0,M)$。若任一 $w_i>X^{.00001}$，用 [distinct 第 2 节](distinct.md) 的绝对估计，费用
$\ll X^{o(1)}(W'X^{-.00001}+1)$。其余固定 $w_1,w_2$，在两个 $K_{w_i}$ 中分别展开 $l_i\mid w_i$。因为 $l_i\mid M$，只需 $e=[l_1,l_2]\mid n$，$e\le X^{.00002}$。记 $v'_i=v_i/(r_0 w_i)$。其中 $(v'_1 v'_2,M)=1$。此处和下文对 $M$ 的约数只付 $X^{o(1)}$。将交集内缩平滑，过渡长度 $W'X^{-\epsilon}$，点值界给出相应省幂，记测试为 $\psi$。

两剩余核分别展开 $s_i\mid v'_i$。对 $e s_2\mid n,\ n\equiv M\bmod s_1$，有解当且仅当 $(s_1,s_2)=1$。Poisson 的零频必须先拼回整个约数和。每一对 $v'_1,v'_2$ 给
$$
 \frac{\int\psi}{e v'_1v'_2}
 \sum_{\substack{s_i\mid v'_i\\(s_1,s_2)=1}}\mu(v'_1/s_1)\mu(v'_2/s_2)
 =\frac{\int\psi}{e v'_1v'_2}\mu(v'_1)1_{v'_1=v'_2}.                     \tag{4}
$$
只在一侧出现的素数给 $-1+1=0$，两侧都有的给 $1-1-1=-1$。固定 $r_0,w_i$ 可由 $v'_i$ 恢复 $v_i$。因 $v'_i\gg X^{.40849-.104-.00001}$，总费用 $\ll W'X^{-.30+o(1)}$。

## 4. 非零频的分离和平方

把 $s_2$ 投到 $a_*,b_*$ 上，$e$ 归外块，即
$$
 a=e(a_*,s_2),\quad b=(b_*,s_2),\quad c=(c_*,s_1),\quad d=(d_*,s_1).
$$
括号为最大公因子。令 $a\asymp U=X^\alpha,\ b\asymp V=X^\beta,\ c\asymp C=X^\gamma,\ d\asymp P=X^\rho$。记
$$
 \sigma=\rho+\gamma,\quad\Gamma=\beta+\gamma,\quad
 \eta=\alpha+\beta+\sigma-h',\quad J=UVCP/W'.
$$
两份在同一档，故两边可按相同的 $k,r,\beta_*,\gamma_*$ 算指数。投影只会减小各块，唯独 $a$ 可额外增加 $.00002$。由 (2) 有
$$
 \begin{aligned}
  \eta-\Gamma&=\alpha+\rho-h'\le-.00008+o(1),\\
  \Gamma+R/4&\le .11265+o(1),\\
  \sigma&\le k-r+o(1),\qquad 2\sigma-\lambda\le-.011+o(1),\\
  2\eta-\sigma&\le3(k-r)+.00004-2(h-R)+o(1)\le-.15046+o(1).
 \end{aligned}                                                         \tag{5}
$$
即使一块消失也适用。

只对非零频作分离。分别固定两边的 $n_{\rm orig}/v_i$ 以及 $v'_i/s_i$，从原权和核展开各带一个倒数，故均为调和费用。再由 [twins 第 5 节](twins.md)、[nearshift 第 4 节](nearshift.md) 的位置和秩比较，把各侧内外块的权分开。保留原标记信息，$(s_i,M)=1$ 各自分给内外块。原来的平方自由、排序、共享块与分组条件在延拓前均须落实。固定外块 $a$ 时可先除去已知的 $e$，它不进入内块。分离系数总损失 $X^{O(\xi)+o(1)}$ 放在最终省幂项之外。以下 $\ll_*$ 只计 $X^{O(\epsilon)+o(1)}$，最终依次取足够小的 $\epsilon,\xi$。

在 $(ab,cd)=1$ 下，第一遍 Poisson 项为
$$
 \frac1{abcd}\int\psi(t)
   e\left(\frac{j M\overline{ab}}{cd}-\frac{jt}{abcd}\right)dt,\qquad
         0<|j|\ll_* J,\qquad e(z)=\exp(2\pi iz).
$$
这里的 $e(z)$ 与整数 $e$ 由自变量区分。频率截到整个二进盒的共同上端，多余尾项用分部积分。先对内块染色，只留 $b$ 的素因子全红、$c$ 的全蓝，乘 $2^{\omega(b)+\omega(c)}$ 再取期望。因 $(b,c)=1$，逐项恢复。取同一个积分变量 $t$，对 $(a,d)$ 作 Cauchy，减去零频后的和除以 $W'$，其绝对值的平方受下式对 $t$ 的上确界控制，
$$
 \frac1{UPV^2 C^2}\sum_{a,d}f_1(a/U)g_1(d/P)
  \left|\sum_{\substack{b,c,j\\(ab,cd)=1}}
      \lambda_{b,c}e\left(\frac{j M\overline{ab}}{cd}-\frac{jt}{abcd}\right)\right|^2.          \tag{6}
$$
$f_1,g_1$ 是光滑非负上包，$\lambda_{b,c}\ll_*1$ 含 $VC/(bc)$，支于 $(bc,M)=1$。外块系数与其自身支撑均已消去。对 $d$ 不再要求 $(d,M)=1$。

按 [switch 第 2.3 节](switch.md)，取内块两份，写
$$
 \begin{gathered}
 g_b=(b_1,b_2)\asymp G_b,\quad g_c=(c_1,c_2)\asymp G_c,\quad
 r_b=[b_1,b_2],\quad q_c=[c_1,c_2],\quad \mathfrak q=r_b q_c,\\
 k'=j_1(r_b/b_1)(q_c/c_1)-j_2(r_b/b_2)(q_c/c_2),\qquad
 K=JVC/(G_bG_c).
 \end{gathered}
$$
有 $(r_b,q_c)=(M,\mathfrak q)=1$。内块四元组数 $\ll V^2 C^2/(G_bG_c)$。因 $j_1,j_2$ 的两个乘数互素，$|k'|\ll_*K$，重数 $B_0\ll_*1+JG_bG_c/(VC)\ll_*G_bG_c$。$k'=0$ 的重数无首项 $1$，给 (6) 的费用 $\ll_* J/(VC)$。

对 $k'\ne0$，保留 $(d,r_b)=1$，在 $a$ 上完成后，含 $1/U$ 的一列为
$$
 \sum_{j'\in\mathbb Z}\frac{S(M k'\overline{r_b},j';d q_c)}{d q_c}
  \int f_1(y)e\left(-\frac{t k'/(r_b U y)+j' U y}{d q_c}\right)dy .         \tag{7}
$$
采用 $S(A,B;q)=\sum_{z\bmod q}^{*}e((A\bar z+Bz)/q)$。$j'=0$ 用 Ramanujan 和、$\sum_{d\asymp P}(d,Mk')\ll_*P$ 及
$(q_c,k')\le g_c(c_1/g_c,j_1)(c_2/g_c,j_2)$。两非零频率的公因子和 $\ll_* G_c J^2$，按四元组数及 $q_c\asymp C^2/G_c$，费用 $\ll_* J^2/(PC)$。两条轴由 (5) 解决。

## 5. 小实相位与大实相位

设 $|k'|\asymp K'\ll_* K,\ |j'|\asymp L''\ll_* X^{1-h}Pq_c/U$，均非零。后一截断由 (7) 的分部积分得到，用到
$K\asymp UP\mathfrak q/W'$。置
$$
                  T=\frac{4\pi\sqrt{tK'L''}}{P q_c\sqrt{r_b}}
                  \ll_* X^{1-h}.
$$
注意 $t\asymp X^\lambda$ 而 $M$ 可能只有 $1$。

若 $T\le X^{.001}$，用 [distinct 第 5 节](distinct.md) 的 Weil 估计及公因子平均。固定 $k'$ 后，在 $j'$ 上求和 $(Mk',j')^{1/2}$ 时，合计 $\ll_* L''$，由 $Mk'\ne0$ 即得。四元组数吸收重数后，(6) 的费用为
$$
 \ll_* \frac{K'L''}{\sqrt{Pq_c}}
 \ll_* X^{.002-\lambda}(Pq_c)^{3/2}r_b .
$$
指数至多 $.002-1+R+1.5(k-r)+2\Gamma\le-.03095+o(1)$，这里用 $Pq_c\ll X^{\sigma+\gamma}$。

若 $T>X^{.001}$，由 (7) 的实相位驻相要求，两项可比且同号，否则任意省幂。取
$$
      Y=\sqrt{M/t}\,T,\qquad \beta_{\rm ph}=\sqrt{t/M}.
$$
因 $t-M\asymp X^\lambda$，有 $\beta_{\rm ph}\ge1+c_1$ 且 $c_1>0$ 固定。在 (7) 中驻点为 $y_0^2=t|k'|/(r_b U^2|j'|)$，几何侧自变量 $z=4\pi\sqrt{M|k'j'|}/(d q_c\sqrt{r_b})$ 给出
$d/P=\sqrt{(|k'|/K')(|j'|/L'')}/(z/Y)$。归一化后 $d$ 只通过这个自变量进入。于是 [translated (7)、(10)](translated.md) 给谱长 $\ll_*T$ 及变换费用 $\ll_*T^{-3/2}$。这里使用大于一的相位系数，实 Maass 谱保留，不能沿用小于一时的截断。按 [switch (5)](switch.md)，层是 $\mathfrak q$，尖点为 $\infty,1/q_c$，指标 $M|k'|,|j'|$，几何侧另有 $\sqrt{r_b}$。应用 (S7)，一个四元组在 $d,k',j'$ 上合计，未乘 (6) 剩余归一化时至多
$$
 \ll_*\sqrt{r_b}\frac{B_0\sqrt{K'L''}}{T^{3/2}}
  \left(T^2+\frac{\sqrt M}{\mathfrak q}\right)^{1/2}
  \left(T^2+\frac{K'L''}{\mathfrak q}\right)^{1/2}.                       \tag{8}
$$
第二根号为 $O(T)$，因为 $K'L''/\mathfrak q\asymp T^2 P^2 q_c/X^\lambda$ 且 $2\sigma<\lambda$。利用
$\sqrt{r_b}\sqrt{K'L''}/T\asymp P\mathfrak q/X^{\lambda/2}$，再乘四元组数与 $1/(PV^2C^2)$，$B_0$ 被吸收。令 $\Delta=\log_X(G_bG_c)$，则 $\mathfrak q\asymp X^{2\Gamma-\Delta}$。用 $M\ll X^\lambda$，关于 $\Delta$ 的两支均单调不增，故指数至多
$$
 \max\{2\Gamma-\lambda/2+1.5(1-h),\
                   \Gamma-\lambda/4+.5(1-h)\}
 \le\max\{-.0002,-.04585\}+o(1).
$$
至此得到第 3 节所需的固定省幂。上述估计针对 (6)，开方后仍有固定余量。先选 $\epsilon$ 以控制平滑和频率截断，再选 $\xi$ 以控制分离。高素因子数与交集边界的删除不乘分离费用。

## 6. 合计近端的目标数

每对不同的目标按 $d_0\mid N_2-N_1$ 求和，吸收约数费用后仍有固定幂节省。由 (3)，固定一组和一个 $f$ 的平方上界为
$$
 \ll J_* D_0 H_0^2 Z^8+J_*^2 H_0^2 X^{-\nu'}
$$
其中 $\nu'>0$。在开方后作三角不等式，$O(Z^4)$ 个组和 $\sum 1/f\ll Z$ 合计花 $O(Z^5)$。由 (1) 和 $D_0\ll X^{.104}$，
$$
 (cJ_*H_0/(2Z))^2\ll Z^{10}
 \left(J_* X^{.104}H_0^2 Z^8+J_*^2 H_0^2 X^{-\nu'}\right).
$$
吸收第二项，每档 $J_*\ll_c X^{.104}Z^{20}$，长度档数 $O(Z)$。这里的 $X^{.104}$ 来自第一次 Cauchy 时允许自由选择 $d_0$。若只剩一个目标，该费用不会随交叉项一同消失。

## 7. 完整筛权的平方均值与长窗对数次数

在长窗口中，可把 [distinct (2)](distinct.md) 的 $Z^{10}$ 换成 $Z^4$。这里要保留 $A_v$ 中对所有原分母的求和。取 [variance (7)](variance.md)。其完整周期主项中的非负和可补上全部 $v$（包括 $1$）。以 $\mathbb E$ 表示各素数命中 $p\mid t$ 的概率独立且等于 $1/p$，有
$$
 \sum_{L<v\le D}|A_v|^2\frac{\varphi(v)}{v^2}
 \le\sum_{v\le D}|A_v|^2\frac{\varphi(v)}{v^2}
 =\mathbb E\left|\sum_{d\mid t} c_d\right|^2 .                         \tag{9}
$$
这是展开 $1_{p\mid t}=K_p(t)+1/p$ 并用独立性。此处取整数的完整周期，命中率为 $1/p$。

令 $q$ 为命中的最小普通素数，即 $q<z,\ q\nmid N$。若没有这样的 $q$，只有空积和标记单项可能出现。若存在，对无标记行及有 $q<z_P$ 的命中标记行，将不含 $q$ 的支撑分母 $d\mid t$ 与 $dq$ 配对。因 $q$ 最小，它排在末位。任何被允许的 $dq$ 删去末位仍被允许，两项符号相反且大小相同。标记的截点 $z_P$ 见[原始系数](../barrier/README.md)。有 $q\ge z_P$ 的行只剩标记自身。未配对的普通部分仅能来自 $dq>D$ 或新前缀不合格，因而
$$
                         D/q^3<d\le D,\qquad P^-(d)>q.
$$
约定 $P^-(1)=+\infty$。每个 $d$ 归属唯一，故没有标记数的额外乘因子。空积和标记单项的绝对和不超过 $1+\sum_{z\le P\le N^{.346}}1_{P\mid t}$，其二阶矩为 $O(1)$，由独立性及该素数段的倒数和有界得到。

把 $q$ 分到不交的 $Y\le q<Y^2$，其中 $Y=2^{2^j},\ j\ge0$。该段未配对部分的绝对值至多
$$
 R_Y(t)=\sum_{\substack{D/Y^6<d\le D\\ P^-(d)\ge Y}}1_{d\mid t}.
$$
对任意 $U>0$ 有
$$
 \sum_{\substack{U/Y^6<a\le U\\P^-(a)\ge Y}}1/a\ll 1.
$$
事实上令 $a$ 再乘任意整数 $1\le b<Y$，所得整数两两不同，都在 $(U/Y^6,UY]$ 内，倒数和至多 $1+7\log Y$，而 $\sum_{b<Y}1/b\ge\log Y$。同理 $g\le D$ 的粗糙数倒数和 $\ll 1+Z/\log Y$。于是按 $g=(d,d')$，
$$
 \mathbb E R_Y^2
 \le\sum_{\substack{g\le D\\P^-(g)\ge Y}}\frac1g
   \left(\sum_{\substack{D/(gY^6)<a\le D/g\\P^-(a)\ge Y}}\frac1a\right)^2
 \ll Z/\log Y
$$
（只计 $Y<z$）。这里偶然出现的非平方自由上包按整数整除的周期均值 $1/[d,d']$ 读取，等价地先限 $d,d'$ 平方自由，算出均值后再扩大正和。不同最小 $q$ 的区段互斥，可先平方再逐段去掉事件限制，$\sum_j1/\log Y$ 收敛。(9) 遂为 $O(Z)$。

故真实系数的自身平方和 $\ll H_0 Z$。代入 [distinct 第 7 节](distinct.md) 即得每个长窗位置盒内 $O(Z^4)$ 的计数。这一步也允许删去任意一部分 **$v$**，因为 (9) 左侧是非负和。若在形成 $A_v$ 之前删去部分原分母 $d$，则需要重新检查配对。上面的改进只用在长窗的对角，异目标估计可在其自身证明里另作截断。

## 8. 尚缺的一步与可复算内容

若 (1) 在一个目标成立，由二矩界和 Cauchy 必有 $\|1_{I_N}F_N\|_2^2\gg H_0/Z^3$。把同一向量精确写成 $J$ 份向量的平均，若任意两份不同向量的内积均 $\ll H_0 X^{-\nu}$，则由展开平方，平均每份的平方范数至少
$$
             J\big(\|1_{I_N}F_N\|_2^2-O(H_0 X^{-\nu})\big)
                 \gg J H_0/Z^3 .
$$
即使能造出这样的分解，只要平均平方范数仍只有 $O(H_0 Z)$，在坏目标上也只能造出 $O(Z^4)$ 份。要靠复制排除孤例，必须另证足够多份确实存在，或找出强于二矩的真实素数输入。

[脚本](paired_check.py) 复算约数展开、完整零频、两侧投影、实相位指数、Rosser 最小命中配对及完整平方和。另见 [twins 脚本](twins_check.py)、[同目标复算](variance_check.py) 和 [长窗复算](distinct_check.py)。均为有限检查，不检验谱公式的适用性、渐近误差的一致性或上游失败判据。
