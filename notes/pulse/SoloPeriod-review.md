# 单目标 Gram 相关的周期主项与短周期剔除

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

**2026 年 12 月 14 日 · 独立复核稿**

本文分两步。第一步用同余密度精确计算完整周期均值。第二步直接在原始、不完整的窗口上作绝对值估计，剔除所有带低分母频率的原始分母对。除 (1)–(2) 依照现有 Lean 定义，其余均为纸面论证。最后留下一条明确的未证估计。

## 1. 定义及支撑

令 $1\le L\le D$ 是整数，$c_q$ 为实系数，$|c_q|\le1$，且在 $(q,N)>1$ 时为零。按 Additive（项目模块 `HourAdditive`） 的卷积和 Project（项目模块 `SoloProject`） 的定义，
$$
 \mathcal P(f)=\operatorname{impact}(L,D,c,f)
 =\sum_{q\le D}\frac{c_q}{q}
       \sum_{\substack{r\mid q\\r>L}}\sum_{d\mid r}\mu(r/d)d f(d). \tag{1}
$$
所有约数均为正整数。对任意整数 $m$ 用同余作自然延拓，定义
$$
 F(m)=\mathcal P(d\mapsto1_{m\equiv N\bmod d})
     =\sum_{L<r\le D} b_r C_r(N-m),\qquad
 b_r=\sum_{\substack{q\le D\\r\mid q}}\frac{c_q}q ,
$$
$$
 C_r(x)=\sum_{d\mid(r,x)}d\mu(r/d)
       =\sum_{a\bmod r}^{*} e(ax/r),\qquad
 |b_r|\le\frac{1+\log D}{r}. \tag{2}
$$
这里 $C_r$ 表示**未归一化**的 Ramanujan 和，$e(t)=\exp(2\pi i t)$。当 $m\le N$ 时与原工程的自然数减法一致。超出这一范围若仍用截断的自然数减法，将得不到周期函数。

Pure（项目模块 `HourPure`） 的两个分支都满足本节系数条件。两个文件 NearSigned（项目模块 `HourNearSigned`） 和 FarSigned（项目模块 `HourFarSigned`） 的第 169 行起均有定理 `coefficient_eq_zero_of_not_coprime`。两处也有绝对值上界 `coefficient_bound`。实际系数还只支撑在平方自由数上，因为基行来自素数连乘的约数，标记行只多乘一个不在该连乘内的素数。故 $b_r$ 也只支撑在与 $N$ 互素的平方自由数上。第三节以下使用这一附加性质。

## 2. 完整周期的精确均值

取不同的正整数 $j,k$，写 $h=|j-k|$。以 $\mathbb E_i$ 表示在 $\operatorname{lcm}(1,\ldots,D)$ 上的平均。令
$$
 T_v(j)=\sum_{u\mid j}\mu(u)\,1_{[u,v]>L}\,b_{[u,v]},\qquad
 [u,v]=\operatorname{lcm}(u,v)
$$
并约定 $b_n=0$ 于 $n>D$。则
$$
 \boxed{\ \mathbb E_i F(ij)F(ik)=
        \sum_{v\le D}C_v(h)T_v(j)T_v(k)\ }. \tag{3}
$$
如果 $v\le L$，并不一定有 $T_v=0$，因为 $u$ 仍可能使 $[u,v]>L$。因此不能简单把求和范围缩到 $v>L$。

证明时只用 $(N,q)=1$ 的支撑。先固定 $d,e$，二者均与 $N$ 互素。若 $ij\equiv N\bmod d,\ ik\equiv N\bmod e$，则 $(j,d)=(k,e)=1$。写 $g=(d,e)$，两个关于 $i$ 的单位类相容当且仅当 $g\mid h$，相容时恰占一条模 $[d,e]$ 的剩余类。因此联合密度恰是
$$
 1_{(j,d)=(k,e)=1}\frac{g\,1_{g\mid h}}{de}.
$$
由 $\sum_{v\mid g} C_v(h)=g1_{g\mid h}$ 和互素指示展开，此式等于
$$
 \sum_v C_v(h)
 \left(\sum_{u\mid j}\mu(u)\frac{1_{[u,v]\mid d}}d\right)
 \left(\sum_{w\mid k}\mu(w)\frac{1_{[w,v]\mid e}}e\right).
$$
对于 $f_a(d)=1_{a\mid d}/d$，
$$
 \sum_{d\mid r}\mu(r/d)d f_a(d)=1_{r=a},\qquad
 \mathcal P(f_a)=1_{a>L}b_a .
$$
这是 Möbius 反演。对两列依次用 (1)，即得 (3)，不需要平方自由假设。

由 $|C_v(h)|\le(v,h)$、$|T_v(j)|\le\tau(j)(1+\log D)/\max(L,v)$ 得
$$
 \boxed{\ \left|\mathbb E_i F(ij)F(ik)\right|
 \le\frac{3(1+\log D)^2}{L}\tau(j)\tau(k)\tau(h)\ }. \tag{4}
$$
事实上 $v\le L$ 处按 $a\mid h$ 且 $a\mid v$ 展开最大公约数，和至多 $\tau(h)/L$。$v>L$ 时用
$$
 \sum_{v>L,\ a\mid v}v^{-2}\le 2/(aL)
$$
再求 $a$ 得 $2\tau(h)/L$。$|C_v(h)|\le(v,h)$ 可在素数幂上直接验算。$j=k$ 时 $h=0$，这一衰减不再成立。


## 3. 在不完整窗口中剔除公因子

设 $I$ 为任意连续整数段，含 $M$ 个整数。下文假定 $j,k,D\le N^{O(1)}$，对于所有 $i\in I$，
$$
 0<|N-ij|,\ |N-ik|\le N^{O(1)}
$$
且两者均非零。原题窗口满足更强的 $N/4\le N-ij,N-ik\le N$。以下 $N^{o(1)}$ 仅来自固定个数的约数函数和对数。对两列分母 $r,s>L$ 限定在 $b_rb_s\ne0$ 的支撑上。写
$$
 a=(r,j),\quad b=(s,k),\quad R=r/a,\quad S=s/b,\quad g=(R,S).
$$
这里 $a,b$ 不带下标，和 (2) 的 $b_r$ 区分。因平方自由且与 $N$ 互素，
$$
 C_r(N-ij)=\mu(a)C_R(N-ij),\qquad
 C_s(N-ik)=\mu(b)C_S(N-ik).
$$
$R,S$ 分别与 $j,k$ 互素。定义
$$
 T_{r,s}(i)=b_r b_s C_r(N-ij)C_s(N-ik).
$$

**公因子尾界。** 固定 $a\mid j,\ b\mid k$。对任意实数 $G>0$，
$$
 \sum_{i\in I}\sum_{\substack{r,s\ \text{有上述指定 }a,b\\(R,S)\ge G}}
 |T_{r,s}(i)|
 \ \ll\ \frac{N^{o(1)}}{ab}
       \left(\frac M{\max(1,G)}+1\right). \tag{5}
$$
这个估计在实际窗口内成立，无需与完整周期比较。

证明中记 $x=N-ij,\ y=N-ik,\ G_0=\max(1,G)$。对于每个 $i$，从 (2) 得
$$
 \sum_{R,S:\ (R,S)\ge G}|T_{r,s}(i)|
 \le\frac{(1+\log D)^2}{ab}
 \sum_{d\mid |x|,\ e\mid |y|}de
 \sum_{\substack{w\ge G_0\\(w,N)=1}}
 \sum_{\substack{R\le D\\[d,w]\mid R}}\frac1R
 \sum_{\substack{S\le D\\[e,w]\mid S}}\frac1S .
$$
这里取 $w=(R,S)$ 必覆盖一次，其余放大均在绝对值以后。两重调和和后，$de/([d,w][e,w])=(d,w)(e,w)/w^2$。将两次最大公约数展开为约数和，各 $d,e$ 的剩余贡献至多固定对数次幂乘
$$
 \sum_{\substack{u\mid d,\ v\mid e\\(uv,N)=1}}
 uv\sum_{\substack{w\ge G_0\\[u,v]\mid w}}\frac1{w^2}
 \ \le\
 2\sum_{\substack{u\mid d,\ v\mid e\\(uv,N)=1}}
 \frac{(u,v)}{\max(G_0,[u,v])}.
$$
为使这个估计对每个 $i$ 都有用，不能把最后的分子以 $N^{o(1)}$ 代替。写 $l=(u,v)$，则 $l\mid x,y$ 且 $(l,N)=1$。由 $ij\equiv ik\equiv N\bmod l$ 知 $i,j,k$ 都是模 $l$ 单位，$l\mid h$。所以每个 $i$ 的总和至多
$$
 \frac{N^{o(1)}}{ab}
 \sum_{\substack{l\mid h\\ (l,Nj)=1\\ij\equiv N\bmod l}}
 \frac{l}{\max(G_0,l)} .
$$
这里四个约数指标的可能数至多 $N^{o(1)}$，已在非零的 $x,y$ 上逐点吸收。每个 $l$ 的剩余类在 $I$ 内至多 $M/l+1$ 个，$\tau(h)=N^{o(1)}$，得到 (5)。

## 4. 两种分母截断

实际相乘的两个核以
$$
 P_{r,s}=[R,S]=rs/(abg)
$$
为共同周期。对任意 $B>0$，令 $\mathcal U_B$ 为 $P_{r,s}\le B$ 的所有对。因为 $rs>L^2$，这些对满足 $abg>L^2/B$。在 (5) 取 $G=L^2/(abB)$，再枚举 $a\mid j,b\mid k$，得
$$
 \sum_{i\in I}\sum_{(r,s)\in\mathcal U_B}|T_{r,s}(i)|
 \ll N^{o(1)}\big(MB/L^2+1\big). \tag{6}
$$

还有更强的频率剔除。将 $C_R(x)C_S(y)$ 依 (2) 展成指数和，任一频率在符号之外为
$$
 \frac{j u}{R}+\frac{k v}{S},\qquad
 (u,R)=(v,S)=1 .
$$
只有同时整除 $R,S$ 的素数才可能在相加后约掉。故约分分母为 $P_{r,s}$ 的约数，且至少
$$
 \frac{P_{r,s}}g=\frac{rs}{abg^2}.
$$
取包含所有可能出现约分分母 $\le B$ 频率的集合
$$
 \mathcal V_B=\{(r,s):abg^2>L^2/B\}.
$$
它可以多包含一些对。用 (5) 取 $G=L/\sqrt{abB}$，并利用 $(ab)^{-1/2}\le1$，得
$$
 \boxed{\
 \sum_{i\in I}\sum_{(r,s)\in\mathcal V_B}|T_{r,s}(i)|
 \ll N^{o(1)}(M\sqrt B/L+1).\ } \tag{7}
$$
这里删掉的是整对分母，各自的 Ramanujan 和先合成函数再取绝对值。不能把 (7) 解释为把每对分母内部的每个单频系数都取绝对值后仍有相同上界。

在平方自由支撑上，(3) 还有一个直接检验。$R\ne S$ 时两列的本原频率集合不相交，完整周期均值为零。$R=S$ 时均值恰为 $\mu(a)\mu(b)C_R(h)$，因为 $Nj^{-1}-Nk^{-1}\bmod R$ 与 $h$ 有相同的最大公约数。把 $b_r b_s$ 乘回并求和得到相同的均值。可见若 $B\ge1$，所有完整周期主项已被 (7) 所删的对覆盖。


## 5. 代入真实的 Gram 窗口

用 Ridge（项目模块 `SoloRidge`） 的约定，记目标窗口端点为 $L_0,R_0$，宽 $W\asymp H$，且 $R_0\le3N/4$。这里 $L$ 仍专指分母截断。共同的 $i$ 区间 $I_{j,k}$ 还须满足
$$
 i>\lfloor L_0^{1/3}\rfloor,\quad
 L_0<ij,ik\le R_0.
$$
若非空，则 $\max(j,k)\ll R_0^{2/3}$ 且 $j\asymp k$。写
$$
 U=H/\max(j,k),\qquad X=R_0/\max(j,k),\qquad
 |I_{j,k}|\ll U,\quad i\le X,\quad U\gg N^{0.817-2/3}.
$$
未截断的相关为 $jk\sum_{i\in I_{j,k}}i F(ij)F(ik)$。按实际 Pure（项目模块 `HourPure`） 的两档，$L\gg N^{0.37124}$，$D\le N^{0.498}$。取 $B=N^{0.7}$。由 (7) 可得一致地
$$
 jk\sum_{i\in I_{j,k}}i
 \sum_{\mathcal V_B}|T_{r,s}(i)|
 \ \ll\ N^{o(1)}R_0
      \left(HN^{-0.02124}+R_0^{2/3}\right)
 \ll H R_0 N^{-0.02124+o(1)}. \tag{8}
$$
因此大于 $\kappa H R_0/(\log N)^9$ 的非对角相关不能由这些项单独造成。剩余每个频率的约分分母都大于 $N^{0.7}$，而 $i$ 区间只有 $O(N^{2/3})$ 个点。只使用完整周期主项，在这个问题上无法直接控制剩余部分。

## 6. 剩余项可写成短频率的双逆元和

进一步固定任意充分小的 $\delta>0$。由 (5) 再删去 $abg>N^\delta$ 的对，代价 $\ll H R_0 N^{-\delta+o(1)}$。在 $I_{j,k}$ 内将 $(i/X)1_{I_{j,k}}$ 在两端宽 $U N^{-\delta}$ 内平滑为 $w(i)$，$w$ 支撑于区间内，$l$ 阶导数为 $O_l((N^\delta/U)^l)$。若区间更短可取零权。逐点有
$$
 \sum_{r,s}|T_{r,s}(i)|\le N^{o(1)}
$$
因为 $\sum_r|b_r C_r(x)|\le(1+\log D)^2\tau(|x|)$。因此用 $Xw(i)$ 代替 $i$ 的误差亦为 $\ll H R_0 N^{-\delta+o(1)}$，此处取 $\delta<0.01$。这一处理只对合好的 Ramanujan 和成立。

写 $R=g u,\ S=g v$，则 $g,u,v$ 两两互素。$N-ij$ 与 $N-ik$ 仍记为 $x,y$，并定义
$$
 K_g(i)=C_g(N-ij)C_g(N-ik),\qquad
 \gamma_g(l)=g^{-1}\sum_{i\bmod g} K_g(i)e(-il/g).
$$
$\gamma_1=1$。因 $j,k$ 都是模 $g$ 的单位，展开后每个第一频率至多对应一个第二频率，故 $|\gamma_g(l)|\le g$。令 $t_0$ 为模 $uv$ 下满足
$$
jt_0\equiv N\bmod u,\qquad kt_0\equiv N\bmod v
$$
的唯一类。于是
$$
 C_r(x)C_s(y)=\mu(a)\mu(b) K_g(i)C_{uv}(i-t_0).
$$
取 $\widehat w(\xi)=\int_{\mathbb R}w(t)e(-\xi t)\,dt$。先在 $g,uv$ 上分开 Fourier 展开，再在 $i$ 上用 Poisson 求和，得到精确恒等式
$$
\begin{aligned}
 \sum_i w(i) C_r(N-ij)C_s(N-ik)
 ={}&\mu(a)\mu(b)
 \sum_{\substack{m\in\mathbb Z\\(m,uv)=1}}
 \gamma_g(m\overline{uv})
 \widehat w\!\left(-\frac{m}{guv}\right)\\
 &\hspace{15mm}\cdot
 e_u\!\left(-mN\,\overline{g j v}\right)
 e_v\!\left(-mN\,\overline{g k u}\right).
\end{aligned} \tag{9}
$$
横线表示在所在模数下取逆，$e_d(t)=e(t/d)$，模一相位取 1。具体地，展开两项的频率分别为 $l/g$ 和 $h/(uv)$，$(h,uv)=1$。合频满足 $m\equiv l uv+h g\bmod guv$，故 $l\equiv m\overline{uv}\bmod g$，$h\equiv m\bar g\bmod uv$。剩余的 $e_{uv}(-h t_0)$ 正好化成两个逆元项。未出现第二份依赖 $m$ 的算术系数。

对保留的分母对有 $uv=rs/(abg^2)\ge B$，所以 $m=0$ 不出现。分部积分给
$$
 |\widehat w(\xi)|\ll_J U(1+|\xi|U N^{-\delta})^{-J}.
$$
因此可把 (9) 截到
$$
 0<|m|\le \frac{guv}{U} N^{2\delta},\qquad (m,uv)=1 \tag{10}
$$
且任意省幂，$J$ 按需要增大。所有分母、固定系数、标签数及长度均为 $N$ 的有界次幂。这里先剔除整对，再作短频率截断，两次处理顺序不可交换。

**尚未证明的步骤。** 需控制 (9)–(10) 乘 $b_rb_s$ 的有符号合计。一个足够的单对结论是该合计为 $o(U/(\log N)^9)$，一致于所需 $j\ne k$。按 Spray（项目模块 `SoloSpray`），若每个 $j$ 只让至多 $N^{1/5}$ 个 $k$ 例外（含 $k=j$），也能用于排除指定的直筛失败。本文证明了完整周期主项、原窗口中整批分母对的剔除，以及其余部分的短频率公式。还没有证明两个逆元相位的总消去。


## 7. 只用支撑条件不能排除一个异常大行

以下检验的是从真实筛权**任意选取子集、仍沿用原符号**的放宽问题，不改变或反驳原题的固定系数。它说明对一行而言，直接扩大至任意子集会丢掉决定性信息。第 8 节验证已有更强的密度条件能排除这里的放宽构造。

令 $X$ 趋大，$X\le N\le2X$ 取偶数，$A=0,\ H=\lceil(2X)^{0.817}\rceil$，故 $L_0=\lfloor H/4\rfloor,\ R_0=\lfloor H/2\rfloor$。采用实际近端截断 $L=\lfloor N^{0.40849}\rfloor,\ D=\lfloor N^{0.4945}\rfloor$。取
$$
 J=\lfloor X^{0.544}\rfloor,\quad K=\lfloor X^{0.201}\rfloor,\quad
 \mathcal T=\{J,J+1,\dots,J+K\},\qquad Y=H/J\asymp X^{0.273}.
$$
考虑 $j=J$ 和 $k\in\mathcal T\setminus\{J\}$。对每个 $k$，共同 $i$ 窗口 $I_{J,k}$ 均包含 $[0.30Y,0.40Y]$ 的整数，且均包含在 $[0.2Y,0.6Y]$ 内。因 $0.273>0.817/3$，前一段确在立方根截断以上。

取九个降序的指数中心
$$
 (0.094,0.093,0.091,0.071,0.068,0.025,0.024,0.009,0.008).
$$
各向两边放宽 $0.00005$，从每一层各选一个满足 $\log_X p$ 在该层的素数，乘积组成 $\mathcal Q$。则
$$
 X^{0.48255}<q<X^{0.48345},\qquad
 \sum_{q\in\mathcal Q}\frac1q\longrightarrow c_*>0 .
$$
第二条由 Mertens 公式逐层相乘。全部素数都低于近端筛限 $N^{0.095+o(1)}$。在第 $2,4,6,8$ 处，Rosser 测试的左侧指数 $\sum_{j<i}t_j+3t_i$ 按各层中心计算为 $0.373,0.491,0.492,0.493$，增加端点宽度后仍严格小于 $0.4945$。所以 $(q,N)=1$ 时是真实近端下筛的一项，符号为 $-1$。参见近端参数（项目模块 `HourNearLower`）及符号定义（项目模块 `HourNearSigned`）。

对每个 $N$，从 $\mathcal Q$ 中只保留满足以下两条的模数。

1. $(q,N)=1$。
2. 对某个 $t\in\mathcal T$ 和某个整数 $i'\in[0.2Y,0.6Y]$ 有 $q\mid N-i't$。

将所得集合记为 $\mathcal S_N$，取 $c_q=-1_{\mathcal S_N}(q)$。这是一整行统一的、随 $N$ 选定的系数。因每个非零 $N-i't$ 只有 $X^{o(1)}$ 个约数，
$$
 |\mathcal S_N|\le X^{0.474+o(1)},\qquad
 \sum_{q\in\mathcal S_N}1/q\le X^{-0.00855+o(1)}. \tag{11}
$$

### 7.1 低层投影校正很小

对实际的 $m=it$，$t\in\mathcal T$，$i\in[0.2Y,0.6Y]$，有
$$
 F(m)=-A_N(m)+E_N(m),\quad
 A_N(m)=\sum_{\substack{q\in\mathcal Q\\(q,N)=1}}1_{q\mid N-m},\quad
 E_N(m)=\sum_{q\in\mathcal S_N}\frac1q
                  \sum_{\substack{r\mid q\\r\le L}}C_r(N-m).
$$
所有命中 $m$ 的模数已经被选中，故第一项用全体 $\mathcal Q$ 即可。按 (2) 展开，令 $\mathbb E_N$ 表示上述偶数的均值。统一于 $m$ 有
$$
 \mathbb E_N |E_N(m)|\ll
 X^{o(1)}\sum_{m'}\sum_{q\in\mathcal Q}\frac1{q^2}
          \sum_{\substack{d\mid q,\ d\le(2X)^{0.40849}\\d\mid m-m'}}d .
$$
这里 $m'=i't'$ 遍历选取用的有序对。因为 $q$ 为奇数，$q\mid N-m'$ 的比例 $\ll1/q$，加上 $d\mid N-m$ 就要求 $d\mid m-m'$。每个 $d$ 至多来自 $\tau(q)$ 个 $r$。而
$$
 \sum_{\substack{q>X^{0.48255}\\d\mid q}}\frac1{q^2}
 \ll 1/(dX^{0.48255}).
$$
$m'\ne m$ 时符合条件的 $d$ 数量为 $X^{o(1)}$。$m'=m$ 的表示数至多 $\tau(m)$，此时对 $d$ 直接用 $(2X)^{0.40849}$。合计
$$
 \mathbb E_N |E_N(m)|\ll X^{-0.00855+o(1)} .
$$
$A_N,E_N,F$ 的逐点上界都为 $X^{o(1)}$，由约数界和 (2) 后的调和和即得。于是乘积中含 $E_N$ 的部分也有一致的均值幂节省。

### 7.2 大量同一行的双命中

固定 $i\in I_{J,k}$。仅取互素的 $q,q'\in\mathcal Q$，分别与 $iJ,ik$ 互素。所有这些限制使倒数乘积和只损 $o(1)$。每个 $iJ,ik$ 在九层范围中只有常数个素因子，排除一枚素数损失 $O(X^{-0.00795})$。共同素因子损失由各层倒数平方和控制。对每个所选的 $q,q'$，两个命中在偶数中占一条模 $qq'$ 的类，比例
$$
 \frac1{qq'}+O(X^{-1})=\frac{1+o(1)}{qq'}
$$
一致成立，因为 $qq'\le X^{0.96690}$。命中时 $(N,qq')=1$ 自动成立。故 $\mathbb E_N A_N(iJ)A_N(ik)\ge c_*^2-o(1)$。由上节，
$$
 \mathbb E_N\left[J k\sum_{i\in I_{J,k}}iF(iJ)F(ik)\right]\gg H R_0 .
$$
对 $k$ 合计再选一个 $N$，可使这一行的总和 $\gg K H R_0$。

这里每个命中数 $A_N$ 甚至有固定常数上界。九层素因子全大于 $X^{0.00795}$，$N-m$ 只有有界个这样的素因子。取
$$
 P_N(k)=Jk\sum_{i\in I_{J,k}}i A_N(iJ)A_N(ik).
$$
则 $P_N(k)\ll HR_0$，同时 $\mathbb E_N\sum_k|P_N(k)-\operatorname{corr}_N(J,k)|=o(KHR_0)$。可取同一个 $N$ 使 $\sum_k(P_N(k)-2|P_N(k)-\operatorname{corr}_N(J,k)|)\gg KHR_0$。由于每项有固定的 $O(HR_0)$ 上界，至少有 $\gg K$ 个不同 $k$ 满足
$$
 \operatorname{corr}_N(J,k)\gg H R_0 .
$$
特别是超过 $N^{1/5}$ 个。该构造只说明对实际系数任意取子集后，Spray（项目模块 `SoloSpray`） 中那种单行规模不再矛盾。


## 8. 加权密度确实排除上述构造

Dense 的 density（项目模块 `SoloDense`） 是比单行伙伴数更强的必要条件。对每个固定 $\epsilon>0$，足够大的失败目标必须满足
$$
 \sum_{\kappa HR_0/(\log N)^9<\operatorname{corr}(j,k)}
       \frac1{jk}>\frac H{R_0}N^{-\epsilon}.
$$
下面估计**整张相关图**的总成本，包含所有行，不限第 7 节刻意选取的那些行。

定义 $\mathcal B=\sum_{r>L}|b_r|$，$\mathcal A=\sum_{q>L}|c_q|/q$。有 $\mathcal B\le N^{o(1)}\mathcal A$。在真实窗口中
$$
 \sum_{L_0<n\le R_0}|F(n)|\le
 \sum_{r>L}|b_r|\sum_{d\mid r}d(W/d+1)
 \ll H N^{o(1)}\mathcal B ,
$$
这里 $D\ll H$。记 $G_{ij}=1_{L_0<ij\le R_0}F(ij)$，按第 5 节的立方根阈值限制 $i,j$。由点值界及 $i\ll R_0^{2/3}=o(H)$ 可知 $\sum_j|G_{ij}|\ll(H/i)N^{o(1)}$。从而
$$
\begin{aligned}
 \sum_{j,k}\frac{|\operatorname{corr}(j,k)|}{jk}
 &\le\sum_i i\left(\sum_j|G_{ij}|\right)^2\\
 &\ll H N^{o(1)}\sum_{L_0<n\le R_0}\tau(n)|F(n)|
 \ll H^2 N^{o(1)}\mathcal B .
\end{aligned}
$$
除以相关阈值，所有强相关边的总成本至多
$$
 \frac H{R_0} N^{o(1)}\mathcal B
 \le \frac H{R_0} N^{o(1)}\mathcal A.
$$
由 (11)，第 7 节的构造在整张图上至少节省 $N^{0.00855-o(1)}$ 的因子，因而不能满足密度条件。这个估计也适用于两行不同系数的交叉相关，只需一边有小的 $\mathcal B$，另一边有逐点上界。所以在寻找强相关密度来源时，凡是倒模数总权节省固定幂的系数块都可以去掉。尚不能据此去掉实际的全部稠密系数。
