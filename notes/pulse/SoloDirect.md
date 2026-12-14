# 短区间 Chen 型下界的带符号直筛估计

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

**2026 年 12 月 14 日 · 本地独立复核稿**

## 摘要

审查对象是 [分档稿第 5.1 节](HourPairs-cross.md) 的 $0.1174$ 路线。本文完整写出其中的直筛部分，并给出一份独立于旧脚本的有理数证书。直筛本身给出 $X^{0.117}$ 乘固定对数幂的例外数上界。合并成 $0.1174$ 还需要反射端对三素数项的分布定理。下文不预设这条定理成立。

有两个简化。低层与高层统一用加法核，低层只需对分离的有理频率使用一个初等均方界。高层对角用四重约数函数在短区间内的平均值，所有 $X^{o(1)}$ 损失都移到严格省幂的非对角。主项直接用同一对 Rosser 权的模型和，不向逐模数绝对误差作未经证明的推广。

这是纸面解析推导，未作整体 Lean 形式化，亦未经过期刊审稿或 Jenkins 核验。即使全篇成立，也仍允许孤立例外。

## 1. 主张、范围与依赖

设 $N$ 为充分大的偶数，$A,H$ 为非负整数，令
$$
 h_0=0.817,\quad 2A\le N,\quad A+H\le N,\quad H\ge N^{h_0},
 \qquad AN^{h_0}\le H^2. \tag{1}
$$
取
$$
 I=(A+\lfloor H/4\rfloor,A+\lfloor H/2\rfloor],\quad
 W=\lfloor H/2\rfloor-\lfloor H/4\rfloor,\quad
 E_q=\sum_{\substack{p\in I\\p\equiv N\bmod q}}\log p-\frac W{\varphi(q)} .
$$
本文 $p$ 保留给素数。令
$$
 \alpha=19/200,\quad \beta=181/600,\quad D=0.477,\quad
 d_0=0.467,\quad z=N^\alpha.
$$
字母 $D,d_0$ 均指指数。筛素数要求不整除 $2N$。令 $\lambda_j^\pm(y,z)$ 为 Rosser 权，常数项为一。其余支撑为可用筛素数的无平方因子乘积 $j=p_1\dots p_v$，$z>p_1>\dots>p_v$，并要求
$$p_1\dots p_{i-1} p_i^3 < y\tag{2}$$
对上筛的所有奇数位置、下筛的所有偶数位置成立。支撑上取 $\mu(j)$，其他处取零。这里及下文的 $\ell$ 标记也为不整除 $2N$ 的素数。

**直筛误差命题。** 对固定 $B\ge 1$，定义例外为存在某个满足 (1) 的窗口使下列两式至少有一式失败的目标
$$
\begin{aligned}
 \left|\sum_q\lambda_q^-(N^D,z) E_q\right|&\le H/(\log N)^B,\\
 \left|\sum_{z\le\ell\le N^\beta}\sum_j
       \lambda_j^+(N^D/\ell,z) E_{\ell j}\right|&\le H/(\log N)^B .
\end{aligned}\tag{3}
$$
则小于 $X$ 的例外目标数为
$$
 O_B\left(X^{0.117}(1+\log X)^{2B+30}\right). \tag{4}
$$
每行先合计再取绝对值。第二行不能据此为每个标记选择独立相位。$j$ 的因子严格小于 $z$，所以 $q=\ell j$ 有唯一的大标记。两行的支撑上 $q\le N^D$，证明见第 4 节。

记 $i(m)$ 为 $[z,N^\beta]$ 中整除 $m$ 的不同素数个数，定义
$$
 \mathfrak S(N)=
 \prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
 \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},\qquad
 \mathcal B=\mathfrak S(N)W/\log N .
$$
**直筛得分推论。** 对 (3) 取 $B=2$，例外集外的目标和全部允许窗口满足
$$
 \sum_{\substack{p\in I,\ N-p\ \text{平方自由}\\
                  \text{所有素因子}\,\ge z}}
       (\log p)\big(1-i(N-p)/2\big)
 \ \ge\ 3.42794\,\mathcal B. \tag{5}
$$
这一步仍包含三素因子的正贡献。第 9 节说明反射端还需要什么。

主要外部输入如下。第一项用于 (3) 的低层，第二项用于 (3) 的高层，第三项仅用于 (5)。

* [Timofeev, *Distribution in the mean of arithmetic functions in short intervals in progressions*, p.1](https://www.mathnet.ru/links/164b73265c2e7026fd1d2b989908670d/im1297_eng.pdf#page=1) 的短区间平均定理。原文使用 von Mangoldt 权，并在起点和长度上取最大值。[Koukoulopoulos, *Primes in short arithmetic progressions*, p.1, (1.1)](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=1) 也列出了素数对数权版本。
* [Eichenauer-Herrmann 与 Niederreiter，第 270 页引理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6736.pdf#page=2) 的有限域有理函数完全和界。这一次只需两个不同简单极点并允许线性加法扭曲。
* [Iwaniec, *Rosser's sieve*, §§3、4、9](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=) 与 [Kumchev、Tolev, *An invitation to additive prime number theory*, (4.15)–(4.20)](https://www.prime.sdu.edu.cn/__local/3/07/0F/32C1A34A2B081008AF70E53CBBB_B422122B_9C4B8.pdf#page=33) 给出的维数一筛权及其模型和。具体余项只需在固定紧范围中一致为 $o(1)$。

其余使用 Mertens 公式、初等约数界、Poisson 求和及 Parseval 等标准事实。筛权的选择与 [Aquila 第 4 页](https://hexagonmath.org/pdf/2612.01170v1#page=4) 相同，不使用该预印本关于素数分布的新定理。本文不以 GRH 为前提，也不改变既有 Lean 工程的依赖范围。

## 2. 窗口分组与加法反演

### 2.1 统一尺度

以下先处理 $X\le N<2X$，记 $\mathcal L=1+\log X$，$\tau(n)$ 为正约数个数。给每个例外任选一个失败窗口，再按失败行分开。将 $H$ 按 $T\le H<2T$ 分组，$T$ 依次取 $X^{h_0},2X^{h_0},4X^{h_0},\ldots$，写 $h=\log_X T$。一组之内再按 $A$ 分到长度为 $T$ 的盒中。由于 $A\le H^2/N^{h_0}$ 且 $A\le N/2$，所需盒数至多
$$
 O\left(1+\min(X^{h-h_0},X^{1-h})\right).
$$
同盒窗口均在一个长度 $O(T)$ 的整数区间内。按 $N$ 的长度 $X/32$ 再切一次，仅增常数倍。窗口内
$$p\le A+H/2\le (N+A)/2\le 3N/4.$$
因此把所有选定窗口的凸包向两侧扩张 $T/100$，仍严格位于全部目标的左侧，离每个目标至少 $X/8$。可取一个共同的非负光滑上包 $\psi((n-P)/T)$，在该凸包上至少一，支撑不越过扩张后的上端，$\psi$ 的支撑、各阶导数在缩放坐标下一致有界。比如先扩张 $T/200$ 再与积分一、半宽 $T/200$ 的光滑核卷积。$P$ 为该盒的公共中心，故 $|P-N|\ll X$。

在包含所有窗口的整数段 $J_0$ 上，取长度为 $O(T)$ 的完整循环群。按居中代表元展开每个窗口指示，
$$
 1_{I_N}(n)=\sum_\nu \frac{b_{N,\nu}}{1+|\nu|}e(\nu n/|J_0|),\qquad
 |b_{N,\nu}|\ll1,\quad e(x)=\exp(2\pi i x).
$$
这是等比数列求和，端点均精确。只在 $n\in J_0$ 上使用。对 $\nu$ 取三角不等式后，代价 $O(\mathcal L)$，而在同一项内频率对所有目标相同。不能给每个目标单独取一个最坏频率后再相加。

### 2.2 归一化的加法核

对平方自由正整数 $r$，定义
$$
 C_r(t)=\prod_{p\mid r}(1_{p\mid t}-1/p)
 =\frac1r\sum_{a\bmod r}^{*}e(at/r)
 =\sum_{j\mid r}\frac{\mu(r/j)}{r/j}1_{j\mid t},
 \qquad C_1=1 .
$$
星号表示取可逆剩余类。三个表达式由素模数上的正交和中国剩余定理相等。特别地，
$$
 |C_r(t)|\le(r,t)/r,\qquad
 \sum_{\substack{r\le Z\\r\ {\rm sf}}}|C_r(t)|\le (1+\log Z)\tau(|t|)\quad(t\ne0,\ Z\ge1). \tag{6}
$$
后式是先加总 $j\mid t$ 再加总 $r/j$。令
$$
 U_r(N)=\sum_{p\in I_N}(\log p) C_r(p-N),\qquad
 V_r(N)=U_r(N)-\frac{W_N}{r\varphi(r)} .
$$
对平方自由且与 $N$ 互素的 $q$，
$$
 E_q=\sum_{r\mid q}\frac{V_r(N)}{q/r},
 \qquad V_r(N)=\sum_{j\mid r}\frac{\mu(r/j)}{r/j} E_j. \tag{7}
$$
对主项，每个素数处的差 $1/(p-1)-1/p$ 等于 $1/(p(p-1))$，故小修正不能省略。分母高于 $R_0$ 后，修正的绝对和为
$$
 \ll T\sum_{R_0<r\le (2X)^D}\frac{1}{r\varphi(r)}
 \ll T R_0^{-1}\mathcal L .
$$
后一式由 $n/\varphi(n)=\sum_{d\mid n}\mu^2(d)/\varphi(d)$ 及 $\sum_{d\ge1}1/(d\varphi(d))<\infty$ 得 $\sum_{n\le x}1/\varphi(n)\ll 1+\log x$。收敛可直接用 $n/\varphi(n)\le\tau(n)$。


## 3. 低层只用加法大筛

**局部估计。** 在任一第 2 节的盒中固定 $X^{1/10}\le Q\le (2X)^D$，对任意 $b\ge1$，至多
$$
O_b\big((1+Q^2/T)\mathcal L^{2b+8}\big) \tag{8}
$$
个不同目标会有
$$
 \sum_{\substack{q\le Q,\ q\ {\rm sf}\\(q,N)=1}} |E_q|> T/\mathcal L^b.
$$
此处允许每个目标的窗口不同。

先看 $q\le Q_0=X^{1/10}$。记 $x$ 为窗口下端，$w$ 为窗口长度。这里 $w\asymp T,\ x\gg T,\ x\ll X$。若 $w>x$ 则切成两段。对各段的起点 $x'$、长度 $w'$ 均有
$$
 (x')^{3/5}(\log x')^{2b'+129}\le w'\le x',\qquad
 Q_0\le w'/\big(\sqrt{x'}(\log x')^{b'+64}\big)
$$
对任意固定 $b'$ 最终成立。取 $b'=b+6$，在 [Timofeev 的范围](https://www.mathnet.ru/links/164b73265c2e7026fd1d2b989908670d/im1297_eng.pdf#page=1) 内用 $x=x'$、$y=w'$ 和起点 $x'$。去掉素数幂对这批模数的总费用至多 $O(X^{1/10+1/2}\mathcal L^2)$。故这部分 $|E_q|$ 之和 $\ll_b T/\mathcal L^{b+6}$。这里使用逐模数最大化剩余类的版本，没有对移动窗口取无依据的最大值。

由 (7)，先求和 $q/r$，再在 $r\le Q_0$ 反演并求和 $r/j$，各至多损一个 $\mathcal L$。在 $r>Q_0$ 上扣回主项再求和同样可忽略。因此如有 $M$ 个坏目标，给每个 $(N,r)$ 选择相位后，对 $Q_0<r\le Q$ 中的一个公共二进档 $r\asymp R$ 和一个公共频率 $\nu$，有
$$
 M T/\mathcal L^{b+3}\ll_b
 \left|\sum_{r\asymp R}\frac1r\sum_{a\bmod r}^*
   \left(\sum_{n\in J_0} u_n e(an/r)\right)
   \left(\sum_N z_{N,r}e(-aN/r)\right)\right| . \tag{9}
$$
其中 $u_n=1_{n\text{ 素数}}(\log n)e(\nu n/|J_0|)$，非正整数处取零。$|z_{N,r}|\ll1$ 含相位和 $b_{N,\nu}$，仅在允许的 $(N,r)$ 上非零。这里额外三个对数来自 $q/r$、导出的 $r$ 档和窗口频率。总和先在这同一批 $M$ 个目标上取，才按档和频率取三角不等式。

用 Cauchy，第一因子平方至多
$$
 \sum_{r\asymp R}\sum_{a\bmod r}^*
 \left|\sum_{n\in J_0} u_n e(an/r)\right|^2
 \ll (R^2+T)T\mathcal L^2.
$$
事实上把 $J_0$ 平移到从零开始，不改变模长。所得三角多项式 $P_0$ 的次数为 $O(T)$。把每个既约频率放在长 $1/(8R^2)$ 的互不相交圆弧中心。各中心的 $|P_0|^2$ 不超过弧均值加 $\int_{\rm arc}2|P_0P_0'|$。求和后用 Parseval 和 $\|P_0'\|_2\ll T\|P_0\|_2$ 即得。

第二因子平方为
$$
 \sum_{r\asymp R}\frac1{r^2}\sum_{a\bmod r}^*
   \left|\sum_N z_{N,r}e(-aN/r)\right|^2
 \ll M+\frac{M^2}{R}X^{o(1)}.
$$
对角用 $\sum_{r\asymp R}\varphi(r)/r^2\ll1$。对每个 $N\ne N'$，用 (6) 得
$$
 \sum_{r\asymp R}^{\rm sf}\frac{|C_r(N-N')|}{r}
 \ll \mathcal L\tau(|N-N'|)/R.
$$
这里 $X^{o(1)}$ 只乘非对角。代入 (9) 后，$M^2$ 项相对左边的比例至多
$$
 X^{o(1)}(R^{-1}+R/T)=o(1)
$$
因为 $R\gg X^{1/10}$ 且 $D<h_0$。吸收该项即得 (8)。

当 $h>0.921$，取 $Q=(2X)^D$，(8) 已控制两行 (3)。即使对所有起点，盒数 $O(1+X/T)$ 也仅给出 $X^{0.112}$ 乘对数幂，因为
$$
 (1-h)_++(2D-h)_+\le0.079+0.033=0.112 .
$$
若 $T>X$，两个正部都为零。式 (3) 中 $\log N$ 与 $\mathcal L$ 可直接比较，因为 $N<2X$。以下限于
$$0.817\le h\le0.921,\qquad \rho=2d_0-h=0.934-h.$$
对 $Q=X^{d_0}$ 取 $b=B+3$。低层例外每盒至多 $O_B(X^\rho\mathcal L^{2B+14})$。例外以外，(3) 每行中 $r\le X^{d_0}$ 的部分用 (7) 损两个对数后仍为 $o(T/\mathcal L^B)$。余下 $r>X^{d_0}$ 的 $V_r$ 可换成 $U_r$，成本同样可忽略。

## 4. 从原权支撑得到两组除数

写 $q=sr$，$r>X^{d_0}$。以下按 $r\asymp X^k$ 分档，$d_0\le k\le D$。端点允许固定倍数，即指数有 $O(1/\log X)$ 扰动。取
$$
 \delta=0.021,\qquad u=0.081,\qquad \eta=0.0001 .
$$
若有标记 $\ell$，其一定整除 $r$，因为 $s\le 2^D X^{D-d_0}<z$。记 $\xi_i$ 为 $r$ 中未标记素因子按降序排列的 $\log_X$，$\tau_0=\log_X\ell$，无标记取零。令 $P_i=\tau_0+\sum_{j\le i}\xi_j$。则
$$P_i+\xi_i\le D+O(1/\log X). \tag{10}$$
先对未删去 $s$ 的原始序列检查。受检位置由 (2) 还多一份 $\xi_i$。未受检位置用其前一位的受检条件和 $\xi_i\le \xi_{i-1}$，下筛首位单用 $2\alpha<D$。这也证明原支撑 $q\le N^D$，含空积时直接成立。删去 $s$ 后保留相同素因子的前缀只会缩短。

在未标记序列上由大到小贪心相乘到 $r_0$，每次乘入后不超过 $X^\rho$ 就乘入，否则跳过。因 $d_0-\beta-\rho>\delta$，必有跳过的位置。看最后一个跳过的 $\xi_i$。此前已选的指数和大于 $\rho-\xi_i$，此后全部选中，而由 (10) 后缀总量至少为 $\xi_i-(D-k)+O(1/\log X)$。故对 $r_0\asymp X^\sigma$ 有
$$
 \rho-(D-k)+O(1/\log X)\le\sigma\le\rho+O(1/\log X).
$$
未选的未标记因子仍有足够总量。从中按降序取首次达到 $X^\delta$ 的最短前缀作为 $b$。若首位单独达标，则 $b<z$，否则 $b<X^{2\delta}$。把其余因子包括可能的标记归到 $a$，于是
$$
 r=r_0ab,\qquad X^\delta\le b\ll X^\alpha,\qquad
 a\gg X^{a_*},\qquad a_*=k-\rho-\alpha. \tag{11}
$$
这些选择均唯一。先按 $r,r_0,a,b$ 四个尺度分别作二进分组，其后才能在每组内平方，保证两侧原始尺度可比。

### 4.1 核对完整支撑，避免把必要条件当作充分条件

固定 $N,s,r_0$ 和所有尺度标签。第一侧实际权，包括选择规则，可在 $a,b$ 的二进矩形上精确写成
$$
 w(a,b)=\sum_\nu \gamma_\nu \alpha_\nu(a)\beta_\nu(b),
 \qquad |\alpha_\nu|,|\beta_\nu|\le1,\quad
 \sum_\nu|\gamma_\nu|\ll\mathcal L^{C_1}. \tag{12}
$$
指数 $C_1$ 绝对固定。这里的 $\nu$ 是本节局部标签，不再代表窗口频率。论证如下。

1. 令 $F=sr_0$，从 $a$ 中删去唯一标记得 $a'$，无标记时 $a'=a$。是否具有指定标记只看 $a$。$F,a',b$ 的平方自由性、素数范围、与 $N$ 及固定因子的互素性逐个变量检查。$P^+(a')<P^-(b)$ 保证剩余降序和 $(a,b)=1$，约定 $P^+(1)=1$。$b$ 是否首次达标只需再验 $b\ge X^\delta$ 及 $b/P^-(b)<X^\delta$。
2. 对任一未标记素数 $p\mid r_0a'b$，贪心遇到它时已选乘积必须为 $R(p)=\prod_{v\mid r_0,\ v>p,\ v\ {\rm prime}}v$。检查 $pR(p)\le X^\rho$ 当且仅当 $p\mid r_0$。这是对单个变量的检查，按降序归纳也充分。
3. 按 $P^-(b)$ 在 $F$ 的素因子间的位置和 $b$ 的素因子个数奇偶分组，至多 $O(\mathcal L)$ 组。降序列表到 $P^-(b)$ 为止全是 $b$ 与固定因子，(2) 的全部条件合成一个 $\ell<L(b)$，无标记时置 $\ell=1$。此后剩余每一位置的奇偶由 $a$ 及固定标签决定，前缀都含 $b$，故剩余条件合成 $b<L'(a)$。总层及 $r$ 的二进范围还可能给出 $ab$ 的上下界。Möbius 符号按变量相乘。
4. 以上只有有界个跨变量的整数比较 $u(a)\le v(b)$ 或反向比较。严格实阈值先取相应整数端点，再截到包含全部可能值的 $X^{O(1)}$ 范围。取大于两倍差值界的奇模数，将非正差的指示按照循环群区间作有限 Fourier 展开。其系数绝对和为 $O(\mathcal L)$，各加法相位按两变量分开。相乘即得 (12)。

下文剥去一个固定除数 $g$ 的指定分配时，先在还原后的整数上做以上所有检验。原来分离矩形中的无效点上，权的全部分离项相加为零。因此核可在这些点另行延拓，不能要求每个单项仍有原有的互素支撑。


## 5. 以两个不同目标的交叉项代替素数求和

同盒、同一行、已通过低层检查的 $M$ 个坏目标各选一个单位相位，使其高层之和的模 $\gg M T/\mathcal L^B$。先对这整批目标求和，再展开
$$
 C_{r_0}(n-N)=\sum_{fd=r_0}\frac{\mu(f)}f\,1_{n\equiv N\bmod d},
 \qquad C_r=C_{r_0}C_{ab}.
$$
固定 $s,f$、四个二进标签及一个共同窗口频率。此时 $d\asymp R$，$R\asymp X^\sigma/f$，可令 $R\ge1/2$。外部和的权包括 (7) 中的 $1/s$、本式的 $1/f$ 和窗口 Fourier 的调和权。全部外部标签的绝对总成本为 $O(\mathcal L^7)$。没有按每个 $s,f$ 另设例外集。

去掉外部权后的和记为 $\mathcal A$。对 $(d,n)$ 用 Cauchy，窗内素数对数权乘同一相位的平方和为 $O(T\mathcal L^2)$。然后用光滑上包放宽到整数，
$$
 |\mathcal A|^2\ll R T\mathcal L^2
 \sum_{d\asymp R}\sum_{n\in\mathbb Z}\psi((n-P)/T)
 \left|\sum_{\substack{N\\n\equiv N\bmod d}}
       \sum_{a,b}w_{N,d}(a,b)C_{ab}(n-N)\right|^2 .\tag{13}
$$
窗口指示已经移入 $w$，其其余部分保持原始支撑。这里可以先只在窗口凸包内对 $n$ 作 Cauchy，因为凸包外不需要计算任何窗口。$w$ 与 $n$ 无关，模有绝对常数上界。

### 5.1 对角仅花对数幂

固定 $d,N$，令 $n=N+dt$，$T'=T/d$。支撑上 $|t|\asymp X/d$，$t$ 在长 $O(T')$ 的区间内。因为 $(ab,d)=1$，有 $C_{ab}(n-N)=C_{ab}(t)$。固定 $s,f,d$ 后，同一个 $ab$ 在原支撑中只有一个表示，这是第 4 节唯一选择的用途。故对角的内和模由 (6) 界为 $O(\mathcal L\tau(|t|))$。

逐个素数幂用 $(v+1)^2\le\binom{v+3}3$，得 $\tau^2\le\tau_4$。每个有序四因子分解删去最大因子，剩余乘积 $\ll(X/d)^{3/4}$，最大因子位置至多四种。于是
$$
 \sum_{t\ {\rm on\ support}}\tau(|t|)^2
 \ll\sum_{j\ll(X/d)^{3/4}}\tau_3(j)(T'/j+1)
 \ll T'\mathcal L^3 .
$$
这里 $T'\gg(X/d)^{3/4}$，因为 $h-3/4-\rho/4\ge0.03775$。所以 (13) 双重和中全部对角至多 $O(MT\mathcal L^5)$，对 $d\asymp R$ 使用 $\sum 1/d\ll1$ 即可。

### 5.2 非对角及大公因子

对 $N\ne N'$，须有 $d\mid N'-N$。固定这样的 $d$，令
$$
\Delta=(N'-N)/d\ne0,\qquad n=N+dt,\qquad P'=(P-N)/d .
$$
交叉项化成
$$
 \sum_{t\in\mathbb Z}\psi((t-P')/T')
 \sum_{a,b,c,e} w_{N,d}(a,b)\overline{w_{N',d}(c,e)}
              C_{ab}(t)C_{ce}(t-\Delta). \tag{14}
$$
两种差 $t,t-\Delta$ 在支撑上都不为零。取 $g=(ab,ce)$，$G=X^\eta$。对 $g>G$，提出 $C_g(t)C_g(t-\Delta)$，余下两侧分别按 (6) 取绝对值，合计只损 $X^{o(1)}$。因为 $g\le (2X)^D\ll T'$，用 $(g,t)=\sum_{l\mid g,\ l\mid t}\varphi(l)$，得
$$
 \sum_{t\ {\rm on\ support}}|C_g(t)C_g(t-\Delta)|
 \ll T'X^{o(1)}(g,\Delta)/g^2 .
$$
确实，两个除数 $l,l'$ 要求 $(l,l')\mid \Delta$，同余计数至多 $O(T'/[l,l'])$，权 $\varphi(l)\varphi(l')/[l,l']\le(l,l')$。再用
$$
 \sum_{g>G}\frac{(g,\Delta)}{g^2}
 \le \sum_{l\mid|\Delta|}\frac1l\sum_{v>G/l}\frac1{v^2}
 \ll \tau(|\Delta|)/G ,
$$
得到大公因子项 $\ll T' X^{-\eta+o(1)}$。该式正是 $\Delta\ne0$ 的一个必要用途。

## 6. 小公因子，频率长度与第二次平方

以下固定 $g\le G$，以及 $g$ 在左右两侧各分给两个因子的具体方式。原有四个整数去掉这些部分后，重用字母 $a,b,c,e$ 记余因子。写 $x=ab,\ y=ce,\ L=gxy$。在原支撑上，$g,x,y$ 两两互素。用 $A_1,B_1,C_1',E_1$ 表示去除后的尺度，本节把它们简记为 $\mathsf A,\mathsf B,\mathsf C,\mathsf E$，与起点 $A$、对数精度 $B$ 无关。两侧在剥离前分别处于同一二进档，故
$$
 \mathsf A/\mathsf C,\mathsf C/\mathsf A\ll G,\qquad
 \mathsf A,\mathsf C\gg X^{a_*}/G,\quad
 \mathsf B,\mathsf E\gg X^\delta/G,\quad
 \mathsf B,\mathsf E\ll X^\alpha .
$$
特别是 $x,y>1$。记 $e_q(t)=e(t/q)$，逆元上的横线总是按所在模数解释。

### 6.1 精确完成与截断

完整周期的 Fourier 和为
$$
 \sum_{t\bmod L} C_{gx}(t)C_{gy}(t-\Delta)e_L(-jt)
 =1_{(j,xy)=1}\,e_y(-j\Delta\,\overline{gx})\,G_j(x,y),\tag{15}
$$
$$
 G_j(x,y)=\sum_{v\bmod g} C_g(v)C_g(v-\Delta)e_g(-j\,\overline{xy}\,v).
$$
$g=1$ 时令 $G_j=1$。模 $x,y$ 上分别用加法正交，模 $y$ 时先平移 $\Delta$。模 $g$ 上用 $\sum_{v\bmod g}|C_g(v)|^2=\varphi(g)/g$ 和 Cauchy 得 $|G_j|\le1$。零频确实消失。

约定 $\widehat\psi(\xi)=\int_{\mathbb R}\psi(t)e(-\xi t)\,dt$。将 (14) 中 $t$ 和按 (15) 展开，每项再乘
$$
 \frac{T'}{L}\widehat\psi(-jT'/L)e(jP'/L). \tag{16}
$$
取 $J=\lfloor 16 X^\eta g\mathsf A\mathsf B\mathsf C\mathsf E/T'\rfloor$，统一保留 $0<|j|\le J$。这是对给定小档的截点，与档内具体的 $a,b,c,e$ 无关。被删去部分由 $\widehat\psi$ 的任意固定阶衰减给出任意负幂节省。若 $J=0$，已有 $T'/L\gg X^\eta$，同样成立。全部标签至多多项式量级，故余项不累积成障碍。

每项 $|j|T'/L\ll X^\eta$。另由 $L\ll X^{2(k-\sigma)}/g$、$d\ll X^\sigma$ 得
$$
 L/T'\ll X^{2k-h-\sigma}/g\ll X^\kappa/g,\quad
 \kappa=k+D-h-\rho,\qquad J\ll X^{\kappa+\eta}. \tag{17}
$$
右式用于计数，但控制实相位时必须用前述局部截断。$|P'|/T'\ll X^{1-h}$，因此保留的实相位不可当作缓慢变化的振幅。

### 6.2 固定第二侧，消去第一侧的长因子权

从 (16) 抽出 $T'/(g\mathsf A\mathsf B\mathsf C\mathsf E)$，剩下的分母比值有界。固定 $c,e$，保留该侧的平方自由、互素与筛权条件。在第一侧按 (12) 分离权。逆元要求的 $(a,gce)=(b,gce)=1$ 可逐变量加入。在分离后的矩形上用 (15) 右端定义核的延拓。它只须在原权非零处正确，不主张对矩形中的 $(a,b)>1$ 仍有原始筛和等式。

取一个分离项，在 $a$ 上作 Cauchy 消去其任意系数。把 $a$ 的二进指标用固定非负光滑函数上包，支撑为 $a/\mathsf A$ 的正紧区间。保留 $(a,j)=1$、$(b,j)=1$ 以及 $b,j$ 的整个内和再平方。设 $\mathcal H(c,e)$ 为抽出上述公因子后对 $a,b,j$ 的和除以 $\mathsf A\mathsf B$。对 $|\mathcal H(c,e)|^2$，得到 $\mathsf B^{-2}$ 乘以下指标上的和
$$
 b_1,b_2\asymp\mathsf B,\qquad 0<|j_1|,|j_2|\le J,\qquad
 (b_i,j_i)=1.
$$
每项是下面的归一化和的模，允许总绝对系数为 $X^{o(1)}$ 的线性组合，
$$
 \frac1{\mathsf A}
 \left|\sum_a W_0(a/\mathsf A)\,K_{ge}(a)\,
 1_{(a,c)=1}\,e_c(M_0\bar a)\, e(\xi/a+\gamma a)\right|,\tag{18}
$$
$$
 Z=j_1b_2-j_2b_1,\qquad
 M_0\equiv-\Delta Z\,\overline{g e b_1b_2}\pmod c,\qquad
 \xi=\frac{P'}{gce}\left(\frac{j_1}{b_1}-\frac{j_2}{b_2}\right).
$$
为得到 (18)，将模 $ce$ 的逆元相位拆成模 $c,e$ 两部分，模 $e$ 的部分连同两个 $G_j$ 和相应互素指示构成周期 $ge$ 的函数 $K_{ge}$，模不超过一。所有非法逆元处按零延拓。把 $(a,j_1j_2)=1$ 的指示用 Möbius 反演后，再把 $1_{v\mid a}$ 展成 $v^{-1}\sum_{l\bmod v}e(la/v)$。其总绝对系数至多 $\tau(|j_1j_2|)$，线性扭曲 $\gamma$ 不必小。$W_0$ 含截断和两个光滑振幅，它及一阶导数一致有界，因为 $\widehat\psi(z)$ 与 $z\widehat\psi'(z)$ 有界。实相位则满足
$$
|\xi|/\mathsf A\ll X^{1-h+\eta} .
$$
对 $Z=0$，两个既约分数 $j_i/b_i$ 相等，只剩 $O(\mathsf B J)$ 种，归一化后的平方费用 $\ll X^{o(1)}J/\mathsf B$。以下均为 $Z\ne0$。


## 7. 消去短周期、完成长模数并恢复全部求和

令 $U=\lfloor X^u\rfloor$，$K=K_{ge}$，以 $F_0(a)$ 表示 (18) 内除 $K$ 外的因子。由于 $K$ 周期为 $ge$，
$$
 \sum_a K(a)F_0(a)=\frac1U\sum_a K(a)\sum_{i=1}^U F_0(a+i ge).
$$
$Uge/\mathsf A\ll X^{u+\alpha-a_*+2\eta}=o(1)$，所以移位后的支撑并集长度 $O(\mathsf A)$。用 Cauchy 消去 $K$，展开平方，得 (18) 的平方上界
$$
 \ll \frac1U+\frac{1}{U\mathsf A}\sum_{1\le l<U}|S_l| . \tag{19}
$$
$S_l$ 为 $F_0(a+lge)\overline{F_0(a)}$ 的和。线性扭曲仅给常相位。离散因子为
$$
 1_{(a(a+lge),c)=1}\ e_c\big(M_0(\overline{a+lge}-\bar a)\big).
$$
写 $x=a/\mathsf A,\ w=lge/\mathsf A$。连续权 $V_l(x)$ 为两个光滑振幅的乘积再乘
$$
 e\left(\frac{\xi}{\mathsf A}\left(\frac1{x+w}-\frac1x\right)\right).
$$
在固定正紧支撑内，括号的一阶导数为 $O(w)$。因此
$$
 \|V_l\|_\infty\ll1,\quad \|V_l'\|_\infty\ll F_1=X^{\omega+3\eta},\qquad
 \omega=\max(0,1-h+u+\alpha-a_*).
$$

### 7.1 完全和与连续权

完成到模 $c$。对 $p\mid c$ 且 $p\nmid\Delta Zl$，因为 $(c,ge b_1b_2)=1$，在任一线性加法扭曲下，模 $p$ 局部有理函数形如
$$
 c_1(1/(x+c_2)-1/x)+c_3x,\qquad c_1c_2\ne0 .
$$
它有两个不同简单极点，故不可能是 $Q^p-Q$ 加常数。分子次数至多三，分母次数二，两个不同根。由[第 270 页引理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6736.pdf#page=2)，绝对值不超过 $4\sqrt p$。其余素数直接付 $p$。由于 $c$ 平方自由，CRT 给出一致的完整和上界
$$
 X^{o(1)}\sqrt c\sqrt{(c,\Delta Zl)} . \tag{20}
$$

令 $v=\mathsf A/c$，则 $v,v^{-1}\ll G$。把 $V_l$ 按周期 $1/v$ 周期化，周期函数的第 $n$ 个 Fourier 系数为 $v\widehat V_l(nv)$，同一点至多有 $O(1+v)$ 份重叠。分别对 $V_l,V_l'$ 使用 Parseval，得
$$
 \sum_{n\in\mathbb Z}(1+(nv/F_1)^2)|\widehat V_l(nv)|^2
 \ll (1+v)/v\ll X^\eta.
$$
倒权和 $\ll1+F_1/v\ll X^{\omega+4\eta}$，故
$$
 \sum_n|\widehat V_l(nv)|\ll X^{\omega/2+5\eta/2}.
$$
按同余类 Poisson 求和后，$|S_l|/\mathsf A$ 至多为 (20) 乘最后一个和再除以 $c$。利用 $c\gg X^{a_*-\eta}$，得到
$$
 |S_l|/\mathsf A \ll
 X^{-(a_*-\omega)/2+3\eta+o(1)}
 \sqrt{(c,\Delta Zl)} . \tag{21}
$$

### 7.2 先得到非负上界，再交换尺度指标

对每个合法的 $c,e$ 和每个分离项，(21) 不再含可变系数。现在才可以删掉第一侧的权，将所有 $b_i,j_i$ 扩到共同外框，同时保留 $Z\ne0$。对每个这样的四元组及每个 $l$，有
$$
 \sum_{c\asymp\mathsf C}\sqrt{(c,\Delta Zl)}
 \ll \mathsf C\sum_{m\mid|\Delta Zl|}m^{-1/2}
 \ll \mathsf C X^{o(1)} .
$$
确实每个 $m\le2\mathsf C$ 至多整除 $2\mathsf C/m$ 个 $c$，而 $0<|\Delta Zl|\le X^{O(1)}$。原相位仅在合法的 $c$ 上估计过，放宽到全部 $c$ 的是最后这个非负上界。所有可随 $c,e$ 改变的分离系数与线性扭曲，先按总绝对系数和及一致上界处理。

在 (19) 中先平均再用平方根，继而加总 $O(\mathsf B^2J^2)$ 个非零差频率，除以 $\mathsf B^2$。加回零差项，得到对合法第二侧的估计
$$
 \frac1{\mathsf C\mathsf E}\sum_{c,e}|\mathcal H(c,e)|^2
 \ll X^{o(1)}\left[
 \frac J{\mathsf B}+J^2\left(X^{-u}
 +X^{-(a_*-\omega)/2+3\eta}\right)^{1/2}\right]. \tag{22}
$$
这里明确保留 $J^2$，且 $J$ 为统一局部截点。对第二侧再次用 Cauchy，恢复 (16) 中抽出的 $T'/(g\mathsf A\mathsf B\mathsf C\mathsf E)$。四个长度与归一化相消，剩 $T'/g$ 乘 (22) 的平方根。每个 $g$ 的分配至多 $\tau(g)^2$ 种，故 $\sum_{g\le G}\tau(g)^2/g=X^{o(1)}$ 足够。由 (17) 与 $\mathsf B\gg X^{\delta-\eta}$，再加回大公因子，(14) 除以 $T'$ 的绝对值上界为
$$
 X^{o(1)}\left[
 X^{-\eta}+X^{(\kappa-\delta)/2+\eta}
 +X^{\kappa+\eta-u/4}
 +X^{\kappa+7\eta/4-(a_*-\omega)/8}\right]. \tag{23}
$$

### 7.3 对四个角的检查

固定 $\eta=0.0001$。表中四项为 (23) 的节省，即各指数的相反数。

| $h$ | $k$ | $\rho$ | $\kappa$ | $a_*$ | $\omega$ | 大公因子 | 零差 | 移位对角 | 完成 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .817 | .467 | .117 | .010 | .255 | .104 | .0001 | .0054 | .01015 | .0087 |
| .817 | .477 | .117 | .020 | .265 | .094 | .0001 | .0004 | .00015 | .0012 |
| .921 | .467 | .013 | .010 | .359 | 0 | .0001 | .0054 | .01015 | .0347 |
| .921 | .477 | .013 | .020 | .369 | 0 | .0001 | .0004 | .00015 | .02595 |

前三项仿射，末项为两个仿射函数的最小值。全矩形的最小值由四角控制。其余条件
$$
 \rho>D-d_0,\qquad d_0-\beta-\rho>\delta,\qquad
 2\delta<\alpha,\qquad h-\rho>D,\qquad a_*>u+\alpha+2\eta
$$
均有固定正余量。额外的 $O(1/\log X)$ 扰动不影响结论。

### 7.4 恢复所有例外

每一对不同目标中 $d\mid N'-N$ 至多有 $X^{o(1)}$ 种，$T'=T/d\ll T/R$。取 (23) 里至少 $0.0001$ 的节省，吸收所有次幂小量和固定对数幂。结合 (13) 和第 5.1 节的对角，可对充分大的 $X$ 写成
$$
 |\mathcal A|^2\ll T^2\left(RM\mathcal L^7+M^2X^{-0.00005}\right).
$$
外部各项总权 $O(\mathcal L^7)$ 且 $R\ll X^\rho$，故
$$
 M/\mathcal L^B\ll
 \mathcal L^7\left(X^{\rho/2}\sqrt M\,\mathcal L^{7/2}
                    +M X^{-0.000025}\right).
$$
右端最后一项可吸收。因此 $M\ll_B X^\rho\mathcal L^{2B+21}$。同盒第 3 节的低层例外数更小。起点盒数至多 $O(X^{h-h_0})$，故总幂为
$$
\rho+h-h_0=2d_0-h_0=0.117 .
$$
高度档再付 $O(\mathcal L)$，长窗口部分只需 $0.112$。最后在目标的二进尺度上相加得 (4)，留有几次对数幂余量。全过程只为每个目标挑过一个见证，故结论确实对非例外目标的所有窗口同时成立。


## 8. 接入有符号 Rosser 模型和

这一步专门核对由 (3) 到 (5)，不能把 (3) 当作逐模数绝对剩余项的界。

### 8.1 支撑、模型和与标记

对 $m=N-p$，在 (1) 下 $p>H/4>N^D$，故 $m$ 不可能有小于等于 $N^D$ 同时又整除 $2N$ 的素因子。用 $g(l)=1/(l-1)$ 于可用素数，其他素数置零，并在平方自由数上乘法延拓。其筛积
$$
 V_N(y)=\prod_{l<y,\ l\ {\rm prime}}\big(1-g(l)\big)
$$
满足维数一上界。对 $2\le w\le y$，删掉素数只会减小 $V_N(w)/V_N(y)$。保留所有奇素数时，因
$$1-\frac1{l-1}=(1-1/l)\big(1-(l-1)^{-2}\big),$$
Mertens 公式及绝对收敛的剩余乘积给出该比值至多 $(\log y/\log w)(1+K/\log w)$，$K$ 与 $N$ 无关。当 $y=N^\nu$ 且 $\nu$ 在固定正紧区间内，还得到
$$
 V_N(y)=\frac{2e^{-\gamma}\mathfrak S(N)}{\log y}(1+o(1)).
$$
遗漏的 $l\mid N,\ l\ge y$ 至多有 $1/\nu$ 个，故 $o(1)$ 一致。

对每个整数 $m$，令 $R_z(m)$ 为没有可用素数 $<z$ 整除的指示，有
$$\sum_{j\mid m}\lambda_j^-(N^D,z)\le R_z(m).$$
每个标记 $\ell$ 的筛层为 $y=N^D/\ell$。若 $y<z^3$，上筛首位即要求 $p_1<y^{1/3}$，故 $\lambda_j^+(y,z)=\lambda_j^+(y,z_\ell)$，其中 $z_\ell=\min(z,y^{1/3})$。于是
$$
 1_{\ell\mid m}R_z(m)
 \le 1_{\ell\mid m}\sum_{j\mid m/\ell}\lambda_j^+(y,z_\ell),
$$
右边在 $\ell\nmid m$ 时直接取零。这里先把粗筛范围放小，确为上界。下筛的层不小于筛限平方，换后的上筛层不小于新筛限立方。

[Rosser 模型和界 (4.15)–(4.20)](https://www.prime.sdu.edu.cn/__local/3/07/0F/32C1A34A2B081008AF70E53CBBB_B422122B_9C4B8.pdf#page=33) 给出
$$
 \sum_j\lambda_j^-(y,z)g(j)\ge V_N(z)(f(s)-o(1)),\qquad
 \sum_j\lambda_j^+(y,z)g(j)\le V_N(z)(F(s)+o(1)),
 \quad s=\log y/\log z ,
$$
分别用于上述下筛及换限后的上筛。若采用文献非严格的 $\le y$ 而本文用 $<y$，令模型层为 $\lceil y\rceil-1/2$，所有整数检验完全一致，模型参数仅变动 $o(1)$。上筛可同时把新筛限取为 $\min(z,(\lceil y\rceil-1/2)^{1/3})$，首位允许的整数集合不变。使用原始[严格检验约定](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=)则无须调整。

此处 $sF(s)=2e^\gamma$ 在 $1\le s\le3$ 为常数，所以缩小筛限时
$$
 V_N(z_\ell)F(\log y/\log z_\ell)
  =(1+o(1))\frac{2e^{-\gamma}\mathfrak S(N)}{\alpha\log N}
                F((D-\log_N\ell)/\alpha).
$$
确实 $(D-\beta)/\alpha>1$，所有参数远离零。整个标记项先用 (3) 作为一个总余项，再对每个标记计算模型和。$j$ 与 $\ell$ 互素，所以模型为 $Wg(j)/(\ell-1)$，无素数平方修正。排除整除 $N$ 的大标记只减小模型上界。Mertens 公式给出 $[z,N^\beta]$ 上以 $1/(\ell-1)$ 为权的 $\log_N\ell$ 变量收敛到 $dt/t$，总权有界，连续模型函数的误差一致可加。取 $B=2$，(3) 的总误差为 $o(\mathcal B)$，因为 $\mathfrak S(N)$ 有正的常下界且 $W\ge H/5$。

### 8.2 系数计算

维数一连续模型满足 $f(s)=0$ 于 $1\le s\le2$，$(sf(s))'=F(s-1)$ 于 $s>2$，$(sF(s))'=f(s-1)$ 于 $s>3$。以 $j(v)=\log(v-2)/(v-1)$ 表示，积分后得到
$$
 \frac{sF(s)}{2e^\gamma}=1+\int_3^{\max(3,s)}j(v)\,dv \quad(1\le s\le5),\qquad
 \frac{s f(s)}{2e^\gamma}=\log(s-1)+\int_3^{s-1}j(v)\log\frac{s-1}v\,dv
 \quad(4\le s\le6).
$$
令 $P=(D-\alpha)/\alpha=382/95$。注意 $4<D/\alpha<6,\ P<5,\ D-\beta<3\alpha$。在 $\mathcal B$ 单位下，直筛下界扣掉一半标记后，主系数为
$$
 \frac4D\left(\log P+\int_3^P j(v)\log(P/v)\,dv\right)
 -2\int_\alpha^\beta
   \frac{1+\int_3^{\max(3,(D-t)/\alpha)}j(v)\,dv}{t(D-t)}\,dt .
$$
交换积分时 $3\le v\le P$ 处的 $t$ 上界为 $D-\alpha v$。将 $1/(t(D-t))=(1/t+1/(D-t))/D$ 积分，得
$$
 G(D)=\frac2D\left(\log\frac{P(D-\beta)}{\beta}
  -\int_3^P\frac{\log(v-2)}{v-1}\log\frac{v(P+1-v)}P\,dv\right).
 \tag{24}
$$
粗筛后含平方因子的整数至多 $O(H N^{-\alpha}+\sqrt N)$，得分绝对值至多 $1+1/(2\alpha)$。剔除它们对 $\log p$ 权的损失为 $o(\mathcal B)$。第 10 节给出 $G(0.477)>3.427949948073$，因此对充分大的 $N$ 得 (5)。

## 9. 反射接口与结论边界

对粗筛后平方自由的 $m=N-p$，若 $1-i(m)/2>0$，则标记至多一个。若 $m$ 还有至少四个素因子，则 $m>N^{\alpha+3\beta}=N$，矛盾。故正得分除至多两素因子的真项之外，只剩三素数项。无标记时得分一，只有一个标记时为二分之一。令 $\mathcal T$ 为这两类正得分乘 $\log p$ 后的总和。以 $C$ 表示原题真实计数，因 $N-p\ge N/4>1$，有
$$
 (\log N) C\ge (G(D)-o(1))\mathcal B-\mathcal T .
$$

现在额外假设反射端已经证明，在 (1) 的同一范围内，除 $O_\varepsilon(X^{0.1174+\varepsilon})$ 个目标，以下上界对全部窗口同时成立
$$
 \mathcal T\le (4u_0\mathcal I/s+o(1))\mathcal B,\qquad
 u_0=\min(1,2\log_N H-h_0),\qquad s=(0.37570/h_0)u_0,
$$
$$
 \mathcal I=\tfrac12J(\alpha)-\tfrac16J(\beta),\qquad
 J(l)=\int_l^{1-2\beta}\frac{\log((1-v-\beta)/\beta)}{v(1-v)}\,dv .
$$
这是外部接口，不由第 3 节的低层大筛自动推出。第 10 节只核对该表达式的数字。由 $u_0/s=h_0/0.37570$，净差大于 $0.00143$。将 (4) 与反射端例外取并，选足够大的 $N$ 吸收一致误差，至少留下 $0.0005\mathcal B$。再由 $W\ge H/5$ 得
$$
 C\ge 10^{-4}\,\mathfrak S(N)H/(\log N)^2 .
$$
这一合并结论依赖上述反射假设。直筛例外上界本身严格小于目标允许的 $0.1174$ 幂次。即使反射端也成立，也没有排除全部例外。

### 为什么同一证明不能直接处理孤立例外

取 $M=1$，(13) 中不再有不同目标的交叉项。第 7.4 节右边的 $R M\mathcal L^7$ 不能用 $M^2$ 吸收。取 $R=1$ 也只留下对数损失。若人为复制目标，则 $\Delta=0$，大公因子求和中的 $\tau(|\Delta|)$ 不再可用，(18) 的 $M_0$ 为零，两个极点消失。于是同一份窗口即使可以细分成许多子窗，也不能借此构成满足证明条件的多个目标。本结论不排除使用另外的算术输入处理单个目标。

## 10. 复算方法

执行 [Chen-20261214-SoloDirect.py](../../certificates/pulse/Chen-20261214-SoloDirect.py)。它只用 Python 标准库，开启断言即可。程序独立计算 (23) 的四角、(24) 和反射积分，并对 4687 个小模数例子检查 (7)。

所有积分均用 4096 个等长子区间的中点。对长度 $L$ 上二阶导数模至多 $K$ 的函数，误差绝对值至多 $KL^3/(24\cdot4096^2)$。各格作二阶 Taylor 估计，线性项积分为零，即可证明这一界。

* (24) 的三个因子 $\log(v-2),1/(v-1),\log(v(P+1-v)/P)$，各自的函数与一、二阶导数的绝对上界分别可取 $(2,1,1),(1/2,1/4,1/4),(2,1,2)$。乘积二阶导数小于 8。
* $J$ 的两个因子 $\log((1-v-\beta)/\beta)$ 和 $1/v+1/(1-v)$ 相应的上界取 $(1,4,16)$ 及 $(13,125,2678)$，乘积二阶导数小于 4000。
* 对脚本中所有 $1\le z\le3$，采用 $\log z=2\sum_{j\ge0} t^{2j+1}/(2j+1)$，$t=(z-1)/(z+1)\in[0,1/2]$。取 $S=10^{17}$，从 $\lfloor St\rfloor$ 开始，每次乘 $t^2$ 向下取整。幂的缩放误差始终小于 $4/3$，各项再取整后误差小于四个单位。34 项后余下级数小于一个单位。故脚本给出的上下界之间有 $4\cdot34+1$ 个单位的宽度。

独立有向取整结果为

| 项 | 有理数外界 |
|---|---:|
| $G(0.477)$ | $>3.427949948073$ |
| $\mathcal I$ | $<0.393923572657$ |
| $4h_0\mathcal I/0.37570$ | $<3.426516463775$ |
| 净差 | $>0.001433484299$ |

这些是有限数字的检查。解析论证的重点仍在第 4.1 节的精确分离、第 6.2 节平方时的互素条件和第 7.2 节先获得非负上界再平均的顺序。
