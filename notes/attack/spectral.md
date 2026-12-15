# 逐窗口的长步长估计，先平方频率和一部分模数

2026 年 12 月 15 日 · joodty 与 GPT · 解析推导，待独立复核

[原题与量词](../../README.technical.md) · [三素数测试](../barrier/central.md) · [复算](spectral_check.py)

## 1. 要证的估计

这里的强项是允许任意步长系数。代价是必须使用原筛的模数结构，且每个步长上的另一个变量要能自由求和。以下给出一条依赖[谱矩 (S7)](../pulse/Spectrum.md)和[非共振变换 (D3)](../pulse/Detuned.md)的纸面推导。本文没有独立形式核验这两项输入。单独对三个因子全要求为素数的和不能直接应用本估计。

用[逐窗口稿](../barrier/uniform.md)的 $N,H,I=(l,R],W=R-l$。有 $W\asymp H,\ m\asymp R\le3N/4$ 对 $m\in I$ 成立。取
$$
 h=\log_N H,\quad x=\log_N\max(H,R),\quad
 \tau=x-h,\quad \kappa=1+x-2h,\qquad 0\le2\tau\le\kappa.
$$
近端 $R\le H$ 时 $h\ge .817,\ x=h,\delta=.4945,\ell_0=.40849$。远端 $R>H$ 时 $h\ge .87125,\ h<x\le1,\delta=.498,\ell_0=.37124$。令 $D=\lfloor N^\delta\rfloor,\ L=\lfloor N^{\ell_0}\rfloor$。使用[原项目两档的真实 Rosser 系数](https://github.com/joodty/short-interval-chen/blob/main/PROGRESS-2026-12-14.zh.md#L1453-L1510) $c_n$ 和
$$
 K_v(t)=\prod_{p\mid v,\ p\text{ prime}}(1_{p\mid t}-1/p),\qquad
 F(m)=\sum_{n\le D}c_n\sum_{v\mid n,\ v>L}\frac vn K_v(N-m).
$$
第 2 节列出所用支撑和可分离条件。系数可以有符号。令 $|\beta_a|\ll N^{o(1)}$，允许依赖 $N,H,I$，但不依赖余因子。任取 $Y\ge1$，也可以不加 $b\ge Y$。本文得到的候选估计是，存在固定 $\nu>0$ 使
$$
 \boxed{\displaystyle
 \sum_{\substack{ab\in I,\ b\ge Y\\a\le H N^{-.347}}}
 \beta_a\,(\log(ab))F(ab)\ll W N^{-\nu}.}                         \tag{1}
$$
对数可以换成 1。$a$ 可以只取一个子集。对 $b$ 不能任加素性条件。在最短端点，$\log_N a$ 可到近端 $.470$、远端 $.52425$，两者都超过各自的 $\frac12\log_N R$。这里的指数描述步长，与 $N-p$ 的筛水平和原题的窗口指数分别计量。

**为何平方的次序重要。** 先对 $b$ 用一次 Poisson，留下倒数相位。把模数写成 $cd$，在同一次 Cauchy 中将步长 $a$ 和 $d$ 上的任意权都放到外面。内层将频率 $j$ 与 $c$ 一起平方。下一次完成得到的 Kloosterman 模数是 $d[c_1,c_2]$，其中 $d$ 已经是可光滑求和的整数。两频率只通过 $j_1c_2-j_2c_1$ 进入相位。这样才能在一个固定层上合并整个 $d$ 和，不再逐个模数使用平方根界。

## 2. 实际系数和分离

展开 $K_v$。每个 $s\mid v\mid n,\ v>L$ 的项为
$$
 c_n\mu(v/s)\frac{s}{n}\,1_{s\mid N-m}.                             \tag{2}
$$
每个 $n$ 平方自由且 $(n,N)=1$。取 $r=n/s$，在下面的模数分离中先固定 $r$，外付 $1/r$，最后只需调和和。不要把 $v>L$ 错换成 $s>L$。

用到下列两点。

1. $n$ 至多有一个预先标记的首因子 $P\le N^{.346+o(1)}$，其余因子降序排列。未标记的下筛检查每个偶前缀乘当前素数的平方 $\le D$。有标记时将 $P$ 放在最前，行的上筛检查剩余序列的奇前缀，合起来仍是偶前缀。于是除标记外，每个位置 $i$ 都有
$$
       (p_1\cdots p_i)p_i\le N^{\delta+o(1)}.                       \tag{3}
$$
偶位置直接得。奇位置 $i\ge3$ 用上一位置的平方和 $p_i\le p_{i-1}$。未标记的第一位用基筛截点 $N^{.095+o(1)}$。删去 $r$ 所含的任意因子时，剩余的每一个未标记位置仍有 (3)，无需重算奇偶性。
2. 固定素因子的数目与位置标签后，系数只用逐位置条件、全体符号、常数标记系数和 $O(1+\omega(n))$ 个两侧乘积比较。包括降序、各前缀、行截点、标记限、$v>L$、以及下述贪心取因子。行截点涉及标记素数时，若 $p$ 是首个行素数，只需检验它是否在截点内。这个截点是标记的单变量函数，可以和 $p$ 的秩比较。严格与非严格比较分开处理。

**分出 $d$。** 设 $\sigma=\log_N s$。非零频只需 $\sigma\ge .347-2\epsilon-O(1/\log N)$，下文有任意小的光滑化损失。将仍在 $s$ 内的标记先放入 $d$，从大到小扫其余素数，每一步在乘入后 $d\le N^{.3465}$ 时才乘入。余下放入 $c$。至少有一个素数未放入 $d$。设最后一个未放入者为 $p_i$，其后全部放入。由 (3) 有
$$
 \sigma-.3465\le \gamma=\log_N c\le\delta-.3465+o(1),\qquad
 \log_N d=\sigma-\gamma .                                           \tag{4}
$$
确实，拒绝时的 $d$ 乘 $p_i$ 超过 $N^{.3465}$，拒绝前的 $c$ 乘当时的 $d$ 再乘 $p_i^2$ 不超过 $N^{\delta+o(1)}$。于是拒绝后的 $c$ 已满足上界。其后再无改变。

**分离代价。** 为保留固定幂节省，取充分小的固定 $\xi>0$，先舍去 $\omega(n)>\xi\log N/\log\log N$ 的项。逐个 $s\mid v\mid n$，$s\le D\ll W$，按 (2) 的绝对值计整数，连同 $\tau(m)N^{o(1)}$ 上界，费用至多
$$
 W N^{o(1)}
 \sum_{n\le D,\ \omega(n)>\xi\log N/\log\log N}
           \mu^2(n)3^{\omega(n)}/n
 \ll WN^{-\xi/2+o(1)} .
$$
末步在 Euler 乘积中给每颗素数额外乘 $\sqrt{\log N}$，总积至多 $\exp(O(\sqrt{\log N}\log\log N))$。同样可舍去完整均值里的这批项。

其余项标明每个位置属于 $r,c,d$ 的哪一侧及是否属于 $v$。每种固定位置序列由三侧各自排好序的素数表唯一填回，无需排列阶乘。局部限制各自保留，$c,d$ 各自只取平方自由且与 $N$ 互素的数。跨侧排序等比较用[有限秩 Fourier 分离](../pulse/ArithmeticSplit.md) §3.4。在两列可能的取值的并集上赋秩，相等时同秩。在大于秩差范围两倍的循环群上，比较指示的归一 Fourier 系数绝对和为 $O(\log N)$，因为每侧至多 $N^{O(1)}$ 个值，非零频只需调和和。原乘积中互素性由严格排序保证，分离后的单项无需 $c,d$ 互素。标签总数为 $\exp(O(\omega(n)))$ 乘对数幂。包括全部比较后绝对系数和至多 $N^{C_0\xi+o(1)}$，$C_0$ 为固定常数。可先取得第 7 节与 $\xi$ 无关的余量再选 $\xi$。以下每项为 $u_c v_d$，模长不超过 1，固定的 $r$ 及其外权暂略。

## 3. 先取共同的积分变量

取充分小的固定 $\epsilon>0$。以下 $\ll_*$ 容许 $N^{O(\epsilon)+o(1)}$，每个 $O(\epsilon)$ 的常数固定。将窗口端点在宽 $WN^{-\epsilon}$ 内光滑化。有 $b\ge Y$ 时取 $b$ 的相对过渡宽度为 $(W/R)N^{-\epsilon}$。窗口端点费用为 $\ll WN^{-\epsilon+o(1)}$，由 $|F(m)|\ll N^{o(1)}$ 和约数界。若 $b$ 的边界有贡献则 $Y\gg N^{.347}$ 且 $Y\ll R$。对 $b\asymp Y$ 计数，边界上的整数对个数至多 $O((Y(W/R)N^{-\epsilon}+1)(W/Y+1))$，即 $O(WN^{-\epsilon}+W/Y+1)$，且对 $m=ab$ 的各阶导数损失仍至多 $O_j((N^\epsilon/W)^j)$，另允许原对数因子。

以 $\psi_a(t)$ 表示含 $\log t$ 的光滑窗。对 $b$ 作 Poisson，由 $(s,N)=1$，只有 $(a,s)=1$ 才有贡献。零频在分离前先合并。固定 $n,v,a$，其系数为
$$
 \frac{c_n}{an}\sum_{s\mid v,\ (s,a)=1}\mu(v/s)
 =\frac{c_n\mu(v)}{an}1_{v\mid a}.
$$
合计 $\ll WN^{o(1)}\sum_{v>L}v^{-2}\ll WN^{o(1)}/L$。以下仅对非零频分离。取二进尺度
$$
 a\asymp U=N^\alpha,\quad c\asymp C=N^\gamma,\quad
 d\asymp P=N^{\sigma-\gamma},\qquad V=CP=N^\sigma,
 \qquad J=UV/W .
$$
二进常数在指数中只差 $O(1/\log N)$。非零项为
$$
 \frac1{acd}\int \psi_a(t)
 e\left(\frac{jN\bar a}{cd}-\frac{jt}{acd}\right)\,dt,\qquad
 1\le |j|\ll JN^{2\epsilon},\quad e(z)=\exp(2\pi i z).
$$
尾部在分离前由分部积分吸收。取 $\eta=\alpha+\sigma-h$。若有频率，则 $\eta\ge-2\epsilon+o(1)$，故 $\sigma\ge .347-2\epsilon+o(1)$，且由 (4) 有
$$
 \eta\le\sigma-.347,\qquad \gamma-\eta\ge.0005+o(1).                \tag{5}
$$
**固定同一个 $t$ 再平方。** 将 $U/a,C/c,P/d$ 吸入相应权，$\psi_a(t)$ 只在 $a$ 侧。对 $a,d$ 用 Cauchy，取固定非负光滑二进上包 $f,g$。原和除以 $W$ 后的绝对值平方至多以下量乘 $N^{o(1)}$，对 $t$ 取上确界，
$$
 \frac1{UPC^2}\sum_{a,d} f(a/U)g(d/P)
 \left|\sum_{c,j,\ (a,cd)=1} u'_c
 e\left(\frac{jN\bar a}{cd}-\frac{jt}{acd}\right)\right|^2.        \tag{6}
$$
只在非负平方这一步才扩大 $a,d$ 的范围，尤其不再要求 $d$ 平方自由或与 $N$ 互素。内层仍保留原来 $c$ 的单侧限制。外层扩展后，$d$ 可自由求和。

## 4. 两份频率的公因子与完成

展开 (6)。固定 $c_1,c_2$，写
$$
 g_0=(c_1,c_2)\asymp G=N^\Delta,\qquad
 q=[c_1,c_2]\asymp C^2/G,\qquad
 k=(j_1c_2-j_2c_1)/g_0.
$$
$q$ 与 $N$ 互素。同层 $c_1,c_2$ 至多 $O(C^2/G)$ 对。$k$ 总范围为 $|k|\ll_* K=JC/G$。每个 $k$ 的频率对重数至多
$$
 B_0\ll_* 1+JG/C\ll_*G.                                            \tag{7}
$$
首步由 $c_1/g_0,c_2/g_0$ 互素。$k=0$ 时 $j_1,j_2$ 同为这两个数的同一非零倍数，重数直接为 $O_*(JG/C)$，没有常数项。因此零差频率对 (6) 的总费用 $\ll_*J/C$，由 (5) 足够。

其余相位合成 $e((Nk\bar a-tk/a)/(dq))$，其中 $a$ 为模 $dq$ 单位。设 $S(m,n;b)=\sum_{z\bmod b}^* e((m\bar z+nz)/b)$。对 $a$ 按模 $dq$ 分组求 Poisson，除以 $U$ 后是
$$
 \sum_{j'\in\mathbb Z}\frac{S(Nk,j';dq)}{dq}
 \int f(y)e\left(-\frac{tk/(Uy)+j'Uy}{dq}\right)dy .               \tag{8}
$$
$j'=0$ 时 Ramanujan 和至多 $(d,Nk)(q,k)$，而 $(q,k)\le |k|\ll_* JC/G$。对每个 $k\ne0$ 有 $\sum_{d\asymp P}(d,Nk)\ll_*P$。把 $J^2$ 的频率费用及 (6) 除数乘回，得到 $\ll_* J^3/(G V)$。指数至多 $2\delta-3(.347)\le-.045$。

## 5. 非零双频和实相位

以下固定 $g_0,c_1,c_2$，先估计 (8) 中 $k,j',d$ 的总和，含 $g(d/P)$，暂不乘 (6) 的 $1/(PC^2)$。定义
$$
 L'=N^\tau Pq/U,\quad
 |k|\asymp K'=K N^{-u},\quad |j'|\asymp L''=L'N^{-v},\quad
 Y_*=\sqrt{N K'L''}/(Pq).
$$
此处 $u,v$ 是频段下降指数。$Pq\asymp VC/G$，$K\asymp U P q/W$。在 (8) 的积分中两项实相位的尺度分别为
$$
 A_1=N^{\tau-u},\qquad A_2=N^{\tau-v},
 \qquad Y_*^2\asymp N^{\kappa-u-v}.                                \tag{9}
$$
分部积分把两频限制到 $u,v\ge-O(\epsilon)$。若任一实相位尺度大于 $N^{O(\epsilon)}$，只有 $k,j'$ 同号且 $A_1\asymp A_2$ 时需要保留。这里及以下小幂阈值的常数依次选定，最后取 $\epsilon$ 充分小。否则两尺度都小，可以把积分直接作为缓变振幅。

在同号驻相情形取出指数
$$
 \exp\left(-i\,\operatorname{sgn}(k)\sqrt{t/N}\,z\right),\qquad
 z=\frac{4\pi\sqrt{N|kj'|}}{dq}.
$$
余下振幅对 $k/K',j'/L'',d/P$ 的各固定阶导数均
$$
 \ll_* N^{-s_*/2},\qquad s_*=\max(0,\tau-(u+v)/2).
$$
具体地，令 $y=y_0 z_0$，$y_0=\sqrt{t|k|/(U^2 |j'|)}\asymp1$。相位去掉常数后只含 $(\sqrt{z_0}-1/\sqrt{z_0})^2$ 乘尺度 $\sqrt{A_1A_2}$。以括号作实变量。参数导数引入的每个二次因子和尺度的乘积在驻点宽度内有界，在其外按二进段分部积分足够多次，得到相同估计。两尺度都小时也满足该界，容许所列小幂损失。

把 $d/P$ 用 $z/Y_*$ 和其余两个尺度化变量表示。在固定紧盒上加光滑上包，对剩余振幅作 Fourier 分离。归一后系数绝对可求和，且足以负担变换所需的任意固定阶导数，损失 $\ll_*1$。此时固定的 $c_1,c_2$ 权、频率重数及 $k$ 侧模式形成 $k$ 侧系数，二范数至多 $O_*(B_0\sqrt{K'})$。$j'$ 侧系数有界。$d$ 只通过 $z$ 进入。没有把 $g(d/P)$ 留到谱求和外，也没有将 $k$ 逐项取绝对值。

## 6. 逐层使用谱矩

具体采用 [Pascadi 命题 3.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC9B30CB4824955671C7B018C473863A/S2050508626100250a.pdf/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-dollarn21dollar.pdf#page=16) 的 Kuznetsov 公式，两端均取无穷尖点，层为 $q$，几何侧模数遍历全部 $dq$。不需要 $(d,q)=1$。负 $k$ 可同时反转两个指标的符号。采用以下两个输入。

* [非共振变换 (D3)](../pulse/Detuned.md) 给出 $Y_*^{-1}$ 的 Bessel 变换界，谱长平方至多 $\ll_* T^2=\max(1,Y_*^2)$，更长处有任意幂衰减。原因是同号时 $\sqrt{t/N}\le\sqrt{3/4}<1$，异号时只需无振荡的缓变权。若 $Y_*<1$ 则同样可用这一粗上界，包括例外谱，参照同一命题前引理 3.4。这里的权幅 $N^{-s_*/2}$ 另计。
* [谱矩 (S7)](../pulse/Spectrum.md) 估计几何指标为 $N|k|,|j'|$ 的两列谱系数，**先在各列求和**，对每个谱项取模。输入为任意 $q$ 与 $N$ 互素的层、两列长度 $O(K'),O(L'')$ 和上述系数范数。这里用到了层外 Hecke 乘法、单指标二次矩和谱大筛，并非普通逐项 Weil 界。相关的谱归一化与大筛见 [Blomer–Harcos–Michel (2.11)–(2.15)](https://www.numdam.org/item/10.1016/j.ansens.2007.05.003.pdf#page=8)。单指标估计与乘法合并的推导见前引仓库谱矩稿 §2 至 §6，不将 (S7) 归为外部论文的原定理。此处只用无穷尖点，$\mu(\infty)=1/q$。还可直接采用 [Pascadi 引理 3.8、3.9](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC9B30CB4824955671C7B018C473863A/S2050508626100250a.pdf/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-dollarn21dollar.pdf#page=18) 的单指标界和谱大筛。

应用以上输入，所固定的 $c_1,c_2$、两频段的总费至多
$$
 \ll_* N^{-s_*/2}\,\frac{B_0\sqrt{K'L''}}{Y_*}
 \left(T^2+\frac{\sqrt N}q\right)^{1/2}
 \left(T^2+\frac{K'L''}q\right)^{1/2}.                            \tag{10}
$$
若小频段不存在非零整数，就没有这一段。因 $K'L''/q=Y_*^2 P^2q/N$ 且 $P^2q\ll V^2/G\ll N^{2\delta}$，最后的括号开方至多 $O(T)$。这个比较也适用于 $Y_*<1$。它利用了 $\delta<1/2$。

## 7. 指数合计

由 $\sqrt{K'L''}/Y_*=Pq/\sqrt N$，将 (10) 乘 $O(C^2/G)$ 对和 $1/(PC^2)$，再用 (7)。设 $w=\max(0,\kappa-u-v)$。平方后相对于 $W^2$ 的指数费用至多
$$
 2\gamma-\Delta-\tfrac12-\tfrac12 s_*+
 \tfrac12\max(w,.5-2\gamma+\Delta)+\tfrac12 w .                    \tag{11}
$$
$\Delta$ 项在外面减 1 份，在最大值中至多加半份。又 $s_*\ge \tau-(\kappa-w)/2$，因为 $\kappa\ge2\tau$。故最坏可取 $\Delta=0,\ w=\kappa$，误差仅为 $O(\epsilon)+o(1)$。令
$$
 E=2\gamma-\tfrac12-\tfrac12\tau+
       \tfrac12\max(\kappa,.5-2\gamma)+\tfrac12\kappa.
$$
这随 $\gamma$ 递增。拆开最大值得
$$
 E=\max\left(2\gamma+.5+.5x-1.5h,\ \gamma+.25-.5h\right).
$$

|位置|$\gamma$ 上限|第一项上限|第二项上限|
|---|---:|---:|---:|
|近端|.148|−.021|−.0105|
|远端|.1515|−.003875|−.034125|

近端代入 $x=h$，远端用 $x\le1$。更长窗口均有余量。因此非零双频在平方界上有固定幂节省。同 (5) 的 $-.0005$ 和零频的 $-.045$ 合并，先选 $\epsilon$ 使各项的 $O(\epsilon)$ 小于上述最小余量的一半，再选 $\xi$ 使分离费用小于开方后余量的一半。第 2 节舍弃项与第 3 节光滑化费用在分离前计，故都仍有固定幂节省。这就给出 (1)。

## 8. 覆盖了什么

对实际 $F$，可以将[中心三素数稿](../barrier/central.md)里的 $a=pq$ 当作步长，只要 $a\le H N^{-.347}$，且对 $b$ 自由求和。例如两端的 $R^{.499}\le pq\le R^{.501}$ 都在范围内。这一估计越过原来按公因子分组的数值门槛，利用了模数系数可分离和同层谱求和，故不受原估计的两项指数限制。若直接在 $b$ 上再乘 $1_{b\text{ prime}}$，第 3 节的第一次 Poisson 就不适用。要取得原题的逐目标下界，还需要处理剩下的算术权。

## 9. 更强的形式，允许逐对选择子区间

这条推论可独立于 Rosser 分解使用。仍取本稿的单个 $N$ 和窗口。给定二进尺度 $a\asymp U,\ d\asymp P,\ c\asymp C$。取任意复系数 $\lambda_c$，$|\lambda_c|\le1$，支撑在 $(c,N)=1$，不要求平方自由。定义
$$
 E_{a,d}(J_0)=\sum_{c\asymp C}\lambda_c
 \left(
 \#\{m\in J_0\cap\mathbb Z:a\mid m,\ cd\mid N-m\}
 -\frac{|J_0|}{acd}1_{(a,cd)=1}
 \right).
$$
这里 $|J_0|$ 是实长度，只在 $(d,N)=1$ 的行上使用。令 $U=N^\alpha,\ P=N^p,\ C=N^\gamma,\ \sigma=p+\gamma,\ \eta=\alpha+\sigma-h$。若以下各严格不等式有固定余量，
$$
 \sigma<1/2,\quad \eta<\gamma,\quad 3\eta<\sigma,\qquad
 2\gamma+.5+.5x<1.5h,\qquad \gamma+.25<.5h ,                      \tag{12}
$$
则按同一谱矩和变换输入，存在 $\nu>0$ 使
$$
 \boxed{\displaystyle
 \sum_{a\asymp U}\sum_{d\asymp P,\ (d,N)=1}
       \ \sup_{J_0\subset I}|E_{a,d}(J_0)|\ll W N^{-\nu}.}          \tag{13}
$$
$J_0$ 可为任意半开子区间。$\lambda_c$ 是所有行共用的一列，不能逐行重选。这里没有对 $c$ 取逐项绝对值。若要额外限制 $(c,d)=1$，可将每个素数独立以相同概率染红或蓝，对 $c$ 的全部素因子要求红，对 $d$ 的全部素因子要求蓝，再乘 $2^{\omega(c)+\omega(d)}$ 后取期望。这两个因子均可由 $N^{o(1)}$ 吸收，色指示分别在两侧，重合时乘积为零。

**证明。** 每行独立选区间和一个绝对值为 1 的相位。把两端在 $WN^{-\epsilon}$ 内平滑化，宽度小于过渡带的区间可直接去掉。精确计数部分的端点误差不能对每个三元组付 1。先对每个 $a,d$ 要求 $a\mid m,\ d\mid N-m$。若 $(a,d)>1$ 则两条件不相容，若互素则至多 $O(WN^{-\epsilon}/(ad)+1)$ 个数。对每个这样的 $m$，可能的 $c$ 至多 $\tau(N-m)$ 个。因此所有行的端点费用为
$$
 N^{o(1)}(WN^{-\epsilon}+UP)=o(W)
$$
且有固定幂余量，因为 $\alpha+p-h=\eta-\gamma$。完整均值按调和和单独处理。

对 $m/a$ 做 Poisson。零频正是所减均值的光滑版。固定共同积分变量 $t$ 后，区间权及行相位允许任意地共同依赖 $a,d$，不依赖 $c,j$，已被 (6) 的外层 Cauchy 消去。积分支撑的并集长度至多 $O(W)$。从 (6) 开始，$c_1,c_2$ 及 $q$ 均无需平方自由，只需 $(q,N)=1$。第一处零差频率用 $\eta<\gamma$，第二处零频用 $3\eta<\sigma$。非零双频用 $\sigma<1/2$ 及 (12) 最后两式。故 (13) 成立。取上确界可先选每行任意接近最优的区间，再取极限。

例如两端均可取 $\alpha=x/2$。近端令 $p=.3465,\gamma=.148$，远端令 $p=.3465,\gamma=.1515$。此时 $\sigma$ 分别为 $.4945,.498$。即使不取平均区间，下表也有严格余量。

|最短窗口|$\eta-\gamma$|$3\eta-\sigma$|谱两项的较大值|
|---|---:|---:|---:|
|近端|$-.062$|$-.2365$|$-.0105$|
|远端|$-.02475$|$-.11775$|$-.003875$|

(13) 比只控制一套固定步长和多保留了模数的一个因子。它不能直接给出素数和。尤其在 $m=pqr$ 的应用中，区间变化仍不足以挑出素数 $r$。
