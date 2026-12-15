# 把大素因子固定后，直接控制整组真实素数和

2026 年 12 月 15 日 · joodty 与 GPT · 纸面推导，待独立复核

[起点和两种旧估计的空白](wall23.md) · [有理数和整数复算](projection_check.py) · [解析输入及此前的另一批模数](https://github.com/joodty/short-interval-chen/blob/bd53d5ab440942b96420f64327bf8defdd6ed7f2/PROGRESS-2026-12-14.zh.md#L1453-L1580)

## 1. 要估计的量

固定充分大的偶数 $N$。沿用项目的窗口 $I=(l,R]$，$W=R-l\asymp H$，$Z=\log N$，$h=\log_N H$，$x=\log_N\max(H,R)$。记
$$
 C_0=\prod_{p>2}(1-1/(p-1)^2),\quad
 \mathfrak S=C_0\prod_{p\mid N,\ p>2}\frac{p-1}{p-2},\quad B=\mathfrak S W/Z.
$$
近端 $R\le H$ 用 $(\delta,\ell,h_0,x_0)=(.4945,.40849,.817,.817)$，远端用 $(.498,.37124,.87125,1)$。都有 $h\ge h_0$。近端 $x=h$，远端 $x\le1$。设 $D=\lfloor N^\delta\rfloor,\ L=\lfloor N^\ell\rfloor$。

沿用[系数定义](../barrier/README.md)，近端将定义中的 $.498$ 换成 $.4945$。只用互素于 $N$ 的平方自由数，支撑外 $c_n=0$。把标记（如有）放首位，余下普通素数降序排列，每个偶数长度前缀的积乘末项平方不超过 $D$。此外遵守原来的基筛与标记行截点。通过者 $c_n=\mu(n)$，有标记时再乘 $1/2$。令
$$
 K_v(t)=\prod_{q\mid v}\big(1_{q\mid t}-1/q\big),\quad
 A_v=\sum_{v\mid n}c_n v/n,\quad
 T(\mathcal V)=\sum_{p\in I,\ p\ {\rm prime}}\log p\sum_{v\in\mathcal V} A_v K_v(N-p).
$$
这里及下文乘积指标 $p,q$ 代表素数。模数只取 $L<v\le D$。项目的筛法归约要求排除全和低于 $-.0047B$。本篇先估计其中一部分。

**整组结论。** 只用第 2 节的低模分布和筛法输入，两端都把整个区间 $(L,D]$ 计入。下表给 $|T(\{v:P^+(v)<N^b\})|/B$ 的严格上界，$P^+$ 表示最大素因子。每一行单独使用。

|$b$|近端|远端|
|---|---:|---:|
|$.021$|$7\cdot10^{-24}$|$3\cdot10^{-20}$|
|$.035$|$1.7\cdot10^{-11}$|$2.9\cdot10^{-8}$|
|$.050$|$.0000061$|$.000042$|
|$.055$|$.000072$|$.000352$|
|$.060$|$.000502$|$.00199$|

这些数是渐近估计留下严格余量后的常数。没有计算出适用的最小 $N$。表里先把模数加起来，再取绝对值。特别地，第一行覆盖 [23 颗素因子的测试](wall23.md)，不能据此单独估计这个子集。第 7 节另证窄盒本身的绝对和上界。第 6 节给出包含标记的扩展。

## 2. 两个输入

第一，使用[项目的低模输入](https://github.com/joodty/short-interval-chen/blob/bd53d5ab440942b96420f64327bf8defdd6ed7f2/PROGRESS-2026-12-14.zh.md#L1523-L1529)（两端分别取相应的 $L$）。对任意固定 $A>0$，
$$
 \sum_{m\le L,\ (m,N)=1}\left|\sum_{p\in I,\ p\equiv N\bmod m}\log p-W/\varphi(m)\right|\ll_A W/Z^A. \tag{1}
$$
此处及下文涉及 $\log p$ 的和只取素数。保留 (1) 为明确前提。

第二，用一维 Rosser–Iwaniec 权。对奇素数集 $Q$ 中的平方自由积 $d$，从大到小在奇数位置（上筛）或偶数位置（下筛）检查前缀积乘末项平方严格小于级别 $E$，通过取 $\mu(d)$，否则取零。记
$$
 f_E^\pm(t)=\sum_{d\mid t,\ d\mid\prod_{q\in Q}q}\lambda^\pm_E(d),\quad
 J(t)=1_{\gcd(t,\prod_{q\in Q}q)=1},\quad G_E=f_E^+-f_E^-.
$$
有 $f_E^-\le J\le f_E^+$。令 $\mathbb E$ 表示各素数独立、命中 $q\mid t$ 的概率为 $1/(q-1)$。本篇使用**筛权自身的均值界**，见 [Suzuki，Lemma 14.7，第 97 页](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97)。在一维、三次前缀检验下，$Q\subset\{2<q<Y\}$，$r=\log E/\log Y$ 留在 $[3,\infty)$ 的固定紧子集时，
$$
 \mathbb E f_E^+\le V_Q(F^+(r)+o(1)),\quad
 \mathbb E f_E^-\ge V_Q(F^-(r)-o(1)),\qquad V_Q=\prod_{q\in Q}(1-1/(q-1)).
$$
一维乘积条件由全体奇素数的 Mertens 估计给出。删除任意素数只会降低该条件中区间逆乘积的上界，故这里对所有子集一致。$1/q$ 代替 $1/(q-1)$ 也满足同一条件。

由[线性筛的微分差分方程](https://arxiv.org/pdf/1908.08816#page=10)，$rF^+(r)=2e^\gamma$ 至 $r=3$，$rF^-(r)=0$ 至 $r=2$，各自超过该起点后 $(rF^\pm)'=F^\mp(r-1)$。因此
$$
 r(F^+(r)-F^-(r))=2e^\gamma\rho(r-1),\quad r\ge 1,
$$
其中 Dickman 函数 $\rho(t)=1$ 于 $0\le t\le1$，$t\rho'(t)=-\rho(t-1)$ 于 $t>1$。在 $2<r\le3$ 先直接积分得 $1-\log(r-1)$，以后逐段递推。

以后 $Y=N^b$，$b$ 在 $(0,.095)$ 的固定紧子集中，$Q=\{q<Y:q\nmid N\}$。由 Mertens 公式
$V_Q=(2e^{-\gamma}+o(1))\mathfrak S/(bZ)$，略去 $q\mid N,\ q\ge Y$ 的修正是 $1+o(1)$。于是
$$
 \mathbb E G_E\le \frac{\mathfrak S}{Z}(g_b(\sigma)+o(1)),\quad
 g_b(\sigma)=\frac4{\sigma}\rho(\sigma/b-1),\quad \sigma=\log_N E. \tag{2}
$$
该函数随 $\sigma$ 递减。

## 3. 固定大素因子的精确展开

设 $s$ 为 $v$ 中所有 $\ge Y$ 的素因子的积，包括空积 $1$。记 $\mathcal V_s$ 为有这个大素因子积的所有模数。允许每个 $s$ 自选一个 $b=b_s$，每个 $s$ 至多出现一次，所取各组互不重叠。要求 $a=\log_N s$ 满足 $\ell-a\ge(3+\eta)b$，$\eta>0$ 固定。写 $u_d=\log_N d$，下式所有 $j$ 都满足
$$
 (j,s)=1,\qquad q\mid j\ \Longrightarrow\ q\ge Y,\qquad j<D/L,\quad c_{sj}\ne0.
$$
记 $M_s=\sum_j c_{sj}/j$。以 $E_j=\lfloor D/(sj)\rfloor+1$ 为级别，$\omega(sj)$ 为奇数时用上筛，否则用下筛。则
$$
 \sum_{v\in\mathcal V_s} A_v K_v(t)
 =K_s(t)\sum_j\frac{c_{sj}}j f^{\pm}_{E_j}(t)-U_s(t). \tag{3}
$$
这里 $U_s$ 是右侧第一项展开成 $K_v$ 后，$v\le L$ 的部分。截去 $j$ 后必须重新算这部分的系数。

证明时把 $n$ 写成 $sjd$，其中 $d$ 只含小于 $Y$ 的素数。若 $j\ge D/L$，则 $v\mid n/j$ 强制 $v\le L$。其余 $j$ 有 $E_j>L/s$。所有可添的小素数低于原基筛限。若 $sj$ 含标记 $P$，由 $D/P\ge D/(sj)>L/s$，原标记行的截点也大于 $Y$。故追加 $d$ 时原支撑检验正好续成
$c_{sjd}=c_{sj}\lambda_{E_j}^{\pm}(d)$，失败的前缀不能修复。对 $k\mid d$ 用
$\sum_{k\mid d}(k/d)K_k(t)=1_{d\mid t}$，即得 (3)。

定义线性泛函 $\mathcal D(f)=\sum_{p\in I}\log p\,f(N-p)-W\mathbb E f$。每个大模数 $\mathbb E K_v=1/(v\varphi(v))$，且 $|A_v|\ll Z$，因此所有入选高模数的均值总费用 $\ll W N^{-\ell+o(1)}$。对 $U_s$ 先取 $\mathcal D$。展开 $K_v$ 成同余指示时，对每个 $m\le L$，给定 $v$ 后只付 $m/v$，对应截断系数的绝对值 $\le1+\log D$。即使低模部分允许重合，给定 $v$，可能的 $s$ 只来自 $v$ 的降序前缀，因 $b\ge b_{\min}>0$ 只有有界个。由 (1) 得
$$
 \sum_s |T(\mathcal V_s)-\mathcal D(K_s\sum_j(c_{sj}/j)f_{E_j}^\pm)|=o(B). \tag{4}
$$

## 4. 先比较共同的粗糙数指示，再给两个差额定价

对 $w\mid s$ 写 $t_0=s/w$，定义
$$
 D_{t_0}(f)=\sum_{p\in I,\ t_0\mid N-p}\log p\, f(N-p)-\frac{W}{\varphi(t_0)}\mathbb E f .
$$
这里 $f$ 只用 $Q$。因 $K_s(t)=\sum_{w\mid s}\mu(w)1_{s/w\mid t}/w$，(4) 中的泛函分解成这些差额乘 $\mu(w)/w$。

**第一项。** 给所有 $j$ 减去同一个 $J$，先合并出 $M_s D_{t_0}(J)$。取 $E'=\lfloor L/t_0\rfloor+1$。把真实和中的 $J$ 分别用此级别的上下筛夹住，所有展开模数都不超过 $L$。于是
$$
 |D_{t_0}(J)|\le (W/\varphi(t_0))\mathbb E G_{E'}+\text{低模误差}.
$$
乘 $|M_s|/w$ 后所有低模误差仍为 $o(B)$。事实上给定 $m=t_0d$，$t_0$ 是其降序前缀，只有有界种选择。再给定 $w$ 即定 $s$。用 $\sum_{w\le D}1/w\ll Z,\ |M_s|\le 1+\log D$ 和 (1) 即可。

**第二项。** 对每个 $j$，$f^\pm_{E_j}-J$ 在所有输入上同号，绝对值至多 $G_{E_j}$。因此其差额的绝对值至多为 $G_{E_j}$ 的真实加权和、模型主项二者的较大值。取固定小 $\epsilon>0$，令
$$
 C=\lfloor H N^{-\delta-\epsilon} wj\rfloor,\quad
 P_C=\{q<C^{1/3}:q\nmid 2t_0\}.
$$
因 $wj\le sj\le D$ 及 $h-\delta\ge .3225$，有 $Y<C^{1/3}<p$ 对窗口内所有素数成立。用 $1_{2\nmid m} f_C^+(m;P_C)$ 主控素数指示，$\log p\le xZ$。保留 $t_0\mid N-m$ 及非负的 $G_{E_j}(N-m)$。两筛展开后每对约数给至多一个相容剩余类，故单组取整误差为 $O(ZCE_j)$。加权合计为
$$
 \ll ZH N^{-\epsilon}\sum_s\frac{2^{\omega(s)}}s\sum_j\frac1j=o(B).
$$
这里 $CE_j\ll H N^{-\epsilon}w/s$，大素因子个数有界，且素数下限的指数固定为正。

独立均匀剩余类给主项。条件于 $m$ 奇且 $t_0\mid N-m$，先得 $1/(2t_0)$。再给定全部 $q\in Q$ 是否整除 $N-m$。各 $q\in P_C$ 整除 $m$ 的条件概率 $\pi_q$ 依次为 $0$（共用且命中）、$1/(q-1)$（共用且未中）或 $1/q$（其余）。这些事件仍独立。独立地以概率 $(q-1)\pi_q$ 保留每个 $q$，对得到的子集用第 2 节的上筛均值界，$r=3$。权的前缀检验只依赖约数和级别。再对保留步骤求期望，给出
$$
 \sum_{d\mid\prod_{q\in P_C}q}\lambda_C^+(d)\prod_{q\mid d}\pi_q
 \le (2e^\gamma/3+o(1))\prod_{q\in P_C}(1-\pi_q).
$$
因 $G_{E_j}\ge0$，可以乘回并去条件。右侧乘积对应完全筛除，在该事件上 $Q$ 内的命中率正是独立的 $1/(q-1)$。完全筛除的概率至多
$(2e^{-\gamma}+o(1))t_0/(\varphi(t_0)\log(C^{1/3}))$。故真实加权和至多为
$$
 \left(\frac{2x}{h-\delta+u_w+u_j-\epsilon}+o(1)\right)
 \frac W{\varphi(t_0)}\mathbb E G_{E_j}+O(ZCE_j).
$$
倍率大于 1，同时覆盖模型项。由 $w\varphi(t_0)=(1+o(1))s$，用 (2) 后令 $\epsilon\downarrow0$ 得
$$
 \frac{\sum_s |T(\mathcal V_s)|}{B}
 \le\sum_s\frac1s\left[
 |M_s|\sum_{w\mid s}g_b(\ell-a+u_w)
 +\sum_j \frac{|c_{sj}|}j g_b(\delta-a-u_j)
      \sum_{w\mid s}\frac{2x}{h-\delta+u_w+u_j}\right]+o(1). \tag{5}
$$
最后一步也可读成两边之差的上极限不大于零。所有参数在固定紧集内，舍入产生的指数误差一致趋零，被加权的总质量有界。式 (5) 保留了不同 $j$ 对第一项的符号抵消。

## 5. 表中常数如何复算

取 $s=1$，$g=\delta-\ell$。若 $b\le g$，由 Mertens 公式，$\sum_j1/j\le g/b+o(1)$，只需取 $[N^b,D/L)$ 上所有素数的全子积。故前两行可直接用
$$
 (1+2x_0/(h_0-\delta))(g/b)g_b(\ell).
$$
对后三行，$3b>g$，$b+.095>g$，$2g<\delta$。除空积外，$j$ 只能是单素数或无标记的两素数积，后者的偶前缀必过。按 $u=\log_N j$，单素数系数为 $-\alpha(u)$，在 $.095$ 上下分别取 $-1/2$ 和 $-1$。无序两素数的极限密度相对于 $du/u$ 为
$$
 \beta(u)=\begin{cases}0&u<2b,\\ \log((u-b)/b)&u\ge2b.\end{cases}
$$
这是把 $\tfrac12\int_b^{u-b}dt/[t(u-t)]$ 乘 $u$，重复素数的质量趋零。固定指数带上删除 $q\mid N$ 不改变极限。由 Mertens 公式及内外矩形逼近，令 $J_1,J_2$ 分别为 $\alpha,\beta$ 关于 $du/u$ 在 $[b,g]$ 的积分，则 (5) 的上界可取
$$
 |1-J_1+J_2|g_b(\ell)+\frac{2x_0}{h_0-\delta}g_b(\delta)
 +\int_b^g(\alpha(u)+\beta(u))
 \frac{2x_0\,g_b(\delta-u)}{h_0-\delta+u}\frac{du}{u}. \tag{6}
$$
近端倍率随 $h$ 递减，远端直接用 $x\le1$。

[脚本](projection_check.py)以 $10^{-4}$ 为网格，用 $t\rho(t)=\int_{t-1}^t\rho(y)\,dy$ 的左矩形递推上界，每步向上取整到 $10^{-60}$。外积分每格至多 $2\cdot10^{-5}$，分母取左端，$g_b(\delta-u)$ 与 $\beta$ 取右端。对数也以 $1/u$ 的矩形和包住。另用 832 个有限命中模式测试 (3)，包括标记、删除 $j$、上下筛和低模扣回。有限测试不验证 (1) 和筛法解析输入。

## 6. 可与前一天的估计同时使用的一次分组

从 $s=1,b=.035$ 开始。若下一颗素因子小于 $N^b$，收下整个组；否则把它乘进 $s$。非空前缀若 $a>\ell-.001$，停止并留下该模数。其余前缀改用 $b=(\ell-a)/20$，继续同一规则。门槛单调下降，所以一个前缀若被收下，它对应的恰是 (3) 整组。不同组不相交。

对所有收下的非空前缀，$b\ge.001/20$，$g_b(\ell-a)\le4\rho(19)/.001$。至多一颗标记给出
$$
 \sum_s\frac{2^{\omega(s)}}s
 \le (.095\cdot20/.001)^2 (1+2\log(.346/.095))+o(1).
$$
普通素数部分用 $\prod(1+2/p)$。若前缀来自非零系数，带标记的范围及个数限制自动成立。又 $\sum_j1/j\le.127\cdot20/.001+o(1)$。故按 (5) 计，非空前缀合计不足 $2.2\cdot10^{-12}B$，两端相同。

[前一天式 (8)](https://github.com/joodty/short-interval-chen/blob/bd53d5ab440942b96420f64327bf8defdd6ed7f2/PROGRESS-2026-12-14.zh.md#L1473-L1493)选中的模数，其 $>N^{.035}$ 部分均大于 $L$。这里收下的每组，该部分都整除 $s\le N^{\ell-.001}$，所以两批可以同时扣除。**若此前式 (8) 和失败归约成立**，剩余模数仍须产生超过 $.0009699B$（近）或 $.0009199B$（远）的负向损失。这里不能再叠加第 1 节的其他行。

## 7. 单独检验 23 颗的窄盒

只取各素因子指数都在 $[.020434,.020436]$ 的 23 素数积 $v$。其 $d=\log_N v$ 满足 $\delta-d>.024$。若支撑倍数再带一颗不小于 $P^-(v)$ 的素数，第 24 位检验必失败。故按 (3) 同一前缀原理，
$$
 A_v=-\sum_{d'\mid \prod_{q^3<E,\ q\nmid N}q}\lambda^+_E(d')/d',
 \qquad E=\lfloor D/v\rfloor+1 .
$$
这里 $E^{1/3}<P^-(v)$。第 2 节在概率 $1/q$、$r=3$ 下给 $|A_v|\le(8+o(1))\mathfrak S/(.024 Z)$。用到了 $\prod_{p\mid N,p>2}(1-1/p)^{-1}\le\mathfrak S/C_0$ 及 $C_0>1/2$，后者可对全部整数作伸缩乘积验证。

展开 $K_v$ 后取绝对值，对每个 $w\mid v$ 用第 4 节的素数上筛，去掉 $G$，取 $C=\lfloor H N^{-\delta-\epsilon}\rfloor$。倍率严格小于 6。取整误差即使对 $v\le D$ 全加也只付 $O(2^{23}ZCD)=o(B)$。用 $\sum_v1/v\le(\log(.020436/.020434))^{23}/23!+o(1)$，得到
$$
 \frac1B\sum_v |A_v|\sum_{p\in I}\log p\,|K_v(N-p)|
 \le\frac{8\cdot6\cdot 2^{23}}{.024\cdot23!}
 \left(\frac2{20434}\right)^{23}+o(1)<10^{-103}.
$$
因此这个窄盒是检验能否取得幂次节省的例子。单为原题的固定预算，不必在该窄盒上先攻克更强的谱估计。真正留下的包括[带标记的三素数模数](../barrier/README.md)和许多前缀早早跨过 $L$ 的模数。
