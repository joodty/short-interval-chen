# 保留非零频率的步长和

2026 年 12 月 15 日。本文研究 [central.md §2](../barrier/central.md) 所列的公因子估计限制。基本改动是在 Cauchy 之前保留所有有符号频率 $j$，把 $j/d$ 相近的项放在一起。实相位在箱内不需要变成常数。以下为独立纸面推导，未作形式化验证。

## 1　结果和量词

沿用 [uniform.md §1](../barrier/uniform.md)。$N$ 为充分大的偶数，$I=(l,R]$ 为任一合法窗口，$W=R-l\asymp H$，$l\asymp R$，$Z=\log N,\ h=\log_N H,\ x=\log_N R$。$L=\lfloor N^\ell\rfloor,\ D=\lfloor N^\delta\rfloor$。近端 $R\le H$，$h\ge.817,\ x\le h,\ x=h+O(1/Z),\ (\ell,\delta)=(.40849,.4945)$。远端 $R>H$，$.87125\le h<x\le1,\ (\ell,\delta)=(.37124,.498)$。取
$$
 F(m)=\sum_{\substack{L<v\le D\\(v,N)=1,\ v\ {\rm squarefree}}}
 A_v\prod_{p\mid v,\ p\ {\rm prime}}\left(1_{p\mid N-m}-\frac1p\right).
$$
$A_v$ 可依赖 $N,I$，不能依赖 $m$。下文 $\ll_*$ 容许 $N^{o(1)}$，有限个固定次对数或约数因子均可吸收。

**平方根附近及短窗里的部分范围。** 取步长 $a=pq$，其中 $p<q$ 是素数，
$$
 .2<y=\log_R p<z_1=\log_R q<1/3,\qquad t=y+z_1.
$$
令 $\mathcal A$ 是下表内任意一行允许的 $a$ 的任意子集，$|\alpha_a|\ll_*1$。使用原始权或任意 $|A_v|\ll_*1$，都得到
$$
 \boxed{\displaystyle
 \sum_{a\in\mathcal A}\alpha_a
 \sum_{b:\,ab\in I}(\log(ab))F(ab)\ll W N^{-.000004}.} \tag{1}
$$
这里 $b$ 遍历**全部正整数**。若换成第 5 节的乘法权 $w(b)$，并取 $|A_v|,|\alpha_a|\ll Z^{O(1)}$，则右边可取 $O_A(W/Z^A)$，其中 $A>0$ 任意固定。两式对每个 $N$ 成立，包含原模数上端，未删例外目标。

|窗口|$t$|其他条件|
|---|---|---|
|全部近端|$(.480,.493]$|无|
|全部远端|$(.444,.452]$|无|
|全部远端|$(.452,.4553]$|$z_1\ge.2445$|
|近端 $h\ge.831$|$[.499,.501]$|无|
|远端 $h\ge.94$|$[.499,.501]$|无|

第 5 节给出一条真正把这些项包含在内的素数比较式，需另选截点。**不能**由 (1) 推出只取 $b=r$ 为素数时的上界。尤其还没有解决最短窗口的三素数和，或者任意两侧系数的双线性和。原 [boxes.md](../barrier/boxes.md) 的删项没有在这里重复计入。

## 2　联合频率的二次矩

设 $d\asymp U$，每个 $d$ 预先选一个 $g\mid d,\ g\asymp G$。允许任意系数 $\beta_{g,d}\ll_*1$，不依赖 $m$ 和模数。即使有至多约数次的重复选择，以下估计也成立。先对
$$
 S=\sum_{m\in I}(\log m)F(m)
             \sum_{g,d:\ d\mid m}\beta_{g,d}
$$
作估计。写 $u=\log_N U,\ \rho=\log_N G,\ \epsilon=.00001$，先限 $u\le.502$，足够覆盖表中的步长与第 5 节的截断。

**预处理。** 由展开 $\lvert F(m)\rvert\ll_*1$。先删 $(d,N)>N^\epsilon$ 的步长，数量 $\ll_* U N^{-\epsilon}$，因为可以按 $N$ 的约数求倍数。每个步长有 $\ll W/U$ 个倍数，故总费用 $\ll_* W N^{-\epsilon}$。只在删完后才分开模数。在窗口两端作长度 $WN^{-\epsilon}$ 的光滑过渡，代价同阶。含对数的光滑权 $\psi$ 支撑于 $[l,R]$，有 $\psi^{(k)}\ll_k Z(N^\epsilon/W)^k$。

展开 $F(m)=\sum_{s\mid N-m} b_s$，其中 $b_s=\sum_{s\mid v} A_v\mu(v/s)s/v\ll_*1$，不合格的 $v$ 取 $A_v=0$。非零项满足 $(s,N)=1$，于是同时 $d\mid m$ 时 $(s,d)=1$。先处理 Poisson 的零频。按每个 $v$ 合并后，由
$$
 \sum_{\substack{s\mid v\\(s,d)=1}}\mu(v/s)=\mu(v)1_{v\mid d}
$$
得总费用 $\ll_* W\sum_{v>L}v^{-2}\sum_{j\le N/v}1/j\ll_* W/L$。

**非零频。** 在 $s\asymp V$，$V\le D$ 的二进段作一维 Poisson。由 $m/d\equiv N\bar d\bmod s$ 及逆元互反，频率 $j$ 对应
$$
 \frac1{ds}\int\psi(\xi)\,
 e\left(-\frac{jN\bar s}{d}+\frac{j(N-\xi)}{ds}\right)d\xi ,
 \qquad e(t)=\exp(2\pi\mathrm i t).
$$
分部积分可将非零频率截到 $0<|j|\le T=C UV N^{2\epsilon}/W$，余误差小于任意固定负幂，$C$ 为足够大的绝对常数。只考虑 $T\ge1$。此时 $V\gg N^{h-u-2\epsilon}$。固定 $\xi$，将有界的 $U/d,V/s$ 吸入两侧系数，记
$$
 \Sigma=\sum_{g\asymp G}\sum_{s\asymp V} b'_s
 \sum_{\substack{d\asymp U,\ g\mid d\\(s,d)=1}}
 \beta'_{g,d}\sum_{0<|j|\le T}
 e\left(-\frac{jN\bar s}{d}+\frac{j(N-\xi)}{ds}\right).
$$
该段费用相对 $W$ 至多 $\ll_*\sup_\xi|\Sigma|/(UV)$。这里没有在 $j$ 上先用三角不等式。

取 $0\le\lambda\le1-h,\ J=\lceil N^\lambda\rceil$。把 $j/d$ 所在的 $[-C'T/U,C'T/U]$ 等分为 $J$ 个互不重叠的箱。对外层 $g$、箱和 $s$ 做一次 Cauchy，得
$$
 |\Sigma|^2\ll_* GJV
 \sum_{g,\ {\rm bin}}\ \sum_{s\asymp V}
 \left|\sum_{\substack{d,j:\,j/d\in {\rm bin}\\ g\mid d,\ (s,d)=1}}
 \beta'_{g,d}\ e\left(-\frac{jN\bar s}{d}+\frac{j(N-\xi)}{ds}\right)\right|^2. \tag{2}
$$
原来的 $s$ 支撑已从平方内去掉。两项 $d,j$ 及 $d',j'$ 处在相同的箱内，写
$$
 d=g c X_1,\quad d'=g c X_2,\quad (X_1,X_2)=1,\quad c=(d/g,d'/g),
 \qquad Q=[d,d']=gcX_1 X_2 .
$$
本节的 $c$ 仅指最大公因子。令 $B_0=U/G,\ P_c=TB_0/c$，并记
$$
 a_1=j X_2,\quad a_2=j' X_1,\quad m_0=a_1-a_2 .
$$
则 $|a_i|\ll P_c,\ |m_0|\ll P_c/J$，且 $j/d-j'/d'=m_0/Q$。共轭相乘后要估计
$$
 \sum_{s\asymp V,\ (s,Q)=1} e_Q(-Nm_0\bar s)\,e(\vartheta V/s),
 \qquad \vartheta=\frac{(N-\xi)m_0}{QV},\quad
 |\vartheta|\ll\Lambda=N^{1-h-\lambda+2\epsilon}. \tag{3}
$$
这里 $e_Q(u)=e(u/Q)$。取 $m_0=0$ 时两个有符号频率未必相等，不能只保留 $d=d',j=j'$。

### 2.1　保留实相位的完成

当 $m_0\ne0$，(3) 的绝对值至多
$$
 \ll_* V\frac{(Q,Nm_0)}Q+
    \sqrt{Q(Q,Nm_0)}\,\sqrt\Lambda . \tag{4}
$$
将模 $Q$ 的逆元相位连同单位指示作有限 Fourier 展开，零加法频率用 Ramanujan 和。非零加法频率用 [Pascadi 引理 2.4 的合数模 Weil 界](https://arxiv.org/pdf/2611.34917#page=7)，完整和至多 $\tau(Q)\sqrt{Q(Q,Nm_0)}$。要证其余 Fourier 系数的绝对和只付 $\sqrt{\Lambda}$。

令 $\Theta=\max(1,|\vartheta|)$，有 $\Theta=o(V)$，因为 $2h>1+u+4\epsilon$。对 $0<|r|\le Q/2$ 考虑相位 $\vartheta V/s+rs/Q$。若 $|r|>C''Q\Theta/V$，导数单调，离整数的距离 $\gg |r|/Q$，一次导数检验给 $O(Q/|r|)$。这可由相邻相位差的单调性和对几何级数分部求和得到。余下非零 $r$ 有 $O(Q\Theta/V)$ 个，不用加 1。若 $\Theta=1$，逐个用 $O(V)$。否则二阶导数绝对值 $\asymp\Theta/V^2$，一阶导数为 $o(1)$。将一阶导数绝对值小于 $\sqrt\Theta/V$ 的段单列，长度 $O(V/\sqrt\Theta)$，其余两段各用一次导数检验，合计仍为 $O(V/\sqrt\Theta)$。将这些界相加除以 $Q$，就得 $O(\log(2Q)+\sqrt\Theta)$，证明 (4)。

### 2.2　整除、重复与箱数

固定 $g,c$ 后，每对非零整数 $a_1,a_2$ 的表示数至多 $\tau(|a_1|)\tau(|a_2|)$，因为 $X_2\mid a_1,\ X_1\mid a_2$。每个表示至多落入一个箱。$m_0=0$ 的费用直接用 $V$，合计 $\ll_*\sum_{g,c} VP_c\ll_* VUT$。

当 $m_0\ne0$，
$$
 (Q,m_0)\le(gc,m_0)(X_1,j)(X_2,j')
           \le(gc,m_0)(a_1,a_2).
$$
两个去掉 $gc$ 后的公因子互素，且都同时整除 $a_1,a_2$。这里没有假定 $gc$ 与 $X_1 X_2$ 互素。再用 $(Q,N)\le(d,N)(d',N)\le N^{2\epsilon}$。由
$$
 \sum_{0<|a_1|\ll P_c}(a_1,m_0)\ll_* P_c,\qquad
 \sum_{0<|m_0|\ll P_c/J}(gc,m_0)\ll_* P_c/J
$$
知固定 $g,c$ 时在**所有箱合计**有
$$
 \sum_{m_0\ne0}(Q,Nm_0)\ll_* N^{2\epsilon}P_c^2/J,\qquad
 \sum_{m_0\ne0}\sqrt{(Q,Nm_0)}\ll_* N^\epsilon P_c^2/J .
$$
这两处左侧都对实际同箱表示求和。第二式先逐项提出 $N^\epsilon$，再用 $\sqrt{(Q,m_0)}\le(Q,m_0)$。由于 $Q\asymp U^2/(Gc)$，(4) 两项对全部 $g,c$ 和同箱表示求和，分别至多
$$
 \ll_* \frac{N^{2\epsilon}VT^2}{J},\qquad
 \ll_* \frac{N^\epsilon U^3 T^2}{G^{3/2}J}\sqrt\Lambda .
$$
前者使用 $\sum_{c\ll B_0}c^{-1}$，后者使用 $\sum_{c\ge1}c^{-5/2}$。代入 (2) 可得本稿的核心估计
$$
 \boxed{\displaystyle
 \frac{|\Sigma|}{UV}\ll_*
 \sqrt{\frac{T GJ}{U}}+
 \frac{N^\epsilon T\sqrt G}{U}+
 N^{\epsilon/2}T\sqrt{\frac{U}{V\sqrt G}}\,\Lambda^{1/4}.} \tag{5}
$$
第一项来自两个比率完全相等，第二项来自比率不等时的零加法频率，第三项来自非零完成频率。保留全部 $j$ 才将第一项里的 $T$ 放进平方根。

## 3　参数与适用范围

以 $V\le D$ 放宽，(5) 中第一、第三、第二项依次平方后的指数至多
$$
 \begin{aligned}
 E_1&=\rho+\delta-h+\lambda+2\epsilon,\\
 E_2&=3u+\delta-2h-\rho/2+(1-h-\lambda)/2+6\epsilon,\\
 E_3&=\rho+2\delta-2h+6\epsilon.
 \end{aligned} \tag{6}
$$
忽略二进分段常数造成的 $O(1/Z)$。相比 [boxes.md (9)](../barrier/boxes.md)，即使仅取 $\lambda=1-h$，第一式也因联合频率而减少 $u+\delta-h$。降低 $\lambda$ 还能在两个约束之间分配剩余的实相位费用。

取 $g=q$，既允许 $d=a$，也允许 $d=ac_1$ 且 $c_1\le N^\epsilon$。于是 $u\le tx+\epsilon+O(1/Z)$，$\rho=z_1x+O(1/Z)$。用
$$
 r_0=.0006,\qquad \lambda=\min(1-h,h-\delta-r_0-\rho).
$$
第二个候选数总为正，因为 $\rho\le x/3+O(1/Z)$。故 $E_1\le-.00058$。$E_2$ 至多为以下两数的较大者
$$
 E_{2a}=3tx+1.5\delta+.5-3h+r_0/2+9\epsilon,\qquad
 E_{2b}=(3t-z_1/2)x+\delta-2h+9\epsilon .
$$
通常用 $z_1>t/2$，远端延伸行用 $z_1\ge.2445$。近端先取 $x\le h$ 后随 $h$ 递减，远端先取 $x\le1$ 再用 $h$ 的下限。$E_3<-.37$。其余有理端点如下。

|区域|$E_{2a}$ 上界|$E_{2b}$ 上界|
|---|---:|---:|
|近端 $.480<t\le.493$|$-.000517$|$-.03176225$|
|远端 $.444<t\le.452$|$-.01036$|$-.00141$|
|远端延伸到 $.4553$|$-.00046$|$-.00076$|
|近端 $h\ge.831$，平方根附近|$-.001867$|$-.02249975$|
|远端 $h\ge.94$，平方根附近|$-.06961$|$-.00416$|

这些量是平方后的上界。两项相加前都已有固定幂余量，光滑化与删去大公因子只剩 $N^{-\epsilon+o(1)}$，故取 $.000004$ 即得 (1)。这里 (6) 的有效性还允许一般 $d$ 及预选公因子，不要求步长为半素数。把步长约束置于固定二进段即可，$\lambda$ 只按该段的 $G$ 选取。

## 4　最短端的局限

忽略所有辅助误差，仍有
$$
 \max(E_1,E_2)/2\ \ge\ (E_1+2E_2)/6\
   \ge\ u-h+(1+3\delta)/6. \tag{7}
$$
故即便连续调节公因子及箱宽，只靠 (5) 在最高模数、$d=a$ 时，必须有
$$
 t<(h-(1+3\delta)/6)/x .
$$
在 [central.md §1](../barrier/central.md) 的两个最短极限位置，近端上限为 $4837/9804$，远端为 $5467/12000$。在 $t=.5$，对应的右端幂缺口至少为 $13/2400$ 及 $533/12000$。这只是当前估计表达式的不足。不能从 (7) 推出实际指数和大，也未说明最难的高模系数在真实输入上有多少质量。

## 5　嵌入真实权及其代价

取 [boxes.md §1](../barrier/boxes.md) 的 $w$，即 $H_0=\log Z,\ z=N^{1/H_0^2},\ \theta=H_0^2/Z$，
$$
 w(b)=\prod_{p\mid b,\ p\ {\rm prime}}\omega_p,\qquad
 \omega_p=0\ (p\le z),\quad \omega_p=1-p^{-\theta}\ (p>z).
$$
在本节假设系数至多为固定次对数幂。由
$$
 w(b)=\sum_{c_1\mid b}\gamma_{c_1},\quad
 \gamma_{c_1}=\mu^2(c_1)\prod_{p\mid c_1}(\omega_p-1),\qquad
 \sum_{\substack{c_1\mid b\\ c_1>N^\epsilon}}|\gamma_{c_1}|
 \le e^{-\epsilon H_0^2}\tau(b)^2
$$
及 [boxes.md (4)](../barrier/boxes.md) 的固定约数矩，截断只付 $O_A(W/Z^A)$。保留的 $d=ac_1$，$g=q$，每个 $d$ 至多约数次表示。$c_1$ 可与 $pq$ 共享素因子，(5) 不要求 $d$ 平方自由。于是得到 (1) 所述的带 $w(b)$ 版本。

为了在一条真实素数比较式里应用该结论，**重新选截点** $Y=R^{.19}/4$，标记上限仍取 $P=R^{1/3}$。取 $\phi(d)=\Phi(d/Y)$，$0\le\Phi\le1$，在 $[0,1]$ 为 1、在 $[2,\infty)$ 为 0，令 $u_*(d)=1-\phi(d)$。设 $p_*$ 是 $m=ab$ 中不超过 $P$ 的最小素因子，有标记时写
$$
 K_*(a,b)=1+1_{p_*\mid a}\phi(a/p_*)-1_{p_*\mid b}\phi(b/p_*),
$$
无标记时取 1。因为 $l/P>4Y^2$，对平方自由 $m\in I$ 仍有
$$
 \frac12\sum_{ab=m}\mu(a)u_*(a)u_*(b)K_*(a,b)
 =1_{m\ {\rm prime}}-\sum_{d\mid m}\mu(d)\phi(d).
$$
证明同 [boxes.md (3)](../barrier/boxes.md)，有标记时用 $\phi(d)\phi(m/(p_*d))=0$ 及 $\phi(d)\phi(p_*d)=\phi(p_*d)$。无标记半素数只有基项。乘回 $w$，非平方自由项至多来自 $p>z$ 的平方，按 $O(W/z+\sqrt R)$ 个整数和约数矩吸收。短和 $\sum\mu(d)\phi(d)$ 乘 $w(m)$ 展开后步长至多 $2YN^\epsilon<L$，完整均值消失，边界费用 $\ll_* DYN^\epsilon$ 有固定幂余量。窗口内素数的 $1-w(p)$ 也小于任意固定对数负幂。

对本稿各行的 $a=pq$ 和**任意** $b\in I/a$，都有 $p_*\le p$，$a/p_*\ge q>R^{.2}$，$b/p_*\gg R^{1-1.5t}\ge R^{.2485}$。故 $u_*(a)u_*(b)K_*(a,b)=1$。若 $\mathcal E$ 是本窗口表内各个适用集合之并，则
$$
 \sum_{p\in I,\ p\ {\rm prime}}\log p\,F(p)
 =\frac12\sum_{\substack{ab\in I\\a\notin\mathcal E}}
 \mu(a)w(a)w(b)u_*(a)u_*(b)K_*(a,b)\log(ab)F(ab)+O_A(W/Z^A). \tag{8}
$$
这里 $\mu(pq)=1$，直接用 (1) 带 $w(b)$ 的版本扣去整组有序分解。不允许把这一删除移植到原 $Y=R^{1/3}/4$ 的受限和。在本稿的新截点下，对三素数积 $pqr$，各素因子均远大于 $Y$，右侧未删项前的合并系数为 $-w(pqr)$。有序对 $(pq,r)$ 只占 $+w(pqr)/2$，还存在方向相反的分解。因而谈不上已经删除这些整数的全部贡献。

**被选区间确有三素数输入。** 仅用来检验质量，另取 $b=r$ 为素数。按 [central.md §1](../barrier/central.md) 的短区间计数，每个指数区域的个数为
$$
 (J+o(1))W/\log R,\qquad J=\iint \frac{dy\,dt}{y(t-y)(1-t)}.
$$
这里 $t$ 如表，$.2<y<t/2$，延伸行另有 $y\le t-.2445$。$r$ 端指数至少 $.499$，足以用 [Koukoulopoulos 引述的 Timofeev (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 模 1 情形。取 $1/(t(1-t))\ge4$，对 $y$ 积分给通常区域的 $\log((t-.2)/.2)$。延伸行精确对数为 $\log((t-.2445)(t-.2)/(.2445\cdot.2))$，再放松为 $\log((t-.2445)/.2)$。各段用左端最小值，得到近端第一行 $J>.01749$，远端两行合计 $J>.00684$，两种平方根区间各有 $J>.00321$。这些数不与 (8) 的带符号费用相加。

[oscillation_check.py](oscillation_check.py) 用整数和分数复核共轭频率、合数模公因子关系、参数端点和 $J$ 的下界。脚本不验证解析估计，也不计算某个真实目标的剩余费用。
