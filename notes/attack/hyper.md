# 标记素数的完整筛展开与三因子接近平衡的卷积层

2026 年 12 月 15 日。独立纸面推导，依赖 [Spectrum 中 (S2)、(S3)、(S7)](../pulse/Spectrum.md) 与 [Detuned 中 (D3)](../pulse/Detuned.md)，未形式核验。配套 [hyper_check.py](hyper_check.py) 仅复算有限恒等式和指数。本稿用 [spectral](spectral.md) 的一次谱估计与 [double](double.md) 的双 Poisson 变换，改动在标记 $P$ 上。大于允许装入 $d$ 的标记原本无法直接使用一次谱估计。这里将它精确展开，使过长的互补因子成为真正的自由整数变量，再对该变量使用异尖点公式。

## 1　输入、结果与边界

按 [uniform §1](../barrier/uniform.md) 记充分大偶数 $N$，合法窗口 $I=(l,R]$，$W=R-l\asymp H,\ l\asymp R,\ R\le3N/4$，
$$
 Z=\log N,\qquad h=\log_N H,\qquad x=\log_N\max(H,R),\quad
 \tau=x-h,\qquad \kappa=1+x-2h.
$$
近端 $R\le H$ 时取 $(\delta,\ell)=(.4945,.40849)$，远端 $R>H$ 时取 $(.498,.37124)$。令 $D=\lfloor N^\delta\rfloor,\ L=\lfloor N^\ell\rfloor$，取[实际 Rosser 系数](https://github.com/joodty/short-interval-chen/blob/main/PROGRESS-2026-12-14.zh.md#L1468)，
$$
 F(m)=\sum_{n\le D}c_n\sum_{\substack{v\mid n\\v>L}}\frac vn C_v(N-m),\qquad
 C_s(y)=\frac1s\sum_{j\bmod s}^{*}\mathrm e(jy/s)
       =\sum_{q\mid s}\mu(s/q)\frac qs 1_{q\mid y}.                 \tag{1}
$$
这里 $\mathrm e(t)=\exp(2\pi i t)$。$C_s=K_s$ 对平方自由 $s$ 成立。在后面的人工展开中 $s$ 未必平方自由，统一使用 (1)。

**估计。** 取 $a\asymp A=N^\alpha,\ b\asymp B=N^\beta,\ e\asymp E=N^\theta$，$a,b$ 各自限制在相应二进段内的任意区间，$|\lambda_e|\le N^{o(1)}$。假设
$$
 \begin{gathered}
 h\ge.96,\quad .10\le\alpha\le.36,\quad
 .10\le\theta\le.36,\quad \beta\le.39,\quad
 \alpha+\beta+\theta=x+O(1/Z),\\
 \beta-\tau\ge.301,\qquad
 \theta+\delta-\beta+\tau\le 1.5h-.5x-.5005 .
 \end{gathered}                                                       \tag{2}
$$
则在上述输入下有某固定 $\nu>0$，对每个目标和窗口均有
$$
 \boxed{\displaystyle
 \sum_{aeb\in I}\lambda_e(\log(aeb)) F(aeb)\ll W N^{-\nu}.}            \tag{3}
$$
对数可去掉。小于 $O(1/Z)$ 的参数偏移不影响下文的严格余量。式 (3) 对 $e$ 有任意权，既不要求 $e$ 与 $N$ 互素，也不要求是素数。$a,b$ 仍各要自由。本文未在最短窗口证明 (3)。

**应用到卷积对数。** 取 [identity §2](identity.md) 的 $X=\max(R^{.34},R/N^{h-.3475})$ 与 $U=1_{[1,X)}$。下表给出两组实际区间，指数都以 $R$ 为底。

|窗口|$h$|$\log_R e$|$\log_R a$|$\log_R b$|
|---|---|---|---|---|
|近端|$[.962,.989]$|$(.3102,.3108)$|$(.3400,.3404)$|$(.3487,.3499)$|
|远端|$[.986,.992]$|$(.3102,.3108)$|$(.3400,.3404)$|$(.3487,.3499)$|
|近端|$[.9884,.9889]$|$(.3298,.3300)$|$(.3328,.3330)$|$(.3369,.3375)$|

每行单独使用。令 $B_1,B_2$ 表示 $a,b$ 的区间指示，$M_0$ 为 $e$ 的区间指示。各区间都在 $[1,X)$，由 $h\cdot .3499<.3475$，在远端增加 $x-h$ 也只会放宽这个限制。前两行有 $e<a<b$ 且互不重叠，第三行也一样。对前两行有 $\beta-\theta\ge .0379 x+O(1/Z)$，第三行则有 $.0069 x+O(1/Z)$。由
$$
 \beta-\theta\ \ge\ \delta+.5005+1.5x-2.5h
$$
检查 (2)，近端用 $x=h$，远端最坏用 $x=1$。每行对 (2) 均有严格余量。

取 $U_0=U-B_1-B_2$，则在 $m\le R$ 上 $\log_*U$ 的含 $B_1*B_2$ 的二次项为 $-U_0^{*-2}*B_1*B_2$，由形式卷积对数的展开直接得到。更高次同时含这两项的部分为空，因为 $2\inf\log_R a+\inf\log_R b>1$。对 $e$ 所取区间，$U_0^{*-2}(e)=(\mu*\mu)(e)$，定义
$$
 Q=-\big(M_0\cdot(\mu*\mu)\big)*B_1*B_2.
$$
点乘 $\cdot$ 只限制 $e$。按二进段使用 (3)，可在 [identity 式 (5)](identity.md) 的右边把 $\log_*U$ 换为 $\log_*U-Q$，误差 $O(WN^{-\nu/2})$。不引入 $X$ 光滑区外的整数。若 $p<q<r$ 为相异素数且按该行分别落在 $e,a,b$ 的区间内，乘积在 $I$ 中，则 $Q(pqr)=2$，恰好消去 $\log_*U$ 的系数。由 $X^2<l$，这时任意二因子积都超过 $X$，不存在其他配法。

各行固定 $p,q$ 后，$r\in I/(pq)$ 的整个区间都落在所取 $b$ 段，端点有固定余量。其长度 $\gg (R/(pq))^{.8}$，可用 [Timofeev 的短区间结论，见 Koukoulopoulos (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 的模 1 情形，较长时取右侧固定比例。再用素数倒数和，得这些相异三素数的无符号 $\log m$ 质量为 $\gg W$。消去的是一组包括这些三素数的**完整卷积项**。对更高合数的权也有改变。尚未单独估出把 $a,b$ 都限制为素数的和。

## 2　标记条件和通用费用

原系数分为基筛与标记上筛。后者写 $n=P n_0$，$P$ 是基筛截点以上、至多 $N^{.346+o(1)}$ 的单颗标记素数，$P\nmid N$，$n_0$ 平方自由且 $(n_0,N)=1$，每颗因子指数 $\le.095+o(1)$。固定 $n_0$ 后，系数为 $-\mu(n_0)/2$ 乘标记及行筛条件。所需的两点如下。

1. 依次取 $P$ 和 $n_0$ 的降序素因子，除 $P$ 本身外，当前前缀乘当前素数至多 $N^{\delta+o(1)}$。基筛也有同一性质。理由见 [spectral §2 (3)](spectral.md)。任意删掉一部分非标记因子仍成立。
2. $P$ 的素性和 $P\nmid N$ 暂时拿掉后，其余条件对固定 $n_0$ 是区间条件。行级别 $\lfloor D/P\rfloor+1$ 与其立方根向上取整的截点都随 $P$ 单调不增，再与固定基筛截点取小不变。每个奇前缀检查都是对级别的下界。另有标记本身的区间以及 $v>L$ 的下界。参见[实际行定义的说明](whole.md) §2。这里需要区间性，不能任换成标记上的任意有界权。

由 (1) 直接有
$$
 \sum_{s\le D}|C_s(N-m)|\ll Z\tau(N-m)\ll N^{o(1)},\qquad
 \sum_{m\in I}|C_s(N-m)|\ll W\tau(s)/s\quad(s\le D).                 \tag{4}
$$
第二式按 $q\mid s$ 计倍数，利用 $s\ll W$。原和先在 $a,b$ 边界以相对宽度 $N^{-\epsilon}$ 光滑化，窗口内侧留宽 $WN^{-\epsilon}$。由 (4) 和每个边界整数的倍数计数，总费用 $WN^{-\epsilon+o(1)}$。记含对数的窗口权为 $\psi(t)$。光滑的 $a/A,b/B$ 权各固定阶导数 $\ll_i N^{i\epsilon}$，$\psi^{(i)}\ll_i Z(N^\epsilon/W)^i$。以下 $\ll_*$ 容许 $N^{O(\epsilon)+o(1)}$，$\epsilon$ 待最后选取。

令
$$
 \rho=.0002,\qquad p_*=\beta-\tau-\rho,\qquad
 T=N^{p_*},\qquad T_1=N^{p_*-.00005},\qquad \lambda=.00001 .        \tag{5}
$$
于是 $p_*\ge.3008$。基筛及 $P\le T_1$ 的标记筛放到第 4 节。以下只看 $P>T_1$。此时 $v\mid P n_0,\ v>L$ 必有 $v=P v_0$，$v_0\mid n_0$，因为 $n_0\le D/T_1<L$。写 $r_0=n_0/v_0$，系数中的 $v/n=1/r_0$。

先补进 $P\mid N$ 的标记素数，补项满足 (4) 的第二式，按 $P\mid N,\ v=P v_0$ 求和至多 $W N^{o(1)}/T_1$。对 $P\nmid N$ 而 $P\mid e$ 的项，$C_P(N-aeb)=-1/P$，且 $P$ 与 $v_0$ 互素。固定 $m$ 后 $P\mid m$，枚举约数，按 (4) 的第一式求 $v_0$，故这部分也只花 $W N^{o(1)}/T_1$。在补项中同样只保留 $(P,e)=1$，补项的绝对值界不变。

令 $f=(e,v_0)$。对原标记素数且 $(P,e)=1$，有
$$
 C_{P v_0}(N-aeb)=\frac{\mu(f)}f C_{P v_0/f}(N-aeb).
$$
将右边作为所有整数 $P>T_1$ 的延拓，仍保留 $(P,e)=1$。记 $P_{\max}$ 为标记上端整数。因 $T_1>\sqrt{P_{\max}}$，对标记段内每个整数 $P$，
$$
 1_{P\ {\rm prime}}=
 \sum_{\substack{u w=P\\P^+(u)\le\sqrt{P_{\max}}}}\mu(u) .           \tag{6}
$$
$u=1$ 包括在内。全部展开后不另要求 $u,w,n_0$ 两两互素，也不要求 $P$ 与 $N$ 互素。每一项使用
$$
 s=u w v_0/f,\qquad (s,e)=1,\qquad
 \frac{\mu(u)\mu(f)}{r_0 f}\, C_s(N-aeb)                              \tag{7}
$$
并乘固定标记行的系数及原变量权。$s$ 可能含素数幂。

下面三个截断均在绝对值下进行。

* $f>N^\lambda$ 时，固定 $m$，有 $f\mid e\mid m$。枚举 $s$ 后，$uw v_0=sf$ 的表示为约数次，$r_0$ 只付调和和。由 (4) 第一式总费用 $\ll WN^{-\lambda+o(1)}$。
* $(e,N)>N^\lambda$ 时，只需估这些公因子的倍数 $m$。按 (4) 第一式和上面的重数，同样得 $\ll W N^{-\lambda+o(1)}$。
* 令 $s_N$ 为 $s$ 中仅含 $N$ 的素因子的最大约数。$s_N>N^\lambda$ 的费用由 (4) 第二式得到 $\ll W N^{-\lambda/2+o(1)}$，因为
$$
 \sum_{\substack{b\mid N^\infty\\ b>N^\lambda}}\frac1b
 \le N^{-\lambda/2}\prod_{p\mid N}(1-p^{-1/2})^{-1}
 = N^{-\lambda/2+o(1)}.
$$
这里若要让 $w$ 在第 3 节自由，最后一条只在 $w\le T_1$ 上用。$w>T_1$ 时仅截去 $(u,N)>N^\lambda$，它是 $s_N>N^\lambda$ 的子集，不保留任何涉及 $(w,N)$ 的筛选。第二式的应用中可按 $m$ 的约数次数吸收 $e$，再对 $f$ 付调和和，因 (7) 仍有 $1/f$。

## 3　$w>T_1$ 时同时完成 $a,b$

### 3.1　留下恰当的整数模数集

固定 $e,r_0,f,v_0,u$。令 $c=u v_0/f$，则 $s=cw,\ (c,e)=1$，$\mathfrak q=ce$ 满足
$$
 (N,\mathfrak q)\le N^{2\lambda}
$$
因为 $(v_0,N)=1$。对 $w$ 唯一的算术限制是 $(w,e)=1$，另有一个区间。取二进 $w\asymp P,\ c\asymp C,\ V=CP$。该区间可在相对宽 $N^{-\epsilon}$ 内向内光滑化，过窄则整段舍去。此处无须固定 $e$ 后为每个 $w$ 付一个整数误差。原区间端点只依赖 $u,n_0,v_0$ 和各尺度，$f$ 可先额外枚举所有 $f\mid v_0$。对每个 $m$ 吸收 $e\mid m$ 的重数，按 (4) 第二式和 (7) 逐项估计，$1/(r_0 f s)=1/(u w n_0)$。对固定 $u,n_0,v_0$ 的每个边界，$\sum_w1/w\ll N^{-\epsilon}+1/P$，再对 $u,n_0$ 调和求和。费用 $\ll W N^{-\epsilon+o(1)}$。

对 $a,b$ 两次 Poisson。写 $S(m,n;s)=\sum_{z\bmod s}^{*}\mathrm e((m\bar z+n z)/s)$。完全变换恰为
$$
 \sum_{a,b\bmod s} C_s(N-eab)\mathrm e((ja+kb)/s)
  =S(N,jk\bar e;s)=S(N\bar e,jk;s).                                 \tag{8}
$$
第一式由 (1) 展开并对 $a$ 正交，第二式只需 $e$ 是单位。这里允许 $j,k,N$ 任意，允许 $s$ 非平方自由。若用未扣均值的同余指示，(8) 就不成立。

略记两个自由整数的光滑权为 $g_1,g_2$，$w$ 权为 $g_0$。从 (8) 得出 $w$ 的和
$$
 \sum_{(w,e)=1}\frac{g_0(w/P)}{e s^2}
 \sum_{j,k\in\mathbb Z}S(N\bar e,jk;s)
 \int_I\psi(t)\int_0^\infty g_1(y)g_2(t/(eAB y))
 \mathrm e\left(-\frac{jAy+k t/(eAy)}s\right)\frac{dy}y\,dt.         \tag{9}
$$
这里暂未乘外面的 $1/(r_0 f)$ 与有界系数。换元前分部积分可限
$$
 |j|\ll (R/W) V N^{2\epsilon}/A,\qquad
 |k|\ll (R/W) V N^{2\epsilon}/B.
$$
约定光滑权阶数足够高，尾部任意幂小。

**轴项。** 当 $jk=0$ 时，$|S(N,0;s)|\le (N,s)$，不能在人工项上直接写成 1。对 $s\asymp V$ 有 $\sum_s(N,s)\ll V N^{o(1)}$。固定 $s$ 后 $u,w,v_0/f$ 只有约数次选法。对 $e,r_0,f$ 调和求和，轴项相对 $W$ 的费用至多
$$
 \ll_* \frac1V+N^\tau\left(\frac1A+\frac1B\right).
$$
$V\gg L/N^\lambda$，$\alpha\ge.10,\ \tau\le.04$，故有固定余量。

### 3.2　实相位及 Bessel 变量

固定 $t\in I$，将非零频率按符号和二进分开，
$$
 |j|\asymp J=(R/W)(V/A)N^{-u_1},\qquad
 |k|\asymp K=(R/W)(V/B)N^{-u_2},\qquad u_i\ge-O(\epsilon)-o(1).
$$
设
$$
 Y_*=\frac{\sqrt{NJK}}{V\sqrt e},\qquad
 z=\frac{4\pi\sqrt{N|jk|}}{s\sqrt e},\qquad
 Y_*^2\asymp N^{\kappa-u_1-u_2},\quad
 s_*=\max(0,\tau-(u_1+u_2)/2).
$$
在 (9) 的内积分中两项尺度为 $N^{\tau-u_i}$。若较大者超过 $N^{C_1\epsilon}$，取 $C_1$ 为充分大的固定常数，则只需同号且尺度可比，其他情况由分部积分消去。此时抽出
$$
 \mathrm e\left(-\operatorname{sgn}(j)\frac{2\sqrt{|jk|t/e}}{s}\right)
 =\exp\left(-i\operatorname{sgn}(j)\sqrt{t/N}\,z\right).
$$
抽出后剩余权关于 $j/J,k/K,w/P$ 的各固定阶导数皆 $\ll_* N^{-s_*/2}$。详细地，令 $y=y_0 v$，$y_0=\sqrt{t|k|/(eA^2|j|)}\asymp1$，以 $\sqrt v-1/\sqrt v$ 为新变量。余相位为此变量的平方乘尺度 $N^{s_*}$。在 $N^{-s_*/2}$ 内直接估计，其余按二进段分部积分，参数导数产生的任意固定次相位因子可由多作固定次分部积分抵消。若两项尺度都小，则无需抽出振荡，直接微分得到同一界。

将 $w/P$ 用 $j/J,k/K,z/Y_*$ 表示。把 $V/s$ 与 $g_0$ 均留在该权中，作紧盒上的光滑 Fourier 分离，容许为谱变换多取固定阶导数。代价 $\ll_* N^{-s_*/2}$。对每个分离项，把 $j,k$ 两列按 $n=|jk|$ 合并，得到长度 $O(JK)$、点值 $\ll_*1$ 的数列，重数只用约数界。$w$ 仅通过 $z$ 进入测试函数。

### 3.3　单指标 $N$ 无须与层互素

[Pascadi 引理 3.2、命题 3.5](https://doi.org/10.1017/fmp.2026.10025) 在层 $\mathfrak q=e c$、尖点 $\infty,1/c$ 给出
$$
 \frac{S(N\bar e,jk;cw)}{cw}
 =\sqrt e\,
  \frac{S_{\infty,1/c}(N,jk;cw\sqrt e)}{cw\sqrt e}.
$$
恰好遍历 $(w,e)=1$，不需要 $(w,cN)=1$。这里支付的 $\sqrt e$ 不能漏掉。由 [Detuned (D3)](../pulse/Detuned.md) 及小参数粗界，Bessel 变换费用 $\ll_*1/Y_*$，谱长平方 $\ll_*T_{\rm sp}^2=\max(1,Y_*^2)$，更长处快速衰减。用到 $\sqrt{t/N}\le\sqrt{3/4}$。

在第一个尖点对固定指标 $N$ 用 [Spectrum (S3)](../pulse/Spectrum.md)，第二个尖点对 $n=|jk|$ 用 (S2)，以 Cauchy 相乘。无需此处的层与 $N$ 互素。对固定 $e,c$ 的 (9) 除以 $W$，每个频段至多
$$
 \ll_* \frac{N^{-s_*/2}}{e V}\sqrt e\,\frac{\sqrt{JK}}{Y_*}
 \left(T_{\rm sp}^2+\frac{\sqrt{N(N,\mathfrak q)}}{\mathfrak q}\right)^{1/2}
 \left(T_{\rm sp}^2+\frac{JK}{\mathfrak q}\right)^{1/2}.              \tag{10}
$$
其中 $JK/\mathfrak q=Y_*^2 P^2 c/N\ll Y_*^2 N^{2\delta-1}$，末根号 $\ll T_{\rm sp}$。最前面的尺度因子等于 $N^{-s_*/2}/\sqrt N$。固定 $f,r_0,c$ 时，$c=u(v_0/f)$ 只有约数次分解，$1/(f r_0)$ 付调和和。共取 $O(EC)$ 对 $e,c$。令 $\xi_*=\log_N(EC)$，有
$$
 \xi_*\le\theta+\delta-p_*+.00005+o(1)
        \le 1.5h-.5x-.50025+o(1).                                   \tag{11}
$$
后者正用到 (2)。令 $w_*=\max(0,\kappa-u_1-u_2)$，则 $s_*\ge \tau-(\kappa-w_*)/2$。由 $(N,\mathfrak q)\le N^{2\lambda}$，合计指数至多
$$
 \begin{aligned}
 &\xi_*-.5-\tfrac12s_*+\tfrac12\max(w_*,.5-\xi_*+\lambda)+\tfrac12 w_*\\
 &\quad\le\max\left(\xi_*+.5+.5x-1.5h,\;
               \tfrac12(\xi_*+.5-h+\lambda)\right)+O(\epsilon)+o(1)\\
 &\quad\le -.00012+O(\epsilon)+o(1).
 \end{aligned}
$$
第一行用 $w_*\le\kappa+O(\epsilon)+o(1)$，第二个最大值支用 $x\ge h$。这完成 $w>T_1$ 的估计。

## 4　剩余标记和短互补因子

这里合并两类。第一类为基筛及原标记 $P\le T_1$，$n,v$ 仍如 (1)。第二类为 (7) 中 $w\le T_1$，$s$ 可能含素数幂。先将第一类的 $v$ 也记为 $s$，$r_0=n/v,\ f=1$。展开 $C_s$ 中的 $q\mid s$，固定 $r_1=s/q$，外付 $\mu(r_1)/r_1$。在非零项上 $r_1$ 平方自由，$q$ 本身不一定如此。

### 4.1　均值与 $N$ 的公共因子

对 $b$ 作 Poisson。零频在各 $q$ 之间先合并。固定 $e,a,s$，$C_s(N-aeb)$ 关于 $b$ 的均值为
$$
 1_{s\mid ea}\,C_s(N),
$$
直接由 (1) 的原始加法特征可知。第一类 $(s,N)=1$ 且平方自由，故 $|C_s(N)|=1/s$。即使只用 $s>L$ 和 $s\mid ea$ 的约数次数，费用也至多 $W N^{o(1)}/L$。第二类 $(s,e)=1$ 且 $s>L/N^\lambda>A$，实际 $a<s$，故零频恒为零。

对非零频，固定 $g=(ea,q)$，若 $g\nmid N$ 原同余无解，含其均值也为零。否则 $g\mid N$，第二类 $g\mid s_N\le N^\lambda$，第一类 $g=1$。置
$$
 q'=q/g,\quad N'=N/g,\quad a'=ea/g,\quad t'=t/g,\quad W'=W/g.
$$
则 $a'$ 是模 $q'$ 的单位，目标同余为 $a'b\equiv N'\bmod q'$。在未分离前固定的 $g$ 只需 $N^{o(1)}$ 种。变量 $a'$ 上的权允许任意，$g\mid ea$ 保留，$a,e$ 的表示至多约数次。原来的 $\psi(t)$ 变为 $\psi(gt')$。

每个非零频率的形式为
$$
 \frac1{a' q'}\int \Psi_{a'}(t')\,
 \mathrm e\!\left(\frac{jN'\overline{a'}}{q'}-\frac{j t'}{a' q'}\right)dt',
 \qquad 0<|j|\ll J N^{2\epsilon},\qquad J=\frac{U_* V'}{W'},
                                                                         \tag{12}
$$
其中 $a'\asymp U_*=AE/g,\ q'\asymp V'=N^\sigma$。$b$ 截断在固定 $t'$ 后只依赖 $a'$，可吸入外层。频率截点的代价由尺度 $W'$ 下的分部积分控制，因 $W\le O(R)$。从这里起每个固定 $g$ 的费用先相对 $W'$ 计，最后用 $W'\le W$。

### 4.2　分出 $q'=cd$

第一类按 [spectral §2](spectral.md) 处理，仍在 $q'$ 中的标记先入 $d$，随后降序尝试其他素因子。第二类注意 $q'\mid s=uw(v_0/f)$。按固定顺序从 $w,u,v_0/f$ 中分给 $q'$ 所需的各素数幂，例如先取 $(q',w)$，再从余量中取与 $u$ 的最大公因子，最后取剩余。规定 $d$ 先吸收 $q'$ 中来自 $w$ 的整个部分及所有尚未吸收的 $N$ 支持部分。此时
$$
 d\le T_1 s_N\le N^{p_*-.00004}.
$$
再试 $u$ 剩余的素数，最后按降序试来自 $v_0/f$ 的素数。两类都以乘入后 $d\le T$ 为准，拒绝的因子放入 $c$。

令 $c\asymp C=N^\gamma,\ d\asymp P,\ CP=V'$。则 $(c,N)=1$ 且
$$
 \sigma-p_*\le\gamma\le \max(0,.519-p_*)+o(1)\le .2182+o(1).          \tag{13}
$$
若没有拒绝，$c=1$。若最后拒绝的是普通行素数，拒绝以前 $cd$ 乘该素数的平方至多 $N^{\delta+o(1)}$，因为所用来自 $u,w$ 的部分的总乘积不超过原标记 $P_{\rm mark}=uw$，第 2 节的前缀比较是数值不等式，在合数标记上也按原条件保留。拒绝时旧 $d$ 乘该素数超过 $T$，故最后的 $c\le N^{\delta-p_*+o(1)}$。若最后拒绝的是来自 $u$ 的素数，旧 $d>N^{p_*-.173-o(1)}$，当时加入 $c,d$ 的全部因子都来自 $u,w$，乘积不超过 $N^{.346+o(1)}$。故 $c\le N^{.519-p_*+o(1)}$。这里用到 $v_0/f$ 原本与 $N$ 互素。

### 4.3　权分离，包括合数标记的重合素数

为使所需代价独立于最后选择的光滑化宽度，先舍去不同素因子过多的项。第一类取 $n$，第二类取 $n=u w n_0$，均有 $n\le D$。若 $\omega(n)>\xi Z/\log Z$，按 (4) 及每个 $m$ 的分解次数，费用至多
$$
 WN^{o(1)}\!\!
 \sum_{\substack{n\le D\\\omega(n)>\xi Z/\log Z}}\frac{\tau(n)^{C_2}}n
 \ll W N^{-\xi/2+o(1)} .
$$
因为 $r_0 f s=n$，每份表示数至多固定次约数函数。末步在 Euler 乘积中给每个出现的素数乘 $\sqrt Z$，局部非空幂次和 $O_{C_2}(1/p)$。上述舍弃可在 $b$ 变换前进行，未舍去的整份 $C_s$ 保持原均值计算。

第二类还须保留 $(e,s)=1$。用 [double §3.1](double.md) 的染色方法，在任何秩分离前，$e$ 的素因子全红，$s$ 的素因子全蓝，乘 $2^{\omega(e)+\omega(s)}$ 后取平均，重合时自动为零。$f\mid e$ 保留在 $a,e$ 侧。由于 $f\mid v_0$ 且 $v_0$ 平方自由，$f\mid e$ 和 $(e,s)=1$ 等价于所需的 $f=(v_0,e)$ 以及 $(uw,e)=1$。$g\mid ea$ 同样保留在外侧，$(a',q')=1$ 在 (12) 的平方内保留。其余涉及 $e$ 的限制均为 $e$ 或 $a,e$ 侧的单独限制。

下述细节用于排除将重合素因子误当互素的风险。固定 $f,r_0,r_1,g$，第二类再固定 $s_N$ 及 $q'$ 的 $N$ 支持部分，这种固定的可能数为 $N^{o(1)}$，因对任意 $\eta>0$，$N$ 支持的 $\le N$ 的整数个数至多 $N^\eta\prod_{p\mid N}(1-p^{-\eta})^{-1}$。按 $n$ 的**不同**素数降序标位置，每处标明其是否出现于 $c,d,u,v_0/f,r_0,f,r_1,g$。$n_0$、$u$、$r_1$ 均平方自由，$w$ 的幂次允许任意。$c,d$ 各侧只用各自的有序不同素数表填回对应位置。同一位置出现多次要作相等检验，异位置严格排序。每个位置的 $w$ 幂次由
$$
 v_p(w)=v_p(c)+v_p(d)+v_p(g)+v_p(r_1)-v_p(u)-v_p(v_0/f)
$$
恢复。非负性及优先分配 $w$ 的规则都是局部整数比较，可以用两侧幂次的加法比较实现。更明确地，按每种位置标记，从 $q'$ 的幂次 $b'=v_p(c)+v_p(d)$ 中优先取 $w$ 份后，余量
$\max(0,b'-v_p(w))$ 只取决于该位置的固定标记。随后分给 $u$ 及 $v_0/f$ 的各份也已确定，各至多一份。给这两份额外记录接受或拒绝，全部拒绝数恰等于 $v_p(c)$。未拒绝部分全入 $d$。允许两侧同时含同一素数。

每位置只需固定种类的标签，$\omega(s)$ 也可由出现于 $c,d,g,r_1$ 的位置数恢复。其余判定为逐位置条件或两侧乘积比较，包括 $u,w$ 范围、标记 $uw$、$v>L$、行条件、贪心各步的当前 $d$ 与阈值。所有依赖素数的幂次都由各侧值的乘积或商表示，商可交叉相乘。按 [spectral §2](spectral.md) 的秩比较，每次付 $O(\log N)$，总付 $N^{C_3\xi+o(1)}$，固定的 $C_3$ 不依赖 $\xi,\epsilon$。第一类只需原稿更简单的标记。分离单项为 $c,d$ 两个单变量权，保留 $(c,N)=1$ 及全部二进尺度。没有把 $w$ 逐值取绝对值，也没有枚举素因子排列。

### 4.4　谱估计与第二次完成的零频

由 (12) 得
$$
 \eta_*=\log_N J=\sigma+\tau-\beta+O(1/Z),\qquad
 \eta_*-\gamma\le-\rho+O(1/Z).
$$
于是 [spectral §3–7](spectral.md) 的计算适用，使用 $(N',W',t')$ 和 $(U_*,V')$。为避免依赖额外的 $3\eta_*<\sigma$，这里给出关键的归一和零频改进。

固定 $t'$，对 $a',d$ 用 Cauchy，平方后相对于 $(W')^2$ 的分母为 $U_* P C^2$。扩充到两个自由整数，内层保留 $(a',cd)=1$。两份 $c_i$ 的最大公因子 $\asymp G$，$q_0=[c_1,c_2]\asymp C^2/G$，对数 $O(C^2/G)$。差频 $k=(j_1 c_2-j_2 c_1)/(c_1,c_2)$ 长度 $\ll_* K_0=JC/G$，重数 $\ll_*1+JG/C\ll_*G$，$k=0$ 时重数 $\ll_* JG/C$，所以零差费用 $\ll_* J/C$。

对非零 $k$，如 [spectral (8)](spectral.md) 对 $a'$ 再完成，得到 $S(N'k,j';dq_0)/(dq_0)$ 和相应积分。$j'=0$ 时先用
$$
 \sum_{d\asymp P}(d,N'k)\ll_*P,\qquad
 \sum_{0<|k|\ll_* K_0}(q_0,k)\ll_*K_0.
$$
$(q_0,N')=1$，乘回对数、重数和除数得
$$
 \ll_* \frac{G K_0}{G P q_0}\ll_* \frac J{V'}.
$$
这比逐个用 $(q_0,k)\le |k|$ 更合适。

双非零段的两实相位尺度照旧，因为 $t'/W'=t/W$。谱长平方的上端同样不变，因为 $N'/W'=N/W$。在 [spectral (10)](spectral.md) 中有 $P^2q_0/N'\ll N^{2\delta+\lambda-1}=o(1)$，可用原 (S7)，层 $q_0$ 与 $N'$ 互素。其余只将 $1/\sqrt N$ 换成 $1/\sqrt{N'}$，至多多付 $N^{\lambda/2}$，谱矩中的 $\sqrt{N'}$ 可放大到 $\sqrt N$。因此平方总指数至多
$$
 \max(2\gamma+.5+.5x-1.5h,\ \gamma+.25-.5h)
      +\lambda/2+O(\epsilon)+o(1)
 \le -.00359+O(\epsilon)+o(1).
$$
末步用 $\gamma\le.2182+o(1),\ x\le1,\ h\ge.96$。零差的 $-\rho$ 也有固定余量。先取充分小 $\epsilon$，再取充分小 $\xi$ 使分离费用小于开方后的余量。$r_0,f,r_1$ 只付调和和，其他已列的光滑化与舍弃费用在分离前各自处理。这证明 (3)。

## 附录 A　保留一整列频率，最短近端也覆盖均衡位置

本附录是独立于 (2) 的另一条推导。它要求三个因子都自由，外加一个很小的任意权乘子。使用 [cubic 式 (1)–(3)](cubic.md) 的定义和同一卷积项，有以下**可替换的两行**，不需要标记素数的额外限制。

|位置|原分母 $d_v=\log_N v$ 上限|$\theta$，即 $Y_v=N^\theta$|
|---|---:|---:|
|全部近端 $h\ge.817$|$.4245$|$.020$|
|全部近端 $h\ge.817$|$.4355$|$0$|

这里 $d_v>\log_N L$。与原表相交处仍可取最大 $\theta$，每个 $v$ 只用一个 $Q_{Y_v}$。在新两行中，对 $X$ 光滑区的相异三素数或含重素数的三素数均无额外大小条件。特别可以取三指数分别在 $.331,.333,.336$ 附近、以 $R$ 为底的紧内盒。这里 $X\ge R^{.34}$。该结论在最短近端 $h=.817$ 仍有效。它只估计带符号的整项，不能单独限制三个变量为素数。

### A.1　改变 [Triple (T7)](../pulse/Triple.md) 的平方次序

沿用 [Triple](../pulse/Triple.md) 的局部符号，乘积尺度 $X_T=R$，窗口长尺度 $W$，$\mu=x,\ \zeta=\tau$，Mellin 包 $T=N^\lambda$。此处 $\lambda$ 不再表示 (5) 的常数。把 $q$ 的尺度记为 $Q=N^d$，$q=q_0 y$，$y\asymp Y=N^s$，余积 $c\asymp C=N^\sigma$，$C U_1U_2U_3\asymp X_T$，$U_i=N^{u_i}$。令 $H_i=QT/U_i,\ B_T=H_1H_2H_3,\ \rho_T=2(d+\lambda)-x+\sigma$。取 $u_1=\max_i u_i$，
$$
 H_1=N^{\ell_1},\qquad \ell_1=d+\lambda-u_1.
$$
本文应用中 $\ell_1$ 有固定正下界，因近端 $d\ge.40849-o(1)$，$u_1\le\max(.34x,.3475)+o(1)$。这里和下文有 $O(\xi)$ 的小偏移，$\xi$ 为 [cubic §3](cubic.md) 的核修正截点指数，可选得充分小。

与 (T7) 的唯一区别是写 $j=|h_1|,\ n=|h_2h_3|$，**只合并后两列**，长度 $M=B_T/H_1$。每个固定 Fourier 模式，第一列权可以和 $q,c$ 权放在一起，第二列 $b_n$ 仍独立于 $q,c,j$，由约数界模长至多 $N^{o(1)}$。因此相对 $W$ 的费用，在 $N^{O(\epsilon)+o(1)}$ 以内归结为
$$
 \frac{N^{\rho_T}}{Q C H_1 M}
 \sum_{q_0,y,c,j} a_{q_0,y,c,j}
 \sum_{n\asymp M} b_n\,
 \mathcal K_q(\pm jn/c)\,
 \mathrm e\left(\mp\frac{3(X_T j n/c)^{1/3}}q\right).               \tag{A1}
$$
$\mathcal K_q$ 指 [Triple (T5)](../pulse/Triple.md) 中含常数修正的核，非单位自变量处取零。它区别于 (1) 中的 $C_s$。只有 $(cj,q)=1$ 需要保留，$a$ 上可以任意加这一条件。大包用 (T6) 与其后 Fourier 分离。小包 $T\le N^{10\epsilon}$ 时先按三个符号分成至多八组，(A1) 中的实相位换成 1，$j,n$ 可分别延长到 $N^{O(\epsilon)}H_1,N^{O(\epsilon)}M$，有项时用不小于 1 的实际长度。固定 Mellin 参数分离的权损失和舍去驻相的至多 $T^2$ 代价可吸收。

对 $(q_0,n)$ 使用 Cauchy，去掉 $b_n$。内层保留 $y,c,j$。以 $\mathcal J=[q,q']\ll QY$ 记完整周期，取两份标签 $(q_0,y,c,j)$ 和 $(q_0,y',c',j')$，则 (T8) 的第一条变成
$$
 \frac1{\mathcal J}\left|
 \sum_{n\bmod\mathcal J}
 \mathcal K_q(\pm jn/c)\overline{\mathcal K_{q'}(\pm j'n/c')}
 \right|
 \ll N^{o(1)}1_{q=q'}\frac{(q,jc'-j'c)}q.                           \tag{A2}
$$
若 $q\ne q'$，只出现一次的素数给零乘法主特征。若 $q=q'$，同一素数上两份缩放相等的充要条件为 $jc'\equiv j'c$，因为 $N$ 与 CRT 的 $\overline{q/p}^{\,3}$ 单位乘数相同。用局部二次矩即得 (A2)。对非零加法扭曲 $r$，仍为 $\ll N^{o(1)}\sqrt{\mathcal J(\mathcal J,r)}$。这只在 $p\nmid r$ 处使用 [Fouvry–Kowalski–Michel 推论 3.4](https://arxiv.org/pdf/1405.2293#page=18) 的秩 3 非零扭曲版本，允许两份仿射伸缩相同和第二份取共轭。$p\mid r$ 处不使用非零扭曲结论。

**重合比例不得只取 $j=j'$。** 固定 $q$ 后对所有 $j,c,j',c'$ 求和，令 $z_1=jc',\ z_2=j'c$，每个乘积至多约数次表示。故
$$
 \sum_{j,c,j',c'}\frac{(q,jc'-j'c)}q
 \ll_* H_1 C+\frac{(H_1 C)^2}{q}.
$$
对角 $z_1=z_2$ 给第一项，每个固定 $z_1$ 后按 $q$ 的约数计 $z_1-z_2$ 的非零倍数给第二项。

非零扭曲沿 $n$ 完成。实相位差为常数乘 $(n/M)^{1/3}$，常数绝对值仍 $\ll T$，因为 $H_1M=B_T$。故 [Triple (T9)](../pulse/Triple.md) 的费用为 $\ll_* \sqrt{QYT}/M$。这里是以 **$M$** 作除数。当 $M>\mathcal J$ 时也如此，因为零频已经在 (A2) 单独计过。由 Cauchy 时外层有 $O((Q/Y)M)$ 个标签，内层有 $O(Y C H_1)$ 个标签，代入以上零频和非零频后得到
$$
 \boxed{\displaystyle
 \ll_* N^{\rho_T}\left(
 \frac1{Y C H_1}+\frac1{Y Q}+\frac{\sqrt{QYT}\,H_1}{B_T}
 \right)^{1/2}.}                                                    \tag{A3}
$$
第一项相对于 (T2) 多一个 $H_1$ 除数，末项也多付 $H_1$。两处必须同时保留。

### A.2　近端统一选因子

记 $D_T=d+\lambda$。当 $\ell_1+\sigma\le d$，(A3) 的充分条件为
$$
 s+\ell_1>a_*=4D_T-2x+\sigma,\qquad
 s+2\ell_1<b_*=2x-2\sigma-3D_T                                    \tag{A4}
$$
且有固定余量。近端 $\lambda=O(\epsilon),\ u_1\ge(x-\sigma)/3+O(1/Z),\ \sigma\le\theta+3\xi+O(1/Z)$，所以 $\ell_1+\sigma<d$ 有固定余量。对每一行都先在 $v$ 中选因子 $y_0$，再取 $y=(q,y_0)$。因 $v/q\le N^\xi$，$s$ 的损失至多 $\xi$。以下先把 $d$ 换成 $d_v$，$\lambda$ 取 0，$\sigma$ 用 $\theta$ 作上界。对 $u_1$ 的实际值按上述上下界使用。记 $\ell_v=d_v-u_1,\ A_*=4d_v-2x+\theta,\ B_*=2x-2\theta-3d_v$。

若 $\ell_v\ge A_*+.0002$，取 $y_0=1$。末条有
$$
 B_*-2\ell_v\ \ge\ \tfrac83(x-\theta)-5d_v-O(\xi)-O(1/Z).
$$
若 $\ell_v<A_*+.0002$，从 $v$ 的非标记因子中累乘，指数首次达到 $A_*-\ell_v+.0002$ 就停止。每一步增加至多 $.095+o(1)$，而
$$
 B_*-A_*-\ell_v\ \ge\ B_*-2A_*-.0002 .
$$
可用非标记指数总量至少 $d_v-.346-o(1)$。所需余量的最坏数值如下，未计入 $O(\xi+\epsilon)+o(1)$。

|$d_v$ 上限，$\theta$|$\frac83(x-\theta)-5d_v$|$B_*-2A_*-.095$|$d_v-.346-(A_*-\ell_v)$|
|---|---:|---:|---:|
|$.4245,.020$|$.002833\ldots$|$.0575$|$.0715$|
|$.4355,0$|$.001166\ldots$|$.0165$|$.0695$|

第三列和前一列用 $x=.817$ 与最大 $d_v$，最后一列用
$2x-2d_v-\theta-.346-\max(.34x,.3475)$，同样最坏在 $x=.817$。故两种选择均有固定余量。固定 $w$ 和容斥项后 $v=q w$ 已定，$u_1$ 只取决于三列原始整数的二进尺度。该规则不依赖变换后的 $j,n$，满足 (A1) 的先后次序。

最后按 [cubic §3](cubic.md) 从 $K_v$ 换到 $M_q$，其中三个硬端点光滑化后分别取 $X/r_i$，$r_i$ 为该稿的容斥除数。它们与 $q$ 及 $c_*$ 无关。原 $e$ 只有 $e\le N^\theta$，合并后余积 $c_*=e r_1 r_2 r_3$，故 $\sigma\le\theta+3\xi+O(1/Z)$。把 $\log m$ 写为 $Z\cdot(\log m/Z)$，前者放入外权，后者满足 (T1) 的零阶界。各项与 $w$ 的总权代价及核修正尾同原稿。由 (A4) 得到 [cubic (3)](cubic.md)，第 2 节的精确系数计算不变，证得本附录两行。

## 附录 B　标记展开与三变量估计联用，近端分母到 $.445$

现在仍在全部近端。对
$$
 .4355<d_v=\log_N v\le.445
$$
的实际模数，另用
$$
 Q_{\rm one}(m)=
 \sum_{\substack{eab=m\\ e\le N^{.170},\ a,b<X}}1.                    \tag{B1}
$$
这一段若已采用 [cubic](cubic.md) 的无标记行，可将 (B1) 只用在**有标记**的段上。也可以只用在 $P>N^{.2985}$ 的标记段上，前段直接用三变量估计扣去更完整的卷积层。各段先分成互不相交的集合，不能在同一个 $v$ 上重复减去不同的修正项。

**结论。** 取上述整段、整段中的无标记部分、整段中的标记部分，或按 $P>N^{.2985}$ 划出的任一侧，记为 $\mathcal V$。有
$$
 \sum_{m\in I}Q_{\rm one}(m)(\log m)
       \sum_{v\in\mathcal V}A_v K_v(N-m)\ll_A W/Z^A                   \tag{B2}
$$
对每个固定 $A>0$ 成立。本节用到实际 $A_v$ 的标记因子权，未给出对 $P$ 逐个任意加权的版本。于是可在 [identity (5)](identity.md) 中对这些模数把 $\log_*U$ 换为 $\log_*U-Q_{\rm one}$。若三素数 $p\le q\le r<X$ 且 $p\le N^{.170}$，由 $N^{.340} X<l,\ X^2<l$，只有 $e=p$，另两个因子分别带 $q,r$。$q<r$ 时给 2，$q=r$ 时给 1，恰等于原系数。所有新项仍在 $X$ 光滑区。最短近端可取 $p,q$ 指数在 $.163,.325$ 附近，$r$ 由窗口决定，指数约 $.329$，三个指数均以 $N$ 为底。这些三素数不在 [double §2](double.md) 中最小素因子 $\le N^{.156}$ 的范围。

### B.1　短互补因子只要求支撑

取 $T_2=N^{.2985}$。先记一个直接推论。对任意平方自由、与 $N$ 互素、$v\le N^{.445}$ 且 $v>N^{.4355}$ 的层，若**每一颗素数**至多 $T_2$，则 (B2) 甚至允许任意 $N^{o(1)}$ 的 $A_v$。这次三个自由整数为 $e,a,b$，没有第四个余乘子。按 [cubic §3](cubic.md) 处理核差、端点和权分离，$e$ 取自己的上端 $N^{.170}$。各因子至少有固定正幂大小，因为 $e\ge l/X^2,\ a,b\ge l/(X N^{.170})$。若对应盒为空则略去。

若在 (B2) 的硬截断版本中采用一般 $N^{o(1)}$ 系数，可在换核前取相对宽度 $N^{-\epsilon}$，用表示数、原筛核绝对和与边界整数计数支付。自由列的第 $j$ 阶导数损失为 $N^{O_j(\epsilon)}$。驻相后振幅的固定阶导数及小 Mellin 包的 Fourier 分离只多付 $N^{O(\epsilon)}$，最后取 $\epsilon$ 足够小。若只用对数宽度的过渡，则须保留原来对系数的对数上界或相应的矩估计。

[Triple (T3)](../pulse/Triple.md) 可用的约数指数区间包含 $(.146,.299)$，暂略任意小的核差、光滑化和二进常数损失。确实 $4(.445)-2(.817)=.146$，$2(.817)-3(.445)=.299$。从大到小累乘，首次达到 $.1462$ 即停。若首颗已够大，则至多 $.2985$，否则至多 $.2924$。取该约数与修正后模数的最大公因子，只损任意小的指数，仍能使用 (T3)。一个后果是本节的无标记及 $P\le T_2$ 部分已得到处理。

### B.2　保留平方自由性再开标记

只剩 $P>T_2$。令 $n=P n_0,\ v=P v_0,\ v_0\mid n_0,\ r_0=n_0/v_0$。仍有 $P\mid v$，因 $n_0\le D/T_2< N^{.4355}$。对标记使用 (6)，同时保留
$$
 \mu^2(P)=1,\qquad (P,v_0 N)=1 .
$$
在完整展开中这些附加条件不改变所需的标记素数。对人工合数 $P$，行的其余条件按原数值比较延拓，$P$ 与 $r_0$ 不必再互素。分 $w\le T_2$ 与 $w>T_2$ 两段。前段 $v=uwv_0$ 的所有素数均 $\le T_2$，因为 $P^+(u)\le\sqrt{P_{\max}}$，且 $v_0$ 仅含基筛小素数。该段的系数与 $e,a,b$ 无关，固定 $v$ 后 $u,w,v_0$ 仅有约数次选法，$1/r_0$ 付调和和，故可直接用 B.1。这里不能提前对 $e$ 加 $(e,P)=1$ 一类条件，否则不再是原先的三个自由变量。

以下只看 $w>T_2$。先按 [cubic §3](cubic.md) 在原式把三个变量端点和窗口光滑化，过渡宽分别为相对及窗口的任意固定对数负幂。这个操作在分支前可做，B.1 对同样的光滑权成立。$w$ 的区间由 $u,n_0,v_0$ 及给定模数段确定，与 $e,a,b$ 无关，可按 §3.1 另光滑到相对宽 $N^{-\epsilon}$。

### B.3　非单位 $e$ 和额外平方因子

对给定 $e$ 写
$$
 f_0=(e,u v_0),\qquad f_1=(e,w),\qquad w=f_1 w',\qquad
 c_0=u v_0/f_0,\qquad s=c_0w'.
$$
此时 $u v_0$ 平方自由且 $(u,v_0)=1$，$(uwv_0,N)=1$。因 $v$ 平方自由，$(f_1,u v_0)=1,\ (w',e)=1,\ (e,c_0)=1$。在现有支撑上精确有
$$
 K_v(N-aeb)=\frac{\mu(f_0 f_1)}{f_0 f_1} C_s(N-aeb).
$$
如 §2 先舍 $(e,N)>N^\lambda$ 与 $f_0 f_1>N^\lambda$，$\lambda=.00001$，这里 $f_0 f_1\mid m$，两者合计 $W N^{-\lambda+o(1)}$。保留 $f_1\mid e$ 且平方自由，$(f_1,u v_0N)=1$。对 $w'$ 保留 $(w',e)=1$ 并展开
$$
 \mu^2(w')\,1_{(w',u v_0 N)=1}
   =\sum_{b_0^2\mid w'}\mu(b_0)
     \sum_{l_0\mid(w',u v_0)}\mu(l_0)
     \sum_{l_N\mid(w',N)}\mu(l_N).                                    \tag{B3}
$$
右边成立因 $(u v_0,N)=1$。在 (B3) 的单项上只用一般的 $C_s$，允许 $w'$ 与 $c_0 N$ 不互素。

任一 $b_0,l_0,l_N>N^\lambda$ 的部分可按绝对值舍去。前两个情形分别有 $b_0^2\mid s$ 或 $l_0^2\mid s$，后者用到 $(w',e)=1$ 使 $l_0\mid c_0$。第三个情形有 $l_N\mid N,\ l_N\mid s$。由 (4) 第二式，前两者用 $\sum_{j>N^\lambda}j^{-2}\ll N^{-\lambda}$，第三者用 $\sum_{j\mid N,j>N^\lambda}1/j\ll N^{-\lambda+o(1)}$。计数时对每个 $m$ 先吸收 $e\mid m$ 的约数次选法，$f_0 f_1$ 和 $r_0$ 各有调和权，固定 $s,f_0,f_1$ 后 $u,w',v_0$ 与附加除数均只有约数次选择。于是舍弃费用为 $W N^{-\lambda+o(1)}$。

余下设
$$
 k_*=[b_0^2,l_0,l_N]\le N^{4\lambda},\quad
 w'=k_* w'',\quad c=c_0 k_*,\quad s=c w'' .
$$
$(c,e)=1$，矩阵层 $\mathfrak q=ec$ 满足 $(N,\mathfrak q)\le N^{5\lambda}$，因为 $(N,c_0)=1$。固定其余标签后，$w''$ 只受原光滑区间和 $(w'',e)=1$ 限制，$w''>N^{.2985-5\lambda}$。当按最终 $c$ 计数时，$k_*\mid c$，$b_0,l_0,l_N$ 均为 $k_*$ 的约数，不需为每个小量再付一个全长。$f_0,f_1$ 为 $e$ 的约数，$u v_0=c_0 f_0$，又仅有约数次选择。

### B.4　大互补因子的谱余量

用 (8)–(10)，这里的 $e$ 是 $N^{.170}$ 以内的整数，$a,b$ 仍自由。按二进段固定 $e\asymp E$，$c\asymp C$，有
$$
 \xi_*=\log_N(EC)
 \le .170+.445-.2985+4\lambda+o(1)=.31654+o(1).
$$
轴项同 §3.1，因为 $s>N^{.4355-\lambda}$，$a,b\gg l/(XN^{.170})$。近端 $\tau=0$，实相位小，$P^2 c/N\ll N^{2(.445)-1}$，这里 $P$ 是 $w''$ 的二进尺度。将 (10) 的 $(N,\mathfrak q)\le N^{2\lambda}$ 改为 $N^{5\lambda}$，得到相对 $W$ 的指数至多
$$
 \max\left(\xi_*+.5-h,\ \tfrac12(\xi_*+.5-h+2.5\lambda)\right)
 \le -.0002175+o(1)
$$
外加任意小的 $O(\epsilon)$。这证明 (B2)。最短端 $\theta_e=\log_N e$ 增加到约 $.272$ 时，此处的 $\xi_*$ 上界就远超 $.317$，本节不能将附录 A 的全部均衡层推到 $.445$。

## 附录 C　按公共模数部分的立方剩余类分组

这个附录给出更强的三自由因子估计。它可独立代替 [Triple (T2)–(T3)](../pulse/Triple.md) 的对应步骤。在 [cubic](cubic.md) 的应用中得到的统一范围见附录 D。前面附录 A、B 仍是两条独立的较早论证，不与此处的减项相加。

### C.1　估计与量词

使用 [Triple (T1)](../pulse/Triple.md) 的所有输入，乘积尺度 $X_T\asymp N^\mu$，长度 $H\asymp X_T N^{-\zeta}$。把该稿的余积 $c$ 改名为 $e\asymp E=N^\sigma$，以便把 $c$ 留给模数因子。$a_{q,e}$ 为任意模至多 $N^{o(1)}$ 的系数。$q>1$ 奇平方自由，$(q,N)=1$，$q\asymp Q=N^d$。因 (T1) 的核 $M_q$ 只支持单位，取 $(e,q)=1$。记
$$
 T=N^\lambda,\qquad
 B_T=\frac{Q^3 T^3}{U_1U_2U_3},\qquad
 \rho_T=2(d+\lambda)-\mu+\sigma .
$$
三个自由整数尺度满足 $E U_1 U_2 U_3\asymp X_T$，$T$ 为同一个 Mellin 包。对每个 $q$ 在该包和尺度内选一次
$$
 q=q_0 c y,\qquad c\asymp C_0=N^\gamma,\quad y\asymp Y=N^s .
$$
三者两两互素。允许先按 $C_0,Y$ 二进分层，允许任意稀疏的 $q$ 支撑。选取不依赖变换后的频率。下面只需
$$
 C_0\ll \max(Y,E).                                                  \tag{C1}
$$
于是该包的 (T1) 除以 $H$ 的绝对值，除任意幂小的尾项，至多
$$
 \boxed{\displaystyle
 \ll_* N^{\rho_T}
 \left(\frac{C_0}{Y E}+\frac{C_0}{Y Q}
                 +\frac{\sqrt{Q Y T/C_0}}{B_T}\right)^{1/2}.}        \tag{C2}
$$
此处 $\ll_*$ 允许 $N^{O(\epsilon)+o(1)}$。特别地，有固定正余量的充分条件为
$$
 \boxed{\quad
 4(d+\lambda)-2\mu+2\sigma-\min(d,\sigma)
 < s-\gamma <
 2\mu-2\sigma-3(d+\lambda).
 \quad}                                                             \tag{C3}
$$
与 (T3) 相比，取值从单个约数的指数变成两个互素约数的指数差。当使用严格正的 $s-\gamma$ 时 (C1) 自动满足。$(e,q)=1$ 及 $(N,q)=1$ 是真实假设，不能直接把未中心化的普通同余和放进 (C2)。

### C.2　频率合并和公共因子的提取

到 [Triple (T7)](../pulse/Triple.md) 为止不改动。以 $n=|h_1h_2h_3|$ 表示该稿的 $v$。每个模式只需估计
$$
 \frac{N^{\rho_T}}{Q E B_T}
 \sum_{q_0,c,y,e} a'_{q_0,c,y,e}
 \sum_{n\asymp B_T} b_n\,
   \mathcal K_{q}(\pm n/e)
   \mathrm e\left(\mp\frac{3(X_T n/e)^{1/3}}q\right).               \tag{C4}
$$
$\mathcal K$ 是该稿 (T5) 的单位群中心核。$b_n$ 独立于 $q_0,c,y,e$。大包按原先的两层驻相及统一紧盒上的傅里叶分离得到 (C4)，小包按附录 A 的符号划分和长度放宽处理，实相位置为 1。符号在平方时相同。以下使用
$$
 \mathcal K_m(z)=
 \prod_{p\mid m}\mathcal K_p\!\left(N\overline{m/p}^{\,3} z\right),\quad
 \mathcal K_p(z)=1_{p\nmid z}\left(\mathrm{Kl}_{3,p}(z)+\frac1{p(p-1)}\right)
$$
的约定，左边指复合核，右侧局部核的输入已含 $N$ 和 CRT 乘数。空乘积取 1。对 $c$ 的单位类
$$
 t=\bar e\,\bar y^{\,3}\pmod c
$$
恰有
$$
 \mathcal K_{q_0 c y}(\pm n/e)=
 \mathcal K_c(\pm n\,\bar q_0^{\,3}t)\,
 \mathcal K_{q_0 y}(\pm n\,\bar e\,\bar c^{\,3}).                    \tag{C5}
$$
各逆元在所在模数中取。特别地 $p\mid c$ 处的比例因子是
$N\overline{c/p}^{\,3}\bar q_0^{\,3}t$。$p\mid q_0$ 处仍保留 $\bar y^{\,3}$。$c=1$ 时约定单个类，第一因子取 1。因实际模数是平方自由，上式也在 $(n,q)>1$ 时逐点成立。

固定 $q_0,c$。每个 $t$ 的可选 $(y,e)$ 个数 $\ll_* YE/C_0$。若 $Y\ge C_0$，固定单位 $e$，在每个 $p\mid c$ 上 $y^3=(te)^{-1}$ 至多三根，故全模至多 $3^{\omega(c)}$ 个类。每类有 $O(1+Y/c)$ 个 $y$。若 $E\ge C_0$，固定 $y$ 后 $e$ 为单个剩余类。此处阈值均可差绝对常数，由 (C1) 至少一个方法可用。

在 $(q_0,c,n,t)$ 上 Cauchy，把 $b_n$ 和 (C5) 的第一因子放在平方外。对每个 $q_0,c,n$ 有
$$
 \sum_{t\bmod c}^{*}|\mathcal K_c(\pm n\,\bar q_0^{\,3}t)|^2
 \ll_* C_0 .                                                       \tag{C6}
$$
若 $(n,c)>1$ 则和为零，否则换元后正是局部二次矩的乘积。用 (T8) 证明中的
$\sum_z|\mathcal K_p(z)|^2=p-p/(p-1)$ 即可。无需对剩余整数 $n$ 假设均匀分布。$(q_0,c)$ 有 $O(Q/Y)$ 种，故外层平方费用至多 $\ll_*(Q/Y)B_T C_0$。

### C.3　第二次归一及同一 $y$ 的精确相关

取 $n/B_T$ 上的非负光滑上包 $\psi$，扩大内层非负平方后再展开。在 (C4) 的归一化平方中略去 $N^{2\rho_T}$，用 (C6) 得
$$
 \ll_* \frac{C_0}{QY E^2}
 \sum_{q_0,c}\ \sum_{\substack{y,e,y',e'\\
                 e y^3\equiv e'(y')^3\bmod c}}
 \left|\frac1{B_T}\sum_n \psi(n/B_T)\,\mathcal R(n)\,
         \mathrm e\big(\Theta(n/B_T)^{1/3}\big)\right|,              \tag{C7}
$$
其中
$$
 \mathcal R(n)=\mathcal K_{q_0y}(\pm n\bar e\bar c^{\,3})
     \overline{\mathcal K_{q_0y'}(\pm n\overline{e'}\bar c^{\,3})},
 \qquad
 \Theta=\mp3(X_T B_T)^{1/3}
  \left(\frac1{q e^{1/3}}-\frac1{q'(e')^{1/3}}\right).
$$
$q=q_0cy,\ q'=q_0cy'$，故 $|\Theta|\ll T$。没有将原实相位中的 $q$ 改成 $q/c$。周期 $\mathcal J=[q_0y,q_0y']\le q_0 y y'\ll QY/C_0$。

沿 $n$ 完成。零加法扭曲在 $y\ne y'$ 时为零，因为至少一个素数仅出现一次，且修正后局部核的总和为零。$y=y'$ 时令 $m_*=q_0 y=q/c$，同组条件化为 $e\equiv e'\pmod c$。两局部缩放在 $p\mid m_*$ 处相同当且仅当 $p\mid e-e'$。故零扭曲除以 $\mathcal J$ 后至多 $\ll_* (m_*,e-e')/m_*$，包括 $m_*=1$。固定 $q_0,c,y$，有
$$
 \sum_{\substack{e,e'\asymp E\\ e\equiv e'\bmod c}}
   \frac{(m_*,e-e')}{m_*}\ll_* E+\frac{E^2}{q}.                      \tag{C8}
$$
对角直接计 $O(E)$。非零差写成 $e-e'=c b$，则 $0<|b|\ll E/c$，$(m_*,c)=1$。每个固定 $e$ 的非零差贡献至多
$$
 \frac1{m_*}\sum_{d_1\mid m_*}d_1
       \#\{0<|b|\ll E/c:\ d_1\mid b\}
 \ll_* \frac{E}{c m_*}=\frac E q .
$$
无整数端点的附加 1。$(q_0,c,y)$ 总数 $O(Q)$，乘回 (C7) 的除数给
$C_0/(YE)+C_0/(YQ)$。

非零加法频率 $k$ 的完整和由 (T8) 第二式至多
$\ll_*\sqrt{\mathcal J(\mathcal J,k)}$。在 $p\nmid k$ 处用 [FKM 推论 3.4](https://arxiv.org/pdf/1405.2293#page=18) 的非零扭曲情形，$p\mid k$ 时付局部平凡界。因 $|\Theta|\ll T$，由 (T9) 得每个标签的费用 $\ll_*\sqrt{\mathcal J T}/B_T$。每个 $(q_0,c)$ 内同组的有序对数至多 $\ll_* (YE)^2/C_0$，直接用 C.2 的单组数乘全部数。乘回 $O(Q/Y)$ 和 (C7) 除数恰好抵消。故非零频项给 $\sqrt{QYT/C_0}/B_T$，开方后即 (C2)。注意 $c$ 并非每对都可以随意更换，必须在 Cauchy 前固定共同的 $c$。

### C.4　与附录 A 合用

若还像 (A1) 那样保留 $j=|h_1|$，取 $t=j\bar e\,\bar y^{\,3}\pmod c$。充分条件为 $C_0\ll\max(Y,E,H_1)$。除原两种计数外，固定 $y,e$ 可用 $j$ 的单个单位类。若 $y=y'$，则 $c\mid je'-j'e$。将两乘积先聚合为 $z_1,z_2\ll EH_1$，每个只有约数次表示。用 (C8) 的证明，以 $EH_1$ 代 $E$，得
$$
 \ll_* EH_1+\frac{(EH_1)^2}{q}.
$$
非零扭曲用 $M=B_T/H_1$ 代 $B_T$。于是 (C2) 中的 $E$ 换为 $EH_1$，$B_T$ 换为 $B_T/H_1$，$\rho_T$ 不变。若 $\ell_1+\sigma\le d$，充分条件正是 (A4) 中以 $s-\gamma$ 代 $s$。这里 $\gamma$ 可以大于 $s$，前提是单组计数的条件仍然满足。

## 附录 D　用 Rosser 前缀控制贪心取约数的误差

应用附录 C 时，无需照付最大非标记素因子的整个指数。下表对实际全部模数生效，直接替换 [cubic §1](cubic.md) 中的相应各行。$d_v=\log_N v$，每行从 $v>L$ 开始。下表不区分有标记与无标记。重叠时选最大的 $\theta$，只扣一次 $Q_{Y_v}$。

|窗口|$d_v$ 上限|$\theta$|
|---|---:|---:|
|近端|$.45075$|$.020$|
|近端|$.46200$|$0$|
|远端|$.42325$|$.020$|
|远端|$.43075$|$.005$|
|远端|$.43325$|$0$|

### D.1　选取引理

写 $p$ 为 $v$ 中标记指数，无标记时取 0，并将标记本身记为 $P$，无标记时 $P=1$。非标记素因子降序记为 $p_i$，本段 $p_i$ 表示其以 $N$ 为底的指数。令
$$
 D_0=\sum_i p_i=d_v-p,\qquad T_i=\sum_{j>i}p_j,\qquad
 \Delta=\delta-d_v .
$$
由 [spectral §2 (3)](spectral.md)，任一有支撑倍数的 $v$ 都有
$$
 p+\sum_{j\le i}p_j+p_i\le\delta+o(1),
 \qquad p_i-T_i\le\Delta+o(1).                                      \tag{D1}
$$
原始层中不在 $v$ 里的素数只会加大前缀，删除标记时也一样。对任意 $r\in[0,D_0]$，从大到小扫描所有非标记素因子，乘入后指数仍 $\le r$ 就乘入。若全部乘入，指数等于 $r$。否则在最后拒绝的 $i$ 处尚余缺口严格小于 $p_i$，之后所有素数都乘入，故最终缺口小于 $p_i-T_i\le\Delta+o(1)$。记该子积为 $G(r)$。

要使
$$
 A_*<\log_N(y_0/c_0)<B_*,\qquad
 y_0c_0\mid v,\qquad y_0\ge c_0,                                    \tag{D2}
$$
只需以下充分条件有固定正余量，
$$
 B_*-\max(A_*,0)>\Delta,\qquad
 B_*>2p-d_v,\qquad d_v>\max(A_*,0).                                 \tag{D3}
$$
取小的固定 $\epsilon_0>0$，$R_*=\min(d_v,B_*-\epsilon_0)$。若 $R_*=d_v$，直接取 $y_0=v,\ c_0=1$。否则按下列两种情况取值，
$$
 (y_0,c_0)=
 \begin{cases}
  (P G(R_*-p),\,1), & R_*\ge p,\\
  (P,\,(v/P)/G(R_*-p+D_0)), & R_*<p .
 \end{cases}                                                        \tag{D4}
$$
第二行的目标非负，正是因为 $R_*\ge 2p-d_v$。两行的指数差均不大于 $R_*$，低于 $R_*$ 的量至多 $\Delta+o(1)$，所以 (D2) 成立且留下固定余量。标记素数无须拆分。特别是后一种情况，$P$ 可显著大于 $N^{B_*}$。

### D.2　应用到所有实际模数

在原始的 $v$ 上以
$$
 A_*=4(d_v+\tau)-2x+\theta,\qquad
 B_*=2x-2\theta-3(d_v+\tau)
$$
使用 (D4)。核差的修正仍按 [cubic §3](cubic.md) 进行。若 $v=q w$，$w\le N^\xi$，改取 $y=(y_0,q),c=(c_0,q)$，二者指数差的变动至多 $\xi$，因为 $y_0,c_0$ 互素。取 $\xi$ 远小于 (D3) 的余量，故 $Y\gg C_0$，满足 (C1)。每份固定容斥项上，$v=q w$ 预先确定，取因子不依赖 Mellin 变换后的整数。修正后的 $\sigma\le\theta+3\xi+O(1/Z)<d$，$d=\log_N q+O(1/Z)$，$D_T=d+\lambda\le d_v+\tau+O(\epsilon)+o(1)$。因此 (C3) 成立。

以下是 (D3) 的主要余量核验。把 $p$ 放大至 $.346+o(1)$，
$$
 \begin{aligned}
 B_*-A_*-\Delta &=4x-7\tau-3\theta-\delta-6d_v,\\
 B_*+d_v-.692 &=2x-3\tau-2\theta-.692-2d_v .
 \end{aligned}
$$
近端最坏为 $x=h=.817$，远端为 $h=.87125,\ x=1$，各行均取最大的 $d_v$。$A_*<0$ 时另用 $B_*-\Delta=B_*+d_v-\delta$，它比第二行至少大 $.194$。$d_v-A_*=2x-4\tau-\theta-3d_v$ 在下表所有行都大于 $.17$。$d_v>\log_N L$ 给出正下界。

|位置与 $d_v$ 上限|$\theta$|$B_*-A_*-\Delta$|$B_*+d_v-.692$|
|---|---:|---:|---:|
|近 $.45075$|$.020$|$.00900$|$.00050$|
|近 $.46200$|$0$|$.00150$|$.01800$|
|远 $.42325$|$.020$|$.00125$|$.03525$|
|远 $.43075$|$.005$|$.00125$|$.05025$|
|远 $.43325$|$0$|$.00125$|$.05525$|

例如 $\epsilon_0=.0001$ 后仍有严格余量。于是可在原 [cubic (2)](cubic.md) 中一次性采用本附录所有行。依赖于 $v$ 的选择只在有限多个 $\theta$ 之间切换，(C2) 允许分别对任意模数子集估计。**精确消失的范围**是 $m\in I$ 除去最大三颗素因子后，按重数所余整数 $t\le N^\theta$，以及 $P^+(m)\ge X$ 的原空支撑。特别是 $\theta=0$ 仍包括全部三素数。在新的统一范围内，本表覆盖附录 A、B 的三素数结论，不将几种表示叠加。

### D.3　该步的限制

对 $h=.817,\ x=h,\ d_v=.4945,\theta=0$，(C3) 的目标开区为 $(.344,.1505)$，对最短远端 $d_v=.498$ 则为 $(.507,.11975)$。二者都是空的。即便把 (D1) 的缺口缩到零，仅使用 (C3) 仍达不到模数上端。(C3) 估计的是三自由因子和，(2) 则允许一列任意权，两者的量词不同。

## 附录 E　任意余积、带小除数修正的判据与精确有限选取

### E.1　在整数中心核上使用正指数差

这里允许任意固定 $\sigma_0\ge0$。以 $v\asymp N^{d_v}$ 表示原分母，$d_v=\log_N v$，原余积 $e_0\le N^{\sigma_0}$。考虑
$$
 \sum_{v,e_0}\beta_{v,e_0}\sum_{a_1,a_2,a_3}
 K_v(N-e_0a_1a_2a_3)\,
 \Phi(e_0a_1a_2a_3/X_T)\prod_{i=1}^3 W_i(a_i/U_i),                 \tag{E1}
$$
其中 $v$ 奇平方自由，$(v,N)=1$，$|\beta_{v,e_0}|\le N^{o(1)}$，并无 $e_0$ 与 $v$ 互素要求。取 [Triple (T1)](../pulse/Triple.md) 的导数、支撑和尺度假设，$X_T\asymp N^\mu,\ H\asymp X_T N^{-\zeta}$，要求乘积窗在 $(0,N)$ 内。$e_0$ 可再作二进分割，原三列权可依赖该尺度，不得逐个依赖 $v,e_0$。实际硬端点按 [cubic §3](cubic.md) 的约数矩和光滑化处理，须另有该处的边界计数。若仅要求光滑式 (E1)，无须边界计数。默认原 $v$ 指数有固定正下界。

令
$$
 \begin{aligned}
 A(v)&=4(d_v+\zeta)-2\mu+2\sigma_0-\min(d_v,\sigma_0),\\
 B(v)&=2\mu-2\sigma_0-3(d_v+\zeta),\qquad a(v)=\max(0,A(v)).
 \end{aligned}                                                       \tag{E2}
$$
如果对每个 $v$ 可以预先选两个互素约数 $y_0,c_0$，使得某个统一的 $\eta>0$ 满足
$$
 a(v)+\eta\le\log_N(y_0/c_0)\le B(v)-\eta,                            \tag{E3}
$$
则 (E1) 省 $H$ 的一个固定幂因子，即 $\ll H N^{-\nu}$，$\nu>0$ 固定。这里的预选只依赖原模数与尺度，不要求选法能作权分离。对于直接使用 $M_v$ 的版本，不必支付核修正，且可按 (C1) 容许某些负的指数差。

**小 $w$ 的处理。** 逐素数用 $K_p(N-m)=M_p(m)+R_p(m)$，$R_p(m)=1/(p(p-1))-1_{p\mid m}/(p-1)$。展开为 $v=q w$，$w$ 取修正部分。$w>N^\xi$ 的所有项按 [cubic §3](cubic.md) 的乘积估计逐点 $\ll N^{-\xi/2+o(1)}$，因为 $\sum_q |M_q(m)|\ll N^{o(1)}$，每个 $m$ 的四因子表示数也有相同上界。这一步用到 $1\le m<N$。余下固定 $w\le N^\xi$，再将 $p\mid e_0 a_1a_2a_3$ 写成四事件的并作容斥。每项有 $r_e\mid e_0,\ r_i\mid a_i,\ r_e,r_i\mid w$，不同 $r_i$ 允许重合。全部开销 $\ll N^{o(1)}/w$。固定一项后令 $a_i=r_i n_i$，
$$
 e=e_0 r_1r_2r_3,\qquad
 \sigma\le\sigma_0+3\xi+O(1/Z).
$$
保留 $r_e\mid e_0$，给定 $e$ 即可恢复 $e_0$。固定 $q$ 即可恢复 $v=q w$。模数与余积的全部权可并入 $a_{q,e}$，三列权改为尺度 $U_i/r_i$，不依赖 $q,e$。若任一尺度因整除过小而无整数，直接略去。$(e,q)>1$ 的部分在单位群核上为零。

取 $y=(q,y_0),\ c=(q,c_0)$，$q_0=q/(cy)$。两侧被删去的乘积整除 $w$，故
$$
 |(s-\gamma)-\log_N(y_0/c_0)|\le\xi+O(1/Z).
$$
对 (C3) 的左端用 $\sigma\le\sigma_0+3\xi+O(1/Z)$，$d\le d_v+O(1/Z)$，$\lambda\le\zeta+2\epsilon$。因 $4d+2\sigma-\min(d,\sigma)$ 在各坐标单调，左端至多 $A(v)+6\xi+8\epsilon+O(1/Z)$。右端至少 $B(v)-6\xi-6\epsilon-O(1/Z)$。先取 $\xi<\eta/30$，再取充分小的 $\epsilon$，即可用 (C1)–(C3)。最后对 $w$ 付调和和。若 $\sigma_0\le d_v,\ \mu=x,\ \zeta=x-h$，(D3) 在 $A(v)\ge0$ 下的宽度条件正为
$$
 6d_v<4x-7(x-h)-3\sigma_0-\delta .
$$
这只是统一充分条件之一，尚有 (D3) 的另外两项。并且对给定 $v$ 可以直接用 (E3)。

### E.2　允许负号后的精确间隔

给一列降序正数 $b_1\ge\cdots\ge b_k$，记 $S_i=\sum_{j>i} b_j$。考虑集合
$$
 \mathcal S=\bigg\{\sum_{i=1}^k\varepsilon_i b_i:
                   \varepsilon_i\in\{-1,0,1\}\bigg\}.
$$
若 $b_i$ 为平方自由模数的素因子指数，每个值都由两个互素的约数之比实现。相邻不同值之间的最大间隔恰为
$$
 G=\max\left(0,\max_i(b_i-2 S_i)\right).                             \tag{E4}
$$
空列取 $G=0$。证明时将所有和整体平移 $\sum b_i$，每位可取 $0,1,2$。从后往前加入 $b_i$，后三列平移副本的凸包分别从 $0,b_i,2b_i$ 开始，长度均为 $2 S_i$。各副本端点均在集合中，所以新缺口至多为已有最大缺口与 $b_i-2S_i$ 两者之大。反过来，若 $b_i>2S_i$，全体取值不能落在 $(2S_i,b_i)$，因为用了前 $i$ 位中任何一位都至少为 $b_i$。两个端点均可达，故为精确式。

特别地，(D3) 的第一项可将 $\Delta$ 换成非标记指数的 $G$。此时 $G\le \max_i(p_i-T_i)_+\le\Delta+o(1)$。直接令目标为 $R_*-p\in[-D_0,D_0]$，在非标记的有符号和中取不超过目标的最大者，其缺口至多 $G$。再将标记乘入分子即可。若只关心一个特定开区，则不必受全区最大缺口的限制。

**有限判据。** 对闭区间 $[a,b]$，$b>a$，只列出 $b_i\ge b-a$ 的大素数指数。小素数指数总和记为 $S$。则 (E3) 对 $a=a(v)+\eta,\ b=B(v)-\eta$ 成立，当且仅当大素数的某个有符号和 $z$ 满足
$$
                        a-S\le z\le b+S .                            \tag{E5}
$$
必要性直接。充分性是因为小素数有符号和包含 $\pm S$，由 (E4) 其最大缺口严格小于 $b-a$。只要 $[a-z,b-z]$ 与 $[-S,S]$ 相交，就包含某个实际取值。还原时对小素数可逐步向最近的剩余区间分配，或直接用有穷集合定义选值。大素数组可分成两半各列一次有符号和，排序后用二分搜索查区间。若 $b-a$ 有固定正下界，大素数个数至多 $d_v/(b-a)$，这个检查的规模与 $N$ 无关。

### E.3　一个有余积的具体检验

取最短近端 $x=h=.817,\ d_v=.434,\ \sigma_0=.067$。有 $A(v)=.169,\ B(v)=.198,\ \Delta=.0605$。以下数值先在极限指数上写，严格余量容许各素数取互异的邻近指数。对 (E5) 可取 $\eta=.00005$，于是大素数门槛 $.0289$，至多 15 颗。

* 有标记 $p=.290$，非标记四颗各 $.036$。标记上筛行的最后一次前缀为 $.290+5(.036)=.470<.4945$。所有普通正约数落在 $\le.144$ 或 $\ge.290$。用标记除以三颗非标记得到 $.182$，严格满足 (E3)。此例的非标记最大间隔 $.036$ 也超过目标宽度，直接选取更强。
* 无标记九颗各 $.434/9$。前缀通过，四颗给 $.192888\ldots$。虽然 $\Delta$ 大于目标宽度，仍然可用。
* 无标记十三颗各 $.434/13$，最大前缀 $14(.434/13)<.4945$。五份为 $.166923\ldots$，六份为 $.200307\ldots$。所有有符号和都在这张整数格上，故无法满足 (E3)。即使每颗指数独立地移动至多 $.00001$，同时跟踪总指数造成的端点变动，仍有严格缺口。若标记指数接近 $.346$，其余指数总量接近 $.088$，则正值只在 $\le.088$ 或 $\ge.258$，同样失败。
* 对全区间缺口本身，取无标记奇数 $k=7$，各指数从下方趋于 $\delta/8$。各前缀通过，(E4) 趋于 $\delta/8$，$\Delta$ 也趋于 $\delta/8$。故仅用当前前缀不等式，不能把 $\Delta$ 一致缩为其固定的小于 1 的倍数。

以上失败例只排除该判据。不能据此断言实际加权和不省幂。若 $d_v=.434,\sigma_0=.067$ 指的是最短远端 $x=1,h=.87125$，则 (E2) 两端已经反序。

## 附录 F　极光滑模数的非零扭曲再平移，越过 (T4)

本附录不依赖 §3–4 的谱输入。它从 [Triple (T7)](../pulse/Triple.md) 出发，在第二次完成后保留非零扭曲频率。所用外部有限域输入是 [Fouvry–Kowalski–Michel 推论 3.3 和 3.4](https://arxiv.org/pdf/1405.2293#page=18)，后文分别列出应用位置。

### F.1　参数与适用范围

在所有近端窗 $x=h\ge.817$，取 (E1) 的 $\mu=x,\ \zeta=0$，余积任意权，原模数和余积条件为
$$
 \boxed{
 L<v\le N^{.440312505},\qquad P^+(v)\le N^{.0000001},\qquad
 e_0\le N^{.061937520}.}                                             \tag{F1}
$$
仍须 $v$ 奇平方自由且 $(v,N)=1$，$L=\lfloor N^{.40849}\rfloor$。结论为 (E1) $\ll HN^{-\nu}$，某固定 $\nu>0$，允许 $N^{o(1)}$ 的原系数，端点须满足 (E1) 的说明。同样直接适用于 (T1) 的单位群核。这里允许整个余积范围，并不要求 $e_0$ 只取 1。

从整数中心核换到单位群核时按 E.1 取 $0<\xi<10^{-10}$，先固定 $w,r_e,r_1,r_2,r_3$，$v=q w$，$e=e_0 r_1 r_2 r_3$。于是
$$
 .40849-\xi+o(1)\le d=\log_N Q\le .440312505+o(1),\qquad
 \sigma=\log_N E\le .061937520+3\xi+o(1).
$$
所有 $q$ 仍满足光滑性。每个 $q$ 取 $q=q_0y$，从素因子累乘首次达到 $N^{.189188}$ 即停。故尺度 $Y=N^s$ 可取
$$
 .189188\le s\le.1891881                                               \tag{F2}
$$
容许二进常数。选取不依赖 $e$ 和频率。本节的附录 C 参数 $c=1$。

此处 $T\le N^{2\epsilon}$，只用 [Triple §3](../pulse/Triple.md) 的小 Mellin 包。固定包、符号和 Fourier 模式。实际三频乘积 $n$ 的长度用 $M=N^{3d-x+\sigma+O(\epsilon)+o(1)}$ 表示，允许放大到能覆盖全部保留整数的 $N^{O(\epsilon)} B_T$，有项时 $M\ge1$。$T$ 的损失并入 $N^{O(\epsilon)}$。与 (C4) 一样，第一层的归一为 $N^{\rho_T}$，$\rho_T=2d-x+\sigma+O(\epsilon)$。小包没有需另估的实相位。不对 $q$ 或 $e$ 的系数取任何平滑假设。

对 $(q_0,n)$ 作 Cauchy 后，零加法频率按原 (T8) 计入
$$
 N^{2\rho_T}\left(\frac1{Y E}+\frac1{Y Q}\right).
$$
第一项的平方指数、原来非零频率的平方指数分别至多
$$
 \begin{aligned}
 4d-2x+\sigma-s&\le -.000000460+3\xi+O(\epsilon)+o(1),\\
 \frac{3d+s-2x+2\sigma}{2}&\le .0000003275+3\xi+O(\epsilon)+o(1).
 \end{aligned}                                                        \tag{F3}
$$
第二个对角更小，因 $\sigma<d$。例如 $x\ge.817001$ 时原 (T3) 已够。以下只需从第二行再省一点。注意 (F3) 是**开平方前**的费用。

### F.2　第二次 Poisson 后的各素数

沿用 (C7)，此处 $c=1$，$q=q_0 y,\ q'=q_0 y',\ e,e'\asymp E$，记
$$
 g=(y,y'),\qquad J=[q,q']=q_0 y y'/g\asymp QY/g .
$$
$\mathcal R(n)=\mathcal K_{q}(\pm n/e)\overline{\mathcal K_{q'}(\pm n/e')}$。由于小 Mellin 包上没有实相位，非零加法频率的表达式恰为
$$
 \frac1{\sqrt J}\sum_{r\ne0}\widehat\psi(r M/J)\,\mathcal F_J(r),
 \qquad
 \mathcal F_J(r)=J^{-1/2}\sum_{n\bmod J}\mathcal R(n)\mathrm e(rn/J).
                                                                         \tag{F4}
$$
$\psi$ 为固定非负光滑紧支撑上包，作用在 $n/M$。由 (T8) 第二式，
$|\mathcal F_J(r)|\ll_* (J,r)^{1/2}$。具体地，CRT 将其分成模 $p\mid J$ 的完整和，局部扭曲 $r\,\overline{J/p}$。$p\nmid r$ 时用推论 3.4 的秩 3、项数一或二、非零线性扭曲情形，$p\mid r$ 时按 (T8) 的精确零扭曲式。下面均固定 $q,q',e,e'$，只在 (F4) 中对 $r$ 求和。

* 若 $g>N^{.0002}$，用 (T9) 原界 $\ll_*\sqrt J/M$，相对 $\sqrt{QY}/M$ 额外省 $N^{-.0001}$。特别地 $q=q'$ 时必有 $y=y'$，不论 $e=e'$ 或 $e\ne e'$，其非零频率都落在这一支。在零扭曲处仍按 (C8) 的 $c=1$ 情形计 $E+E^2/q$，不能把不同 $e$ 的相关直接写成零。
* 若 $f=(r,J)>N^{.0002}$，按 $f\mid J$ 分层。对 $R_0=J/M$ 有
$$
 \sum_{\substack{r\ne0\\(r,J)=f}}
 \sqrt f\,(1+|r|/R_0)^{-2}\ll R_0/\sqrt f .
$$
故同样省 $N^{-.0001+o(1)}$，也适用于 $R_0<1$。这里只对 $r\ne0$ 使用。
* 其余固定 $g,f\le N^{.0002}$，写 $r=f b,\ J_1=J/f,\ (b,J_1)=1$。因 $J$ 平方自由，$p\mid f$ 处局部因子与 $b$ 无关，其积 $\ll_*\sqrt f$。对 $p\mid J_1$ 将局部因子延拓为 $b=0\bmod p$ 时取零，记为 $F_p(b)$。每个非零局部输入上一致有 $|F_p|\ll1$，其余所有因子的乘积 $\ll N^{o(1)}$。令 $R_1=J_1/M$，则
$$
 \log_N R_1\ge x+s-2d-\sigma-.0004-O(\epsilon)-o(1)>.0632,\qquad
 J_1\le N^{.629501}.                                                  \tag{F5}
$$

选择一部分**只在 $q$ 上出现**的素数。对这样的 $p\mid J_1$，有非零的 $a_p$ 使
$$
 F_p(b)=1_{p\nmid b}
 \left(\mathrm{Kl}_{2,p}(a_p/b)-\frac1{\sqrt p(p-1)}\right),
 \quad
 \mathrm{Kl}_{2,p}(z)=p^{-1/2}\sum_{t\bmod p}^{*}\mathrm e((t+z/t)/p).
                                                                         \tag{F6}
$$
确实，设该处的核输入为 $A n$，其中 $A$ 是固定单位，局部加法扭曲为 $B b n$，$B=f\overline{J/p}$ 是单位。展开 (T5)，对 $n\ne0$ 正交得
$$
 \sum_{n\bmod p}^{*}\mathrm{Kl}_{3,p}(A n)\mathrm e(B b n/p)
   =\sum_{t\bmod p}^{*}\mathrm e((t-A/(Bbt))/p)-1/p .
$$
(T5) 的常数修正再扣 $1/(p(p-1))$，除以 $\sqrt p$ 得 (F6)，$a_p=-A/B$。这一步没有对同时出现在 $q,q'$ 的素数作同样的断言。

### F.3　十次移位与坏碰撞

$y$ 中去掉 $g,f$ 所含素数后仍有指数 $\ge.189188-.0004+o(1)$ 的乘积。选其中素数累乘首次达到 $N^{.080}$，得
$$
 Z_0\mid J_1,\qquad N^{.080}\le Z_0\le N^{.0800001}.
$$
所有 $p\mid Z_0$ 均满足 (F6)。将 $J_1/Z_0$ 分成十个两两互素的因子 $b_i\le N^{.0551}$，空因子取 1。确实剩余指数至多 $.549501$，每个因子尽量装满再取下一个，未装完时每个已完成因子至少有 $.0551-.0000001$ 的指数。取 $H_0=\lfloor N^{.006}\rfloor$。由 (F5)，$b_i H_0\le N^{.0611}=o(R_1)$。

对长度至多 $O(R_1)$ 的任意整数区间，估计 $\prod_{p\mid J_1} F_p(b)$ 的和。对 $i=1,\ldots,10$ 依次按 $b_i h_i,\ 1\le h_i\le H_0$ 平移。在第 $i$ 轮，前轮留下的是各剩余局部函数的平移积。所有 $p\mid b_i$ 的这一积对位移 $b_i h_i$ 不变，故可在平均后对整数变量作 Cauchy，将其以点值界移去。以 $R_1$ 作每一层的共同除数，记各层和的绝对值为 $S_i$。把区间指示一起移动，展开并转成两个移位之差，得到
$$
 S_{i-1}^2\ll_* H_0^{-1}+
    H_0^{-1}\sum_{1\le h_i\le H_0} S_i(h_1,\ldots,h_i).              \tag{F7}
$$
$S_i$ 仍是某个区间上的和，支撑并长为 $O(R_1)$。对角按模长计，非对角的相同差至多出现 $H_0$ 次；以较小移位平移回去后，内区间是两个平移区间的交。余下每个局部因子都带原值和共轭两份，全部角点平移为
$$
 t_\omega=\sum_{i=1}^{10}\omega_i b_i h_i,\qquad
 \omega\in\{0,1\}^{10}.
$$
对之前的 $h_i$ 取平均，再用 Cauchy，故
$$
 S_0^{2^{10}}\ll_* H_0^{-1}+
 H_0^{-10}\sum_{\boldsymbol h} S_{10}(\boldsymbol h).               \tag{F8}
$$

固定 $\boldsymbol h$，令 $D_{\rm bad}$ 为 $Z_0$ 中使任两个不同角点同余的素数之积。若 $D_{\rm bad}>N^{.012}$，给每个坏素数指定碰撞的两个角点，并选其一个不同坐标 $i$。必有某一坐标被分配的素数乘积 $D_i>N^{.0012}$。固定其他坐标，其每一条同余在 $h_i$ 上的系数为 $\pm b_i$，模指定素数是单位。由 CRT，$h_i$ 落入模 $D_i$ 的一个剩余类。对每种指定，坏集合的比例至多 $1/D_i+1/H_0$。所有指定总数至多 $O(1)^{\omega(Z_0)}=N^{o(1)}$，其中常数只依赖固定次数 10。并集给出坏比例
$$
                         \ll N^{-.0012+o(1)} .                       \tag{F9}
$$
未要求各线性同余独立。

在 $D_{\rm bad}\le N^{.012}$ 的其余移位上，对 $p\mid Z_0/D_{\rm bad}$ 完成所在的局部积。$2^{10}$ 个映射
$$
                          b\longmapsto a_p/(b+t_\omega)
$$
在 $\mathrm{PGL}_2(\mathbb F_p)$ 中两两不同，因为极点不同。[FKM 推论 3.3](https://arxiv.org/pdf/1405.2293#page=18) 的偶秩 2 情形在任意加法扭曲下给 $O(\sqrt p)$，零扭曲时每个映射恰出现一次。二阶 Kloosterman 和为实数，文献中的整体符号对估计无影响。各极点已由 (F6) 的指示排除，恰为该推论的求和域。常数项修正逐点为 $O(p^{-3/2})$，用二阶 Weil 界及固定的项数，合计只花 $O(p^{-1/2})$。坏素数用平凡界 $O(p)$。由 CRT，任一完整加法扭曲和至多
$$
                        \ll_* \sqrt{Z_0D_{\rm bad}}.
$$
普通区间完成给
$$
 S_{10}(\boldsymbol h)
   \ll_* \sqrt{Z_0D_{\rm bad}}\left(\frac1{R_1}+\frac1{Z_0}\right)
   \ll_* N^{-.0171}.
$$
这里支付了整周期项。坏移位只用 $S_{10}\ll_*1$。代入 (F8) 得
$$
 S_0\ll_* N^{-.0012/1024}=N^{-.000001171875}.                         \tag{F10}
$$

在 (F4) 的 $\widehat\psi(b/R_1)$ 上应用此界，可按长度 $R_1$ 的连续区间分部求和，因 $\widehat\psi$ 和其一阶导数均快速衰减，总损失为常数。去掉 $b=0$ 可拆成两段。固定 $f$ 的费用至多
$$
 \ll_*\frac{\sqrt f}{\sqrt J}R_1 N^{-.000001171875}
   =\frac{\sqrt J}{M\sqrt f}\,O_*(N^{-.000001171875}).
$$
再对 $f\mid J$ 求和只损 $N^{o(1)}$。这份节省用于 (F3) 的第二行后仍有严格余量。取 $\epsilon$ 足够小，再计核修正的 $w$ 尾与合计，得到 (F1) 的结论。这里没有从 (T3) 的空开区强作约数选择。

## 附录 G　无额外乘子的两个越过 $4x/7$ 的实例

这两个实例仍取全部近端 $x=h\ge.817$。这里说的越过，指在 $x=.817$ 时 $4x/7=.466857142\ldots$，原 (T4) 的连续参数开口已经为空。仍用 [cubic](cubic.md) 的 $\theta=0$ 行，即对三个自由变量估计，$e_0=1$。换回原权前提和结论同附录 D。在附录 F 的证明中可作如下两次独立代入。

### G.1　所有素因子都小的层

取 $L<v\le N^{.46688},\ P^+(v)\le N^{.00001}$。取 $\xi<10^{-8}$，对 $q=v/w$ 从素因子累乘，使
$$
 .233545\le s\le .233555,\qquad \sigma\le3\xi+O(1/Z).
$$
$4d-2x+\sigma-s\le-.000025+3\xi+o(1)$，
$(3d+s-2x+2\sigma)/2\le.0000975+3\xi+o(1)$。仍以 $.0002$ 为 $g,f$ 的截点指数，大者的 $.0001$ 节省足够。其余
$$
 \log_N R_1>.1163,\qquad J_1\le N^{.700436}.
$$
从只出现一次的 $y$ 因子中取 $\log_N Z_0\in[.15,.15001]$，其余分五块各 $\le N^{.1105}$，因 $5(.1105-.00001)>.700436-.15$。取 $H_0=\lfloor N^{.004}\rfloor$。总移位为 $o(R_1)$。把坏素数乘积上端改为 $N^{.025}$，(F9) 给坏比例 $\ll_* N^{-.004}$，好移位的完整和除以 $R_1$ 后连同整周期项至多
$$
 \ll_* N^{(.15001+.025)/2-.1163}+N^{(.025-.15)/2}
 \ll_* N^{-.028}.
$$
故五次移位后在 (F4) 另省 $.004/32=.000125$，足以消去非零频率的原超额。

### G.2　一族有实际系数的二十三因子模数

选择平方自由、与 $N$ 互素的
$$
 v=\prod_{i=1}^{11}p_i\prod_{j=1}^{12}l_j,
 \quad
 |\log_N p_i-.021243|<.00000002,\qquad
 |\log_N l_j-.0194365|<.00000002                                      \tag{G1}
$$
且全部因子均为素数。这里无需 (F1) 的极小光滑上界。$\log_N v$ 在 $.466911\pm.00000046$ 内，均超出最短近端的 $4x/7$。用 $y=\prod_i p_i$，$s$ 在 $.233673\pm.00000022$ 内。修正因子 $w$ 取 $\xi<.00001$ 后只能为 1，故 $\sigma=0$，$q=v$。两项平方指数在 (F3) 的相应上界为
$$
 4d-2x-s<-.000026,\qquad (3d+s-2x)/2<.000204 .
$$
若 $g>1$ 或 $f>1$，至少有一颗指数 $>.0194$ 的素数，故此前的直接完成充分。其他情形 $g=f=1$，$J=J_1$ 恰有 34 颗因子，22 颗来自 $y,y'$，另外 12 颗属于 $q_0$。$R_1>N^{.11684}$。从 $y$ 中取九颗为 $Z_0$，指数在 $.191187\pm.00000018$ 内，其余 25 颗分成五组各五颗，单组指数 $\le.106216$。取 $H_0=\lfloor N^{.008}\rfloor$，总移位仍为 $o(R_1)$。此处任一坏素数都大于 $H_0$，固定其余四个坐标后，一个指定的碰撞至多有一个解。故有任何碰撞的比例 $\ll 1/H_0$。完全无碰撞时最终费用至多
$$
 \ll_* N^{.191188/2-.11684}+N^{-.191186/2}
 \ll_* N^{-.021}.
$$
所以在 (F4) 另省 $.008/32=.00025$，与 $.000204$ 比较仍有余量。

**原系数确有正的调和质量。** (G1) 没有标记。前十一颗内的偶前缀检验显然通过。第十二至二十二颗处最严格的上界不超过
$.46691146-.01943648+2(.01943652)<.4945$，故 $v$ 是实下筛的支撑项。其支撑倍数不能再带标记，因为 $\delta-\log_N v<.02759$。若再有一颗不小于原最小因子的素数，第二十四位的前缀检验将要求
$\log_N v+3(.01943648)\le .4945+o(1)$，矛盾。所有新增因子只能在末尾，因而在 $v$ 后恰好续接一份严格级别 $\lfloor D/v\rfloor+1$ 的上 Rosser 筛，符号为负。尾部首颗须满足立方约束，所有尾素数指数均小于 $.0092$。

由上筛逐点主控完全筛除指标，在均匀整数上取平均得到
$$
 |A_v|\ge\prod_{\substack{p\le N^{.0092}\\p\nmid N}}(1-1/p)
 \gg\frac{\mathfrak S(N)}{\log N},
$$
使用 [adaptive §5](adaptive.md) 的 Mertens 乘积及偶数奇异级数比较。对两个固定宽度的素数区间，素数倒数和都趋于正常数。去掉 $p\mid N$ 及重复素数不影响极限，同区间内分别除以 $11!$ 与 $12!$。于是
$$
 \liminf_{N\to\infty}
 \frac{\log N}{\mathfrak S(N)}\sum_{v\ {\rm 满足}\ (G1)}
                      \frac{|A_v|}{v}>0 .
$$
该常数可以极小。这里检验的是实际系数的调和质量，不能从这个量直接扣除任何素数和的预算。
