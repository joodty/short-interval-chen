# 在任意固定偶数上检验一组三素数模数，再接回真实筛尾

2026 年 12 月 15 日 · 解析研究稿，待独立复核 · [有限证书](triple_check.py)

## 1. 哪些结论用到了真素数

固定任意充分大的偶数 $N\in[X,2X]$ 与整数 $X/4\le A\le X/3$，取
$$
 H=\lceil (2X)^{.87125}\rceil,\qquad
 I=(A+\lfloor H/4\rfloor,A+\lfloor H/2\rfloor],\qquad W=|I|.
$$
这里 $Z=\log X,\ L=\lfloor N^{.37124}\rfloor,\ D=\lfloor N^{.498}\rfloor$，
$B=\mathfrak S(N) W/\log N$，奇异级数不含前置 2。$K_v(t)=\prod_{\ell\mid v}(1_{\ell\mid t}-1/\ell)$，乘积只取不同素数。$c_n$ 用原始单标记筛，$A_v=\sum_{v\mid n} c_n v/n$。下文 $p$ 始终表示素数，另用 $P,q,r$ 表示三颗素数，$s=Pqr$，$x,y,z$ 分别为 $q,r,P$ 的以 $X$ 为底的对数。考察 [spacing §2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 及 [repair §2](annex/repair.md) 的区域
$$
 .020\le x<y<.095,\quad z\le.34590,\quad
 .37130\le d=x+y+z\le.43740,\quad
 d+3x\ge.49810,\quad z+3y\le.49790,\quad z+y\le.37110.
$$
记 $\mathcal R$ 为第 3 节从原有 364708 个内盒中选出的 44960 盒之并，$h_s=13.4xyz$，
$$
 G_{\mathcal R}(t)=\sum_{s\in\mathcal R}h_s K_s(t),\qquad
 J(t)=1_{\text{无奇素数 }\ell<X^{1/(\log Z)^2}\text{ 整除 }t}.
$$
这里 $s\in\mathcal R$ 指指数三元组属于选区。**在第 2 节的解析输入下**，对每个固定 $C>0$，逐个上述 $N,I$ 有
$$
 \sum_{p\in I}(\log p)G_{\mathcal R}(N-p)\ll_C W/Z^C,\qquad
 \sum_{p\in I}(\log p)J(N-p)G_{\mathcal R}(N-p)\ll_C W/Z^C .          \tag{1}
$$
没有先对单个模数取绝对值，允许 $N,I$ 随 $X$ 变化。第一条还可直接省固定幂。第二条是一个使用高模数的**线性**检验。第 4 节计算它对 repair 补偿模型的响应。

原场中还要带上 $A_v$。给每个 $s\in\mathcal R$ 指派一个 $\theta_s$，取值为 $.015,.010,.005,.002,.001,.0005,.000005$ 七种。取 $v=se$，要求平方自由且 $(v,N)=1$。下列两类合并为 $\mathcal V$，交叠部分只取一次。

* 全部 $e\le X^{\theta_s}$。
* 从 $k=1$ 开始，依次查看 $e$ 的降序素因子。若下一颗的指数小于 $(\theta_s-\log_X k)/24$，收下整个 $e$，若无剩余也收下。否则乘入 $k$，一旦 $\log_X k>.99\theta_s$ 就停止且本类不收。该类不要求 $e\le X^{\theta_s}$，仍须 $se\le D$。

在上述输入及 [projection §2、§4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的线性筛均值和联合上筛估计下，逐个 $N,I$ 得
$$
 \boxed{\left|\sum_{p\in I}(\log p)
              \sum_{v\in\mathcal V} A_v K_v(N-p)\right|
                 \le (2.3\cdot10^{-13}+o(1))B.}                      \tag{2}
$$
第一类单独的贡献省固定幂。第二类允许实际分母指数任意接近 $.498$，但当后续素数很大或一开始就有一颗超过 $\theta_s$ 的额外素数时，通常不能覆盖。**未得到整组无限制的 $e$，也未得到真实总场的下界。** 本稿没有使用任何跨偶数谱矩，亦未作 Lean 或 Jenkins 核验。

## 2. 双线性估计，同时保留步长与实频分档

本节借用 [bridge §§2–4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) 的两次平方、步长平均、层内素数处理与小谱估计，[switch §11.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/switch.md) 的频率分档，以及 [primes §9.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/primes.md) 的全纯谱估计。它们依赖 [Spectrum](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Spectrum.md)、[Detuned](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Detuned.md) 等纸面推导。三自由变量部分另用 [switch §12.1 (44)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/switch.md)。以下给出组合所需的细节，未声称上游已正式核验。

对 $mn\in I$ 的两列任意 $X^{o(1)}$ 权，令 $n$ 为较短侧，有效长度指数为
$$
 a=\log_X U-\zeta,\quad b=\log_X M-\zeta,\quad
 \zeta=.12875,\quad \rho=a+b=.7425,\quad K=1-\rho=.2575 .
$$
这里 $n\asymp U,m\asymp M$，省略 $O(1/Z)$ 的尺度偏移。模数 $X_0Y_0$ 有外、内两块，指数记 $u,v$，$d'=u+v$，满足 bridge §2 的分离、支撑和异侧互素条件。使用该稿的单位核
$M_j(t)=\prod_{\ell\mid j}1_{\ell\nmid t}(1_{\ell\mid N-t}-1/(\ell-1))$。
内块各素因子至少 $X^{.035}$，两份各释放一个预定约数，指数和为 $t$。假定
$$
 u<a\le b,\qquad a\le d',\quad v>0,\quad
 E_0=u+2v-b,\quad 0\le\nu\le\zeta,\quad \nu<t-E_0.
$$
除写出的闭条件外均留固定余量。如果再有
$$
 \begin{aligned}
 \mathcal A &=d'+2v+t/2-.678125-\nu/2<0,\\
 \mathcal B &=d'+2v+t/2-.87125+\nu+
           (.5-2v-t)_+/2+(t+2d'-1)_+/2<0 ,
 \end{aligned}                                                        \tag{3}
$$
则 [bridge (4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) 的和省固定幂。这里 $r_+=\max(0,r)$。

**核对组合。** 以下用 bridge 式 (6)–(10) 的局部记号，尤其 $Z_{\rm f}$ 代表该稿的整数频率 $Z$，并非对数。固定 $X_0=t_0 c$ 的 $t_0$，令 $p_0=u-\log_X t_0$。第一平方之后的 $k=0$ 及公共素数照原稿处理。对第二次 Cauchy，按 switch 的方法把
$$
       \left\lfloor X^\nu\frac{j V}{H_0 v_1}\right\rfloor
$$
再作为外层标签，$v_1=z_1z_2\asymp V$ 是释放因子的积，$H_0=X^{p_0+2v-b}$。盒数 $\ll X^{\nu+o(1)}$，盒号与将被光滑延拓的 $c,n,k$ 无关。平方内展开后仅保留同盒对。**在固定标签上先把同盒对合并**，不能另按盒再付一个 Cauchy 损失。几何频率
$$
 Z_{\rm f}=(j_1v_2-j_2v_1)/(v_1,v_2)
$$
的上端比 bridge 原上端降了 $X^\nu$。零差费用为 $X^{E_0-t+\nu+o(1)}$，另一列零频用该稿 Ramanujan 估计，费用至多 $X^{-b+\nu+o(1)}$，两者均省幂。

固定 $\gamma=\log_X(v_1,v_2)$，$Q'=2v+t-\gamma$，$E=p_0+2v-b$，$\omega=(E-t+\gamma)_+\le\gamma$。两列相对原上端下降指数为 $r_1,r_2$，有 $r_1\ge\nu-o(1)$。层为 $B_1 B_2\asymp X^{Q'}$。同盒指示只限制第一列的算术频率对，bridge (9) 的第一列计数仍是上界。$k$ 的平均仍可按该稿 (8) 进行，第二列 $\ell$ 的范数平方仍节省 $X^{\delta_k}$，$\delta_k=\min(a-u,v)=a-u$。该列和第一列的范数均须先在同一套标签内估计。

在两实相位都小的频段，$r_i\ge\zeta-o(1)$。代入 bridge (10)，把新增 $+\nu$ 放在外层。因 $K=2\zeta$，谱长平方指数为 $0+o(1)$。第一行费用在 $\gamma=0,p_0=u$ 时为
$3v+t/2+u-1+K/2+\nu$。恢复 $p_0=u,\gamma=0$ 的比较成立，因原来另有 $-(u-p_0)/2-3\gamma/2+\omega/2$，第一根号至多损 $\gamma/2$，第二根号不增。这就给出 $\mathcal B$。

若实相位大，非驻部分可舍，驻相有 $r_1=r_2=r+o(1)$，$\nu\le r\le\zeta$，均允许任意小的平滑损失。窗口在 $3N/4$ 之下，故同号 Maass 与连续谱按 primes §9.2 衰减，余下的全纯谱用层外 Deligne 及两列各自的谱大筛。这里用第一列的实际二范数和**第二列的实际二范数**，无需把第二列放宽到长度平方根。两列长对层的指数差至多 $p_0-b-r,p_0-a-r$，均为负。因此两个谱根号合计只需 $K-2r$，另留实驻相 $-(\zeta-r)/2$。从原第一行得到
$$
      d'+2v+t/2-.87125+\nu+K-2r-(\zeta-r)/2\le\mathcal A .
$$
两式均为第二次平方阶段的费用，不是最后的幂节省值。原稿的任意小幂损失选在固定余量之后。

## 3. 逐盒选择及真素数

以下数字除特别说明均用通常指数。取 Heath–Brown 的分界 $T=.39994$。允许在 $s$ 上再带任意奇平方自由 $b_0\le X^{\theta_s}$，$(b_0,sN)=1$。也允许另有固定标签，权在所取每个外内分法上为两个单变量 $X^{o(1)}$ 有界权的组合，分离绝对成本 $X^{o(1)}$。例如本稿实际使用的上下限、排序、乘积阈值、$b_0$ 内部任意权都满足此要求，$b_0$ 始终归外块。没有允许整个模数的任意相位。

写 $d'=\log_X(sb_0)$。按短侧 $a$ 使用以下分法。$a$ 达到下一行的 $u+.00002$ 时切换，先判断最后一行。$T-\zeta=.27119$ 足以启动第一行。

|外块|内块|$v$|$E_0$ 上界|释放指数 $t$ 的选项|
|---|---|---|---|---|
|$Pb_0$|$qr$|$x+y$|$2d'-.7425+x+.00002$|$x,y,2x,x+y,2y,2x+y,x+2y,2x+2y$|
|$Pqb_0$|$r$|$y$|$2d'-.7425+y-x+.00002$|$y,2y$|
|$Prb_0$|$q$|$x$|$d'+x-.37125$|$x,2x$|

完整定义采用 [程序](triple_check.py) 的整数比较。重用 [spacing_check.py](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing_check.py) 的所有内盒，取半开盒防止重叠。边长 $.0005$。对每盒及预设附加上限 $\theta$，先要求 $z_{\max}+\theta\le.27105$，$d_{\max}+\theta\le.39250$。对三行分别取 $d',v,E_0$ 的盒上界 $d_+,v_+,E_+$，上界中 $y-x$ 取 $y_{\max}-x_{\min}$。每行必须能选一项 $t$ 满足
$$
 \nu=\max(0,2d_++4v_++t_{\max}-1.35625+.00010)\le .12875,
 \quad t_{\min}-E_+-\nu\ge.00005,
 \quad\mathcal B(d_+,v_+,t_{\max},\nu)\le-.00005 .
$$
$\mathcal B$ 对这些变量不减。选择通过的最大 $\theta$，列表为 $.015,.010,.005,.002,.001,.0005,0$。全不通过的盒不选。仅 0 通过的盒仍取 $\theta_s=.000005$，因为 $z_{\max}$ 是 $.0001$ 的倍数，$d_{\max}$ 在选中盒中至多 $.3918$。保持原 $\nu$ 后，$E_+$ 至多增加 $.000010$，(3) 各式也至多增加 $.000010$。所有固定余量均足够。

**其余 Heath–Brown 盒。** 按 [direct §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 从单位核换到 $\Lambda$，高次素数幂总成本 $O(X^{.5+o(1)})$，因为每个整数处的全部核绝对和 $X^{o(1)}$。取 $k=12$ 展开。一个自由变量指数至少 $1-T$ 时，同余计数费用指数至多 $T+.392501<.87125$。有子积落在 $[T,1-T]$ 则按 (3)。剩下三自由变量，余因子指数 $\sigma\le(3T-1)/2=.09991$。在 switch (44) 选择公共因子 $q$，初始有效指数 $d'-2x$。该稿 (33) 的最坏端点
$$
  a_*=4d'-1.485+.09991,\qquad b_*=1.61375-.19982-3d'
$$
满足 $a_*< b_*,\ b_*>0,\ a_*<d'-2x<b_*+.12875$。这是因为 $d'\le.392501,\ .035<x\le.095$，四个严格比较在程序中按有理数核对。这里的 $q$ 是三因子中的小素数，使用 (44) 无需非零加法扭曲的深相关上界。由此对本节的模数和 $M_{s b_0}$ 获得某一固定幂节省。

**变回原核与限制事件。** 对 $p\in I$，所有分母小于 $p$。当 $(s,N)=1$ 时
$$
 K_s(N-p)=\sum_{w\mid s} M_{s/w}(p)/(w\varphi(w)),\qquad
 1_{b_0\mid N-p}=\sum_{b_1\mid b_0}M_{b_1}(p)/\varphi(b_0/b_1).
$$
第一式的 $w>1$ 均至少 $X^{.035}$，可按 $\sum_{w>X^{.035}}1/(w\varphi(w))$ 舍去。第二式固定 $b_0/b_1$ 再用前述估计，只付一次倒欧拉函数调和和。若 $(b_0,N)>1$，原指示恒为零。若 $(s,N)>1$，取共同素因子 $\ell$，有 $K_\ell(N-p)=-1/\ell$，$N$ 只有有界个这么大的素因子，故费用省幂。以上给出 (1) 第一式及附加短约数指示的版本。

取 $J$ 时，用 [thin (2)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的容斥截断，只将其中的 $.00003$ 改为 $.000001$。截断误差仍为 $W\exp(-.000001(\log Z)^2+O(\log Z))$ 量级的点数，可乘任意固定次约数权后用 Cauchy 省任意对数。实际只需 $|G_{\mathcal R}(t)|\ll1$，由 [repair (6)](annex/repair.md) 的逐项正负上界仍适用于子集。全部保留的约数在每盒的 $\theta_s$ 以内，便得 (1) 第二式。

## 4. 覆盖量及线性检验的结果

在 [spacing 的积分下和](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 上作比较。记
$$
 G_{\rm box}=13.4\cdot1.68\sum_{\rm box}
        \frac{(.0005)^3}{.498-d_{\min}},\qquad
 H_{\rm box}=1.68\sum_{\rm box}
        \frac{(.0005)^3}{x_{\max}y_{\max}z_{\max}(.498-d_{\min})}.
$$
第二项由 Mertens 与原始上筛的下包给出 $\liminf (W/B)\sum_s|A_s|/s$ 的下界。具体地，$P$ 是标记，$P r^3\le D$，而 $s q^3>D$。任何新增的普通素数若不小于 $q$，第四位必失败。其余尾部正是级别 $\lfloor D/s\rfloor+1$ 的三次上 Rosser 筛，故
$$
  |A_s|\ge (3e^{-\gamma_{\rm E}}+o(1))
       \frac{\mathfrak S(N)}{(.498-d)\log N}
$$
见 [bridge §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md)。整个选区 $x>.035$ 且 $y$ 到 $.095$ 的上边界按半开盒留在原基筛内，$q,r<X^{.095}\le N^{.095}$。若实际基筛截点取整，边界处可按 [原基筛定义](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/PROGRESS-2026-12-14.zh.md) 限制行，在有理盒的开内部作紧逼近不改变下界。整除 $N$ 的大素数只损失 $o(1)$ 倒数和。

|范围|盒数|$G_{\rm box}$，近似|$H_{\rm box}$，近似|
|---|---:|---:|---:|
|原稿全部内盒|364708|.009741273|.756786619|
|本稿选区|44960|.001050137|.086797521|
|本稿中与 bridge (1) 完全不交的保守子集|6851|.000163506|.012309339|
|可带 $\theta_s\ge.005$|25311|.000582935|.048482957|
|可带 $\theta_s\ge.010$|10706|.000243194|.020374261|
|可带 $\theta_s=.015$|2039|.000045696|.003864707|

各行有包含关系，不能相加。严格子集的定义为连旧上界的区间必要条件都不满足，不比较任意可能的谱分组。选区覆盖原积分下和的 $10.78028\ldots\%$。这个比例不能从 $.0096B$ 中直接扣减，更不表示原题完成比例。原始积分给的是特定改权的平均构造，$H_{\rm box}$ 则是裸模数的系数质量，两者都不是实际逐点损失。

**对补偿模型的交叉检查。** 取 [repair (5)](annex/repair.md) 的实乘子 $a(p)=1+J(N-p)G(N-p)$，$G$ 用整个 $\mathcal S$，也可取该稿第 7 节的微调实乘子。沿 [test §4](annex/test.md) 对 $G\,G_{\mathcal R}$ 展开，乘积核的常数项为
$$
  A_{\mathcal R}=\sum_{s\in\mathcal R}h_s^2\varphi(s)/s^2,\qquad
  \liminf A_{\mathcal R}\ge13.4^2
     \sum_{\rm box}(.0005)^3x_{\min}y_{\min}z_{\min}>9.00\cdot10^{-7}.
$$
其余频率分母仍在 $[X^{.03175},X^{.87480}]$，每个系数 $X^{o(1)}$，与 $N$ 无关。用 test 原来的 $.00003$ 截断处理该非恒定部分，乘积核在截断前一致有界。对两个分母列连用加法大筛，归一均方根仍 $\ll X^{-.03175+o(1)}$。因此每个固定窗中再剔除 $O(X^{.9565+o(1)})$ 个目标，便有
$$
 \sum_{p\in I}a(p)(\log p)J(N-p)G_{\mathcal R}(N-p)
       = A_{\mathcal R} W V_Y^*(N)+O_C(W/Z^C),
 \qquad V_Y^*(N)\sim 2e^{-\gamma_{\rm E}}\mathfrak S(N)(\log Z)^2/Z .
$$
这里第一份真权用 (1)，$J^2=J$，而 $J$ 的常数项用低模分布。对比 (1)，高模线性检验直接分开两种输入，未使用改权的平方检测。上述剔除只用于评估模拟模型，**真实素数一侧不剔除任何偶数**。

## 5. 用短尾结果接长尾，保持原筛系数

首先处理 $e\le X^{\theta_s}$，也可另加仅依赖 $e$ 与该盒的限制。由第 4 节所述前缀支撑，每个非零倍数的额外素因子都小于 $q$。固定 $e$ 后
$$
 A_{se}=-\tfrac12\sum_j \lambda^+_{s,ej}/j,\qquad
 K_e(t)=\sum_{\ell m=e}\mu(m)1_{\ell\mid t}/m .
$$
这里 $ej$ 平方自由、与 $2Ns$ 互素，并且上筛通过。对其降序素数 $p_i$ 作奇位置检查，通行条件为
$$
 s\,\max\{ej,\ \max_{i\ {\rm odd}} (p_1\cdots p_i)p_i^2\}\le D
$$
并要求额外素数均小于 $q$。因此固定 $j,m$ 改用 $\ell$ 为额外小模数，外付 $1/(jm)$，合计只需固定对数幂。条件 $s$ 与另一列的比较按 [direct §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 分离。具体说，$ej$ 的最大前缀检验先在外块内计算，剩下是一个跨两列的乘积比较。$P,q,r$ 各自的区间和次序、盒号、所有小因子是否满足限制，只再增加有界次比较。每次比较在两侧可能取值的并集中赋秩，用有限 Fourier 分离的系数绝对和 $O(\log X)$。各小因子与两颗实际释放素数分处不交指数带。外块内可保留任意小因子条件。这里未为任意 $e$ 相位或整个模数相位申请额外平均。由第 3 节，整个短尾省固定幂。

对第二类，从程序所取的 $\theta=\theta_s$ 出发。记
$$
 a=\log_X k,\quad \xi=\theta-a\ge\theta/100,\quad
 \beta=\xi/24,\quad R_0=\lfloor X^\theta/k\rfloor+1.
$$
$k$ 是停止前已收进的前缀。它的全部素因子均至少 $X^\beta$。其余积 $f$ 的每一颗素数都小于 $X^\beta$，且只要 $k$ 的每一步合法，便可任意追加这样的 $f$。故得到互不重叠的整组 $v=skf$。归属于同一 $s$ 的所有 $e$ 均有唯一的前缀判定。不同 $s$ 亦不重叠，因为 $>N^{.035}$ 的部分正是 $s$。

记 $Q$ 为小于 $X^\beta$ 且不整除 $N$ 的奇素数集合。固定 $s,k$，将 $n$ 中 $sk$ 以外的因子拆成 $j l$，$j$ 的素因子全都至少 $X^\beta$，$l$ 仅用 $Q$。取 $E_j=\lfloor D/(s k j)\rfloor+1$。则
$$
 \sum_f A_{skf}K_{skf}(t)
       =K_{sk}(t)\sum_j\frac{c_{skj}}j\, f^{\pm}_{E_j}(t;Q).            \tag{4}
$$
右边仅计 $c_{skj}\ne0$，奇数颗用上筛，偶数颗用下筛。若级别小于筛素数上限，保留 $l<E_j$ 的显式检查。此式只用降序前缀以及
$\sum_{f\mid l}(f/l)K_f(t)=1_{l\mid t}$。它在 $E_j$ 很小时仍成立，因为下面不对该部分用渐近筛均值。

将 (4) 中级别换为 $\min(E_j,R_0)$。这份短筛的总贡献仍省固定幂。事实上 $K_k$ 按前述 $\ell m=k$ 展开，筛约数 $l<R_0$，故新模数 $\ell l\le k l\le X^\theta$。$k$ 的素因子都在 $l$ 的素因子之上，固定 $m,j$ 后由 $\ell l$ 的降序前缀恢复 $\ell,l$，至多约数次选择。也可在外侧先对所有分解求和。所有条件包括 $k$ 的贪心选择都只在小块上检查。$s$ 与小块的关联仍仅有 $s$ 乘以一个外块函数不超过 $D$ 的有限个比较。$j$ 依然只付 $1/j$ 调和和。这里不能把任意额外模数的求和估计直接逐项相加。

**定价长筛与短筛之差。** 只在 $E_j>R_0$ 时有差。$f^+_R$ 与 $f^-_R$ 夹住完全避开 $Q$ 的指示，因此差的绝对值至多 $G_{E_j}+G_{R_0}$，其中 $G_R=f^+_R-f^-_R\ge0$。不需要假设同号筛随级别单调。采用 [projection §2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的输入，在各个 $\ell\in Q$ 独立以 $1/(\ell-1)$ 命中的模型下，两份 $G_R$ 的期望各至多
$$
 \frac{\mathfrak S(N)}{\log N}
 \left(\frac4\xi \rho(23)+o(1)\right).                               \tag{5}
$$
$\rho$ 为 Dickman 函数。因为 $\log_X R\ge\xi$，级别与筛限的对数比至少 24，且所有参数在固定紧集内，即使其端点很大。若采用 [Suzuki 的 Lemma 14.7](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97) 作上游，应核对原 Rosser 前缀和均值归一化完全相同。

展开 $K_{sk}$ 并逐个取绝对值。对 $w\mid sk$ 的项，使用 [projection §4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的联合上筛，额外筛级别可取
$C=\lfloor H N^{-.498-\epsilon} w j\rfloor$。它的立方根超过所有 $Q$ 中的素数，且远小于窗口内素数。该估计给出的倍率小于 6，余类模数是 $sk/w$，$w\varphi(sk/w)=(1+o(1))sk$ 一致成立。端点费用为
$O(Z C E_j)$，乘 $1/(wj)$ 后合计
$\ll Z H N^{-\epsilon}\sum_s 1/s\sum_k 2^{\omega(k)}/k\sum_j1/j=o(B)$。
这里 $CE_j\ll H N^{-\epsilon}w/(sk)$，两个筛均如此。

对 $s$ 分别按盒的下端算得 $\limsup\sum_s1/s<.007$。对每个 $s$，取 $\theta_0=.000005$。由 Mertens，
$$
 \sum_k 2^{\omega(k)}/k
 \le\prod_{X^{\theta/2400}\le p\le X^{.99\theta}}(1+2/p)
 \le (24\cdot99)^2+o(1),\qquad
 \sum_j1/j \le .127\cdot2400/\theta_0+o(1).
$$
第二式用 $j<X^{.127}$ 且 $P^-(j)\ge X^{\theta_0/2400}$。再用 $|c_{skj}|\le 1/2$ 和 $\tau(s)=8$，合计 (5) 在 $B$ 单位下的价格上极限至多
$$
 \tfrac12\cdot8\cdot2\cdot6\cdot .007\cdot
       (24\cdot99)^2\cdot\frac{.127\cdot2400}{\theta_0}
       \cdot\frac{400}{\theta_0}\rho(23)
       <2.3\cdot10^{-13}.                                           \tag{6}
$$
程序按 $u\rho(u)=\int_{u-1}^u\rho(v)dv$ 用左端上和和向上取整得到 $\rho(23)<2.4\cdot10^{-35}$。最终第一类中已落入第二类的部分不再重算。其余第一类仅多一个内因子序列检查，仍按短尾估计。由此得到 (2)。

## 6. 真实支撑与账目

例如 $x,y,z$ 分别接近 $.0466,.0856,.2394$，盒号以 $.0465,.0855,.2393$ 为左端，$\theta_s\ge.005$。再取 630 颗互异素数，指数均在 $(.00019999,.00020001)$。它们全部低于 $.005/24$。令上述三坐标误差各不超过 $.000001$，则 $v$ 指数超过 $.49759$，每个受检前缀通过。若再插入一颗不小于 $P^-(v)$ 的素数，下一个偶前缀必失败，因 $.3716-.000003+633(.00019999)>.498$。所以 $A_v$ 仍为一份负半倍上筛均值，绝对值 $\gg\mathfrak S(N)/\log N$。该盒的调和质量有严格正的极限下界，但无需假定常数很大。改取足够大的固定偶数 $m$ 代替 630，选择每颗指数接近 $(.498-d)/(m+2)$，再把盒宽缩到上述两次前缀的严格余量内，就能使 $v$ 的指数任意接近 $.498$。这仅表示该类确实覆盖一部分很高的实际分母。

本稿的 $\mathcal V$ 与 [原表 (8)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/PROGRESS-2026-12-14.zh.md) 不交，因为 $v$ 在 $N^{.035}$ 以上的核心带标记且 $d\le.3925<.42125$。与 [projection §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 也不交，其收下组的大素数前缀若非空须小于 $N^{.37124}$，而这里的整个 $s$ 已超过。原窄试验 $d\in(.4214,.4254]$ 不在此处。与 [direct §1.1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 若有 $v\le N^{.3978}$，则 $\log_X e\le .0265+o(1)$，在 $q$ 处不可能通过后缀 $2x\le\log_X e+.000003+o(1)$。该稿的其他四个指定例子也没有本处的标记范围。

与 bridge (1) 可重合。若先扣除该稿，其后可把交集从 (2) 删去。因为 $q,r$ 是仅有两颗指数 $\ge .035$ 的普通素数，额外限制只在 $e$ 的降序表和固定的 $s$ 盒号上，有限个前缀比较即可分离，交集本身按 bridge 省固定幂。也可先收 (2)，再仅对补集应用 bridge。与其他任意另选投影或合数系数公式不自动相加。

**未覆盖的实质。** 选出的 $s$ 还不到模型积分下和的九分之一。即使在选区中，若 $e$ 的一颗大素因子就超过 $\theta_s$，或有多颗迅速越过门槛，(2) 没有给它们定价。例如该例 $s$ 后再添指数 $.030$ 的素数通过第四位检验，已不在两类中。除非能继续处理这些分母，否则不能据小常数 (6) 断言全部三素数标记损失都在预算内。
