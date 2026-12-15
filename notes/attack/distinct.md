# 两个不同目标的交叉和，以及长窗口内的例外数

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待独立复核

[所用的谱矩 (S7)](../pulse/Spectrum.md) · [原长步长估计](spectral.md) · [正移位的 Bessel 变换](translated.md) · [有限复算](distinct_check.py) · [原题的失败判据](../pulse/Solo.md)

## 1. 量词和结论

令 $X\le N\le2X$，$N$ 偶，$Z=\log X$。用 [projection §1](projection.md) 定义的两种真实筛系数及核
$$
 F_N(m)=\sum_{L<v\le D}A_vK_v(N-m).
$$
两端都可用各自的 $D,L$，只要求 $D\ll X^{.498}, L\gg X^{.37124}$，以及下文的支撑与分离条件。本文的窗口尺度 $H_0=X^h$ 满足
$$
                   .87125\le h\le1 .
$$
可以把固定常数倍留在 $\ll,\asymp$ 里。特别地，**本文不处理 $H$ 只有 $N^{.817}$ 的那一档**。

**解析前提。** 用 [Spectrum 的 (S7)](../pulse/Spectrum.md) 及该稿的大筛与谱归一化，在无穷尖点应用 [Pascadi 命题 3.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC9B30CB4824955671C7B018C473863A/S2050508626100250a.pdf/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-dollarn21dollar.pdf#page=16)。其中 (S7) 是仓库推导，保留为需复核的输入。大实相位另用[本次变换稿](translated.md)的 (7)。下列结论按这些前提陈述，没有进行 Lean 全证或 Jenkins 核验。

**两目标估计。** 取 $X\le N_1<N_2\le2X$。令 $J$ 为任一长度 $\ll H_0$ 的区间，$m\in J$ 时 $N_i-m\asymp X$，两者均为正。某个与目标无关的 $\nu>0$ 给出
$$
 \left|\sum_{m\in J\cap\mathbb Z} F_{N_1}(m)\overline{F_{N_2}(m)}\right|
              \ll H_0 X^{-\nu}. \tag{1}
$$
没有要求 $N_2-N_1$ 很大。第二个场甚至可以是
$\sum_{a\mid N_2-m,\ a\ll X^{.498}}b_a$，$|b_a|\le X^{o(1)}$，上界一致，无需分解。第一个场必须保留可分离的模数权。两者可以分别取自己的窗口和参数。在筛权支撑内附加指定标记、指定两颗普通素数及其指数带、或总量比较等有界次秩比较也允许。因此[此前改权模型的 $Pqr$](../barrier/README.md) 连同实际支撑上至 $N^{.498}$ 的全部小尾部可作为独立的一组。该组按 $v$ 中大于 $N^{.035}$ 的部分识别，原模型用 $X$ 为底的边界保留原样。

**同一位置的例外数。** 在任一固定长度 $\ll H_0$ 的区间 $J_0$ 内，每个目标可任取自己的一个子区间 $I_N\subset J_0$，仍要求 $N-m\asymp X$。取共同的权 $u(m)$，满足 $\sum_{J_0}|u(m)|^2\ll H_0 Z$。对任一固定 $c>0$，
$$
 \#\left\{N:\left|\sum_{m\in I_N}u(m) F_N(m)\right|
                       \ge cH_0/Z\right\}\ll_c Z^{10}. \tag{2}
$$
每个 $N$ 只计一次。这里允许每个目标选择自己的合法窗口，甚至使用同一个 $J_0$ 内使左边最大的子段。真权在 $p\le2X$ 的素数上取 $u(p)=\log p$、其余为零时满足该二矩条件。若用到的子段很短，阈值仍按 $H_0$ 而非其实际长度计算。

**对原题的含义。** 使用 [Solo 的失败归约](../pulse/Solo.md)，若某个 $H\ge N^{.87125}$ 的合法窗口失败，它在 $I_N$ 上使真权和低于 $-.0047\mathfrak S(N)|I_N|/\log N$。由于 $\mathfrak S(N)\ge C_0>0$ 且 $|I_N|\asymp H$，对 $H\asymp H_0$ 按位置分盒，应用 (2)。于是
$$
 \#\{N\in[X,2X]:\exists\text{失败窗口},\ H\ge N^{.87125}\}
    \ll X^{.12875} Z^{10}. \tag{3}
$$
这里是**任意位置**，并非全域只有对数个例外。对每一长度档只需 $O(1+X/H_0)$ 个有固定扩大的盒覆盖所有起点。按 $H_0$ 从 $X^{.87125}$ 倍增到 $O(X)$ 后，位置费用是几何级数。若只看 $A=0$ 且仍要求较长的 $H$，每档只用一个盒，得到 $O(Z^{11})$。两端比较可参见[以往的计数范围](../pulse/HourPairs-cross.md)。本稿依赖不同的解析假设。

## 2. 换一个整数变量，先处理与目标差不互素的部分

置 $n=N_2-m$，$M=N_2-N_1$，则 $1\le M\le X$，$n,n-M\asymp X$。利用 $K_v$ 为偶函数，第一场的变量变成 $M-n$。第二场展开后是步长 $a\mid n$，系数上界 $O(Z^2)$ 即足够，因为 $|A_v|\ll Z$ 且 $\sum_{a\mid v,\ v\le D}a/v\ll Z$。

对第一场把 $w=(v,M)$ 先取出。若 $w>X^{.001}$，给定 $w$ 的余下核绝对和逐点为 $X^{o(1)}$，由 $\sum_{d\le D}|K_d(t)|\ll Z\tau(|t|)$（平方自由的 $d$，$t\ne0$）即得。另一方面
$$
 \sum_n |K_w(M-n)|\ll 2^{\omega(w)}(H_0/w+1)
$$
其中 $n$ 只取所用区间。对 $w\mid M$ 求和，付出 $O(H_0 X^{-.001+o(1)})$，包括步长侧的点值约数损失。这里首次用到 $M\ne0$。

对其余 $w$ 固定后，在 $K_w(M-n)$ 展开 $b\mid w$。因为 $b\mid M$，指示为 $b\mid n$，新步长是 $[a,b]$。给定新值恢复 $a$ 只有约数种选择。重新记新步长为 $a$，有
$$
 a\ll X^{.499},\quad v=w v',\quad (v',M)=1,\quad v'\gg X^{.37024}.
$$
固定的 $w,b$ 总数是 $X^{o(1)}$。把原模数支撑条件仍放在 $wv'$ 上，$w$ 的位置可预先指定。将 $n$ 区间端点以 $H_0X^{-\epsilon}$ 厚度向内平滑，极短区间直接用点值界。平滑费用 $O(H_0X^{-\epsilon+o(1)})$。以 $\psi(t)$ 记平滑测试，$t\asymp X$，$t-M\asymp X$，第 $j$ 阶导数 $\ll_j (X^\epsilon/H_0)^j$。

对 $n=a l$ 在 $K_{v'}$ 展开 $s\mid v'$。若 $(a,s)>1$ 则无解。否则在 $l$ 上用 Poisson。零频先求完整的 $s$ 和，对每个 $v',a$ 得
$$
 \frac{\int\psi}{a v'} \sum_{s\mid v',\ (s,a)=1}\mu(v'/s)
 =\frac{\int\psi}{a v'}\mu(v')1_{v'\mid a}.
$$
乘回 $A_{wv'}$、步长系数后，合计 $\ll H_0 X^{o(1)}\sum_{v'\gg X^{.37024}}(v')^{-2}$。非零频的核为
$$
 \frac1{as}\int \psi(t)
       e\left(\frac{j M\bar a}{s}-\frac{jt}{as}\right)dt,\qquad
 e(z)=\exp(2\pi i z),\qquad 0<|j|\ll X^{2\epsilon}as/H_0 . \tag{4}
$$
另有来自 $K_{v'}$ 的 $\mu(v'/s)s/v'$。分部积分可去掉更高的频率。

## 3. 选出参与平方的因子

取 $a\asymp U=X^\alpha,\ s\asymp V=X^\sigma$。令 $\eta=\alpha+\sigma-h$，$\mathcal J=UV/H_0$。本节起 $\ll_*$ 容许 $X^{O(\epsilon)+o(1)}$ 损失。二进端点和固定倍数引起的 $o(1)$ 不再写出。由 (4)，只需
$$
 .37225-O(\epsilon)\le\sigma\le .498,\qquad
 \eta\le\sigma-.37225 .
$$
将 $s=cd$，先把标记（若有）放进 $d$，其余从大到小扫描，乘入后不超过 $X^{.360}$ 就放进 $d$，否则放进 $c$。若标记已被删去，则从空积开始。标记不超过 $X^{.346+o(1)}$。由 [spectral (3)](spectral.md)，任一普通位置的前缀积乘该位素数不超过 $X^{.498+o(1)}$，对 $s$ 仍成立。最后被拒绝的那颗素数记作 $p$，拒绝前的两部分为 $c',d'$。由 $d'p>X^{.360}$ 和 $c'd'p^2\ll X^{.498}$ 得 $c=c'p\ll X^{.138}$。记 $c\asymp C=X^\gamma,\ d\asymp P$。于是
$$
       \sigma-.360\le\gamma\le.138,\qquad \gamma-\eta\ge.01225 . \tag{5}
$$

分离过程沿用 [spectral §2](spectral.md)。在 $A_{wv'}$ 中把原筛分母写成 $s r$，$r$ 包括 $w$。固定 $r$ 及位置后，$A_{wv'}$ 的单项乘 $\mu(v'/s)s/v'$ 含有因子 $w/r$；由于 $w\mid r$，该因子只付调和和。各素数属于哪一部分、标记和贪心选择、$wv'$ 的大小，均由位置和 $O(1+\omega(sr))$ 个分侧量的大小比较确定。$(s,M)=1$ 分给两侧。分离为 $u_c v_d$，不把 $(c,d)=1$ 的原始共同限制遗留到 $d$ 求和中。

具体地，先在原场上丢掉 $\omega(sr)>\epsilon_1\log X/\log\log X$ 的项，绝对费用至多
$H_0 X^{o(1)}\sum \mu^2(n)3^{\omega(n)}/n\ll H_0 X^{-\epsilon_1/2+o(1)}$，和限这些大 $\omega(n)$ 的 $n\ll X^{.498}$。给每个素因子附加 $\sqrt{\log X}$ 即得。其余项用秩比较付 $X^{O(\epsilon_1)+o(1)}$，$\epsilon_1$ 在得到 (4) 之后的固定参数余量后再选。此删除在第 2 节固定 $w$ 之前进行，以免误把 $w$ 当作只有少量素因子的数。原场上单个 $n$ 的 $K_v$ 绝对费用 $\ll H_0 3^{\omega(n)}/n$，已包括所有 $v\mid n$。

## 4. 平方、完成和两条坐标轴

固定同一个积分变量 $t$ 后，对 $(a,d)$ 用 Cauchy，消去它们的系数。除以 $H_0$ 后的平方至多为下式的上确界乘 $X^{o(1)}$，
$$
 \frac1{UPC^2}\sum_{a,d} f(a/U)g(d/P)
  \left|\sum_{c,j,\ (a,cd)=1}u_c
     e\left(\frac{jM\bar a-jt/a}{cd}\right)\right|^2 . \tag{6}
$$
这里 $f,g$ 为固定非负平滑上包，$u_c$ 已吸收 $C/c$。频率截点统一到二进盒上界。$(c,M)=1$ 留在 $u_c$ 中。$a,d$ 在平方以后扩大到所有整数，无需继续要求 $d$ 与 $M$ 或 $c$ 互素。

固定两份 $c_1,c_2$，置
$$
 g_0=(c_1,c_2)\asymp G=X^\Delta,\quad q=[c_1,c_2]\asymp C^2/G,\quad
 k=(j_1 c_2-j_2 c_1)/g_0.
$$
这样的对至多 $O(C^2/G)$。令 $K=\mathcal J C/G$，则 $|k|\ll_* K$，各 $k$ 的重数至多 $B_0\ll_*1+\mathcal J G/C\ll_*G$。$k=0$ 时两频都是相应互素部分的同一个非零倍数，没有加一项。因此零差费用 $\ll_*\mathcal J/C$。其余沿 $a$ 做 Poisson，含 $1/U$ 的 $a$ 和变成
$$
 \sum_{j'\in\mathbb Z}\frac{S(Mk,j';dq)}{dq}
        \int f(y)e\left(-\frac{tk/(Uy)+j'Uy}{dq}\right)dy , \tag{7}
$$
$S(A,B;d)=\sum_{a\bmod d}^{*}e((A\bar a+Ba)/d)$。因 $M\ne0,\ (M,q)=1$，$j'=0$ 一项用 Ramanujan 和。对 $k\ne0$，
$\sum_{d\asymp P}(d,Mk)\ll_*P$，而 $(q,k)\le|k|$。把 (6) 的剩余系数、频率对数及 $c_1,c_2$ 对数乘回，费用至多 $\ll_* \mathcal J^3/(GV)$。由 (5) 及 $\alpha\le.499$，
$$
       \eta-\gamma\le-.01225,\qquad 3\eta-\sigma\le-.12075 .
$$
这两条轴的估计都不能直接把 $M$ 换成零。

## 5. 小实相位只用 Weil 界

剩下 $k j'\ne0$。由 (7) 中的实积分可截到 $|j'|\ll_* L_1=X^{1-h}Pq/U$。取二进段 $K'\ll_* K,\ L''\ll_*L_1$，分别为 $|k|,|j'|$ 的长度尺度。置
$$
 T=\frac{4\pi\sqrt{t K' L''}}{Pq},\qquad T\ll_* X^{1-h}.
$$
注意 $T$ 含 $t$，不是 $\sqrt{M/t}\,T$。若 $T\le X^{.001}$，对 (7) 的积分只取常数界。按 [Weil 界](https://arxiv.org/pdf/2611.34917#page=7)，
$$
 \frac{|S(Mk,j';dq)|}{dq}\ll_* (Pq)^{-1/2}(Mk,j')^{1/2}.
$$
固定非零 $Mk$，在 $0<|j'|\ll L''$ 上将公因子开方求和至多 $O_*(L'')$，因为只需对 $r\mid Mk$ 数非零倍数。不付 $\sqrt M$。按 (6) 合计，$B_0$ 被标签数中的 $1/G$ 吸收。该段费用至多
$$
 \ll_* \frac{K'L''}{\sqrt{Pq}}\ll_*X^{.002}(Pq)^{3/2}/X
       \ll_* X^{.002+1.5(.498+.138)-1}=X^{-.044+O(\epsilon)+o(1)} . \tag{8}
$$
因此 $M$ 很小时，无需对趋于零的 Bessel 自变量硬用大自变量估计。

## 6. 大实相位保留移位的方向

若 $T>X^{.001}$，除去任意省幂项，(7) 只余 $k,j'$ 同号、两项实相位尺度可比的段。因为我们选择了**较大的目标**作步长侧，$M>0$ 且 $t-M\asymp X$。实际的 Bessel 自变量尺度为 $Y=\sqrt{M/t}\,T$，驻相主振荡的相位系数为 $\beta=\sqrt{t/M}>1$，$1-\beta^{-1}$ 有固定正下界。故 [translated (7)、(10)](translated.md) 对全部这些目标给出谱长 $TX^\epsilon$ 及总变换费用 $O_*(T^{-3/2})$。该稿在实 Maass 核的两个根附近保留消去，包含 $Y\to0$ 的情形。

对固定的 $c_1,c_2$，$d$ 跑过 Kuznetsov 公式的完整模数 $dq$。两端几何指标为 $M|k|,|j'|$。$k$ 侧权的二范数 $\ll_*B_0\sqrt{K'}$，另一侧模长 $\ll_*1$。应用 (S7)，两频及 $d$ 的费用至多
$$
 \ll_* \frac{B_0\sqrt{K'L''}}{T^{3/2}}
     \left(T^2+\frac{\sqrt M}{q}\right)^{1/2}
     \left(T^2+\frac{K'L''}{q}\right)^{1/2}. \tag{9}
$$
(S7) 所有 $o(1)$ 损失按共同的多项式上界 $X$ 读取，包括 $M=1$。其证明只用指标的约数界和支撑长度，并无 $M$ 的下限增长条件。几何权已包括 $g(d/P)$。不能在 (9) 外再数 $d$。

因 $K'L''/q\asymp T^2 P^2 q/X$ 且 $P^2 q\ll V^2\ll X^{.996}$，最后一个根号 $\ll T$。写 $\lambda=\log_X T$，将 $\sqrt{K'L''}/T\asymp Pq/\sqrt X$ 代入，按 (6) 合计。$\Delta$ 的负贡献为一份，第一根号至多退还半份。平方后指数至多
$$
 2\gamma-\tfrac12+\tfrac12\lambda+
     \tfrac12\max(2\lambda,.5-2\gamma)
 \le \max\{2\gamma-.5+1.5(1-h),\ \gamma-.25+.5(1-h)\}.
$$
右边两支分别不超过 $-.030875$ 和 $-.047625$。所有估计均有严格余量。先在固定参数下选择足够小的 $\epsilon$，再选分离的 $\epsilon_1$。大素因子数丢弃和边缘平滑的节省各自保留，遂得 (1)。

## 7. 还剩多少个例外

在 (2) 中对每个坏目标只选一段，并乘模长为 1 的常数使该和同向。记目标数为 $J_*$。每个目标自身的平方和满足
$$
 \sum_{m\in I_N}|F_N(m)|^2
 \ll Z^4\sum_{m\in I_N}\tau(N-m)^2\ll H_0 Z^7 .
$$
第一步用 $|A_v|\ll Z$ 及第 2 节的约数界。第二步用 $\tau^2\le\tau_4$，在四个因子中删去最大的，余积 $\ll X^{3/4}$，每个余积有 $\ll H_0/d$ 个倍数，最后用三重调和和即可。真素数的输入二矩 $\ll H_0 Z$ 可用 Brun–Titchmarsh 或[短区间素数定理](https://arxiv.org/pdf/2405.20552#page=2)；也可只用下面的初等方法。对长度 $O(H_0)$ 的正整数区间，数至多 $X^{.1}$ 的素数后，对其余整数作普通 Selberg 上筛即得 $\ll H_0/Z$，只需固定次数的幂余量。

在 $m$ 上作一次 Cauchy。对两个不同目标取两段的交集用 (1)，得
$$
  (cJ_* H_0/Z)^2
       \ll H_0 Z\left(J_*H_0Z^7+J_*^2 H_0 X^{-\nu}\right).
$$
对充分大 $X$ 吸收第二项。于是 $J_*\ll_c Z^{10}$，导出 (2)、(3)。同一论证对 $\sum|u|^2\ll H_0 Z^2$ 给 $Z^{11}$，不必使用任何素数计数。

**尚不能据此去掉最后一个例外。** 取 $J_*=1$ 时只剩自身平方和。若为同一目标人工复制两个标签，$M=0$ 使第 2 节的稀少公因子处理、第 4 节的零加法频率和第 6 节的同号变换均失去前提。这里证明的是两个不同中心的交叉和估计，尚无同样力度的单中心带素数权估计。

[有限脚本](distinct_check.py) 检查零频、剥去公因子、模数分割、完整剩余类和及端点有理数。它没有验证 Kuznetsov 公式、谱矩、上游筛法或某个实际偶数区间的 Chen 下界。
