# 一颗小素数能读出多少损失

2026 年 12 月 15 日 · joodty 与 GPT · 研究稿，待独立复核

[反例原文](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) · [全体素数基线](mass.md) · [补权模型](repair.md) · [有限检验](test_check.py)

## 1. 一次余类对比

只取 [thin](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 中的远端窗口。采用 [mass §1](mass.md) 的记号，$Z=\log X$，$H_2=\log Z$，$Y=X^{1/H_2^2}$。$I$ 中的素数均大于 $Y$。输入 $u(p)=a_p\log p$，$a_p\in\mathbb R$， 只在素数处取值，真输入为 $a_p=1$。令 $J(t)$ 表示 $t$ 不被任何小于 $Y$ 的奇素数整除。假定 $a_p\ne1$ 只发生在 $J(N-p)=1$ 的点，这包括原删除规则与 [repair](repair.md) 的双向改权。

选一颗奇素数 $q\le Z^2$，要求 $q\nmid N$。充分大时必有这样的素数，因为这些素数的积超过 $2X$，且 $Z^2<Y$。对数组 $b$ 定义
$$
 D_q(b)=(q-1)\sum_{\substack{p\in I\\p\equiv N\bmod q}}b_p\log p
                              -\sum_{p\in I}b_p\log p .
$$
这是同一模数内的对比，等于把指定类与其他每个可逆类逐一相减后求和。[Timofeev 短区间分布估计，见 Koukoulopoulos 式 (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 给出对每个固定 $C>0$ 都有
$$
 |D_q(1)|\ll_C W Z^{-C}.                                            \tag{1}
$$
确实，$W\asymp X^{.87125}$，取原估计的精度为 $C+3$，可同时用于模 $q$ 与模 1。所有改动都避开指定类，因此
$$
 D_q(a)-D_q(1)=\sum_{p\in I}(1-a_p)\log p,\qquad
 D_q(2a-a^2)-D_q(1)=\sum_{p\in I}(1-a_p)^2\log p=:V .              \tag{2}
$$
平方按点计算。第二式也可直接输入 $2u(m)-u(m)^2/\log m$，在 $I$ 中全体整数上作同样的对比。它对真实素数权给出原输入，对一次删去与一次加倍给出相同罚量。对 $0/1$ 输入，两个检测值完全一致。若改动不再避开指定余类，式 (2) 就不能照搬。

## 2. 最短的预算证明

在 [mass §2](mass.md) 选出的每个窗口和相应的不同偶目标上同时有
$$
      |T_N|\le .0001 B_N,\quad T_N(\mathcal P)<-.0096 B_N .
$$
其中 $T_N=\sum_{p\in I}(\log p)F_N(p)$，$T_N(a)$ 在每一项另乘 $a_p$。第一条是筛选见证的附加条件，不能假设对任意目标成立。

用 [mass §3](mass.md) 的初等估计 $\sum_{p\in I}(\log p)F_N(p)^2\ll W Z^8$，得到
$$
                  |T_N(a)-T_N|^2\ll V W Z^8 .                     \tag{3}
$$
仅此就能回答检验问题。原薄删见证至少改变 $.0095 B_N$，故 $D_q(1_{\mathcal P})\gg W/Z^{10}$。要求 $|D_q(2a-a^2)|\le W/Z^{11}$，由 (1)–(3) 即有
$$
          |T_N(a)-T_N|\ll W/Z^{3/2}=o(B_N).
$$
特别地，充分大时 $T_N(a)\ge-.0002 B_N>-.0047 B_N$。对纯删点，可以随意选顺序加回遗漏素数，直至满足该检测值，最迟补齐时必满足。这个证明不用下面的精细估计。

[rough §6](rough.md) 给出只在 $J=1$ 上的二矩上界，代替 (3) 后
$$
       |T_N(a)-T_N|^2\ll V B_N H_2^{42}.
$$
于是同一个检测阈值可放宽到 $W/Z^{1+\epsilon}$，任意固定 $\epsilon>0$ 均可。例如取 $W/Z^2$。对纯删点，额外损失达常数倍 $B_N$ 时，删量至少为 $\gg B_N/H_2^{42}$；原构造删量又不超过 $O(B_N H_2^4)$。删去的对数质量占比在对数幂意义下为 $Z^{-1+o(1)}$。阈值和上下界都是渐近结论，没有给出可执行的有限起点。

## 3. 若输入保留全部低模统计，可把二次检测下界加强

令 $\eta_p=a_p-1$，假定
$$
 \mathcal L=\sum_{d\le L}\max_{b\bmod d}
   \left|\sum_{p\in I,\ p\equiv b\bmod d}\eta_p\log p\right|
       \ll_C W/Z^C\quad\text{对每个固定 } C>0.                       \tag{4}
$$
这里 $L=\lfloor N^{.37124}\rfloor$。这是 [repair (3)](repair.md) 的一部分。使用 [divisor (6)](divisor.md) 的精确恒等式
$$
 F_N(p)=G_0(N-p)-Q(N-p),\qquad
 G_0(t)=\sum_{d\mid t}c_d,\quad Q(t)=\sum_{d\le L,\ d\mid t}B_d,
 \quad |B_d|\ll Z^2 .
$$
$G_0$ 是原始全筛，区别于 repair 中用于定义改权的三素数和。由 (4)，$Q$ 部分总改变量至多 $O(Z^2\mathcal L)$。以下给出独立的初等上界
$$
                 \sum_{p\in I}(\log p)J(N-p)G_0(N-p)^2
                    \ll B_N H_2^8 .                                 \tag{5}
$$
故
$$
 |T_N(a)-T_N|\ll Z^2\mathcal L+\sqrt{V B_N H_2^8}.                  \tag{6}
$$
只要 (4) 和额外损失 $\ge .0095 B_N$ 同时成立，便有 $D_q(2a-a^2)\gg B_N/H_2^8$。该论证不调用 rough 的振荡估计或 fullmom 的短窗协方差。

**证明 (5)。** 记 $\omega(t)$ 为不同素因子数。由 $|c_d|\le1$ 且仅支撑平方自由数，$G_0(t)^2\le4^{\omega(t)}$。对每个素因子独立以概率 $3/4$ 选入积 $d$，则 $\mathbb E\log d\le(3/4)\log(2X)$。用 Markov 并注意 $1-.75/.86>1/8$，
$$
 4^{\omega(t)}\le8\sum_{\substack{d\mid t,\ d\le(2X)^{.86}\\d\ \mathrm{sf}}}
                              3^{\omega(d)} .                       \tag{7}
$$
对 $t=N-p$，仅需考虑所有素因子都 $\ge Y$、且 $(d,N)=1$ 的 $d$，因为 $p>d$。对此类 $d$ 有
$$
 \sum_{\substack{p\in I\\p\equiv N\bmod d}}(\log p)J(N-p)
                     \ll \frac{B_N H_2^2}{d}+O(Z X^{.000034}).      \tag{8}
$$
为说明这一点，给整数 $m$ 加 [mass §5](mass.md) 的非负平方上筛 $U(m)$，$R=X^{.000002}$。对 $J(N-m)$ 略去整除 $N$ 的小素数限制，再取不超过 $.00003 H_2^2$ 的最大偶阶容斥上界 $J^+$。它非负，展开有至多 $X^{.00003}$ 项。每个 $U J^+ 1_{d\mid N-m}$ 展开项按同余计数，实区间和等于独立均匀模型中的均值乘 $W$ 再加 $O(X^{.000034})$，因为 $U$ 至多有 $R^2$ 个有界系数项。

给定不整除 $N$ 的素数处 $N-m$ 的整除指示，$J^+$ 和 $1_{d\mid N-m}$ 都已固定。由 [mass §5](mass.md) 的条件上筛界，可以把均值中的 $U$ 换成常数倍的事件“$m$ 不被任何 $\le R$ 的奇素数整除”。该事件概率 $\ll1/Z$。在事件内 $d\mid N-m$ 的条件概率至多 $1/\varphi(d)\ll1/d$，因为 $d$ 只用大于等于 $Y$ 的素数。与之独立的 $J^+$ 使用的各素数 $\ell<Y<R$ 的条件命中率为 $1/(\ell-1)$。由偶阶容斥与前一阶夹住的误差 $\ll_C Z^{-C}$，其均值为
$$
 V_Y^*(N)+O_C(Z^{-C}),\qquad
 V_Y^*(N)=\prod_{\substack{2<\ell<Y\\\ell\nmid N,\ \ell\ \mathrm{prime}}}
             \left(1-\frac1{\ell-1}\right)
       \asymp \mathfrak S(N) H_2^2/Z .
$$
最后乘素数对数权上界 $O(Z)$ 即为 (8)。将 (8) 代入 (7)，误差合计 $X^{.860034+o(1)}=o(B_N)$，主项另付
$$
 \prod_{Y\le \ell\le 2X,\ \ell\ \mathrm{prime}}(1+3/\ell)
             \ll (\log X/\log Y)^3=H_2^6 .
$$
这就得到 (5)。

## 4. 对有补偿的具体模型，算出二次检测的主项

仍在每一固定窗内，允许在 [repair §1](repair.md) 的例外集中再并入 $O(X^{.9998})$ 个目标。以该文的 $\mathcal S,h_s$ 定义
$$
 A_*=\sum_{s\in\mathcal S} h_s^2 \varphi(s)/s^2\asymp1 .
$$
上界来自三段素数倒数和，下界来自该区域严格内点 $(.05,.06,.30)$ 附近的小盒与素数倒数和，常数不随 $X$ 改变。这里 $\asymp1$ 仅指正的常数上下界。此时对任意固定 $C$，
$$
 D_q(2a-a^2)=
 \begin{cases}
  A_* W V_Y^*(N)+O_C(W/Z^C),&\text{实乘子},\\
  W V_Y^*(N)+O_C(W/Z^C),&\text{整数乘子}.
 \end{cases}                                                        \tag{9}
$$
所以两者的二次偏差都是 $\asymp B_N H_2^2$。由 [repair (3)](repair.md)，一次偏差却可省任意固定对数幂。

**推导。** 由低模分布，逐个目标都有 $\sum_{p\in I}(\log p)J(N-p)=W V_Y^*(N)+O_C(W/Z^C)$，按 (8) 中的上、下容斥直接用真实素数余类估计，所有模数均小于 $L$。整数权在 $J=1$ 上原先只取 $0,2$，故 $(1-a_p)^2=1$，只在计数校正时改回至多 $Z\sqrt W$ 个点。实权的 Gram 校正为 $O_C(Z^{-C})$，故只需计算 $\sum_{p\in I}(\log p)J(N-p)G(N-p)^2$，其中 $G=\sum_s h_s K_s$。

逐素数使用 $K_\ell^2=(1-2/\ell)K_\ell+(\ell-1)/\ell^2$，则 $G^2-A_*$ 为 $K_v$ 的线性组合，非空的 $v$ 均平方自由且 $X^{.03175}\le v\le X^{.87480}$。每个系数 $X^{o(1)}$，因为保留的素数至多有 $3^{\omega(v)}$ 种归属，消掉的共同部分 $c$ 付 $\sum_{c\le X}1/c$。用 [repair (7)](repair.md) 把 $J$ 换成 $J_0$，此处用其证明中对 $|J-J_0|$ 的估计和 $G^2=O(1)$。展开 $J_0$ 为 $K_b$ 的和，系数 $O(Z)$，$b\le X^{.00003}$ 只用 $<Y$ 的素数。于是 $J_0(G^2-A_*)$ 仍为同类型的和，分母范围变为 $[X^{.03175}, X^{.87483}]$，系数独立于 $N$。

按 [repair (8) 第一行的证明](repair.md) 取 $d=1$，对每个分母档 $v\asymp V_0$ 连用两次加法大筛。对 $N$ 的均方根除以 $W$，逐档上界为
$$
 X^{o(1)}(V_0^{-1}+W^{-1/2}+X^{-1/2}+V_0/\sqrt{XW})
 \le X^{-.03175+o(1)} .
$$
合计后丢掉归一化误差超过 $X^{-.01}$ 的目标，至多 $O(X^{.9565+o(1)})$ 个。结合 (1)–(2) 就得 (9)。

## 5. 离原目标还缺哪一步

在原删点与补权两种试验上，检测均有定量余量。但 $a_p=1$ 时 (2) 的右边恒为零。即使 (1) 与 (4) 都成立，(6) 对原始场 $T_N$ 的符号仍没有信息。要解决逐目标问题，还需一条直接控制全体素数与真实筛权相关性的下界，且必须覆盖可能孤立的目标。这些测试没有建立那条下界。
