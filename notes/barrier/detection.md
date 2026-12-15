# 怎样识别多窗口补偿

[补偿权的构造](trial-adversary.md) · [单侧 Möbius 公式](separated.md) · [有理数检验](detection_check.py)

三轮测试中的第三轮有一个前提，窗口以外的素数权不变。允许它们变化，[补偿模型式 (M)](trial-adversary.md)就能使被检查的合数约数和与真权精确相同，而原始窗口内的负向信号仍超过两倍预算。本节列出两项进一步的检验。仅第一项要用原模型的特殊三因子构造，第二项适用于更一般的改权。

## 1. 不带正负号的截断约数个数

仍采用固定远端窗口及原来按 $h_s$ 加权的改权。设 $K=X^{.008}$，记 $\Delta(p)=\alpha(p)-\log p$。窗口内的改动固定为 $\Delta(p)=(\log p)J(N-p)$。此外，允许任意改变 $p\in I/k$ 上的权，$2\le k\le K$，其余数仍用 $\Lambda$。取
$$
 E(m)=\sum_{d\mid m}\alpha(d)-\log m,\qquad
 G_N(n)=1_{(n,N)=1}\sum_{\substack{d\le D\\d\mid N-n}}1,\qquad
 V_b=\sum_{m\in I/b}G_N(bm)E(m).
$$
$G_N$ 可理解为数一数有多少个不超过 $D$ 的约数命中，另外只保留与 $N$ 互素的输入。这里没有使用 $\alpha$ 来定义 $G_N$。

**结论。** 对补偿构造保留的典型偶数，不论在那些较小窗口上怎样改权，都有
$$
 \max_{b\le K} b|V_b|/W\ \ge\
 \frac{.00043985\cdot.0726}{.008}-o(1)>.00399 . \tag{16}
$$
这条下界的归一化是 $W$，与 $F_N$ 的预算单位 $B$ 不同，不能直接相减。若外部改动扩展到 $I/k,\ k\le X^{.024}$，同一证明把分母 $.008$ 换成 $.024$。

**证明。** 由于所有改动素数都大于 $W$，每个在 $I$ 里只有一个倍数。对每个 $b$ 代入 $E(m)=\sum_{p\mid m}\Delta(p)$，于是
$$
 \sum_{b\le K}\mu(b)V_b=\sum_{p\in I} G_N(p)\Delta(p).
$$
外部素数的系数正好有因子 $\sum_{b\mid k}\mu(b)=0$。令
$$
 M_N=\sum_{\substack{d\le D\\(d,N)=1}}\frac{R_d}{\varphi(d)},
 \qquad R_d=\sum_{s\mid d}h_s\varphi(s)/s .
$$
由[转移估计 (I)](trial-adversary.md)的 $k=1$ 情形，右端为 $W M_N+O_A(W/Z^A)$。与 $N$ 不互素的窗口素数至多 $O(1)$ 个，成本至多 $X^{o(1)}$。反过来，留下的互素数命中的 $d$ 自动与 $N$ 互素。

对 $V\ge X^{.008}$，有
$$
 \sum_{\substack{j\le V\\(j,N)=1}}\frac1j
 =\frac{\varphi(N)}N(\log V+O(\log\log X))+O(\tau(N)/V).
$$
用 $\sum_{d\mid(j,N)}\mu(d)$ 展开调和和，欧拉乘积的对数导数项为 $\sum_{p\mid N}(\log p)/(p-1)=O(\log\log X)$，可按 $p\le\log X$ 与其余分开。对 $d>V$ 延伸主项时 $(1+\log(d/V))/d\le1/V$。同一推导也适用于 $V\ge X^{.008}/2$。

在 $d=sj$ 上用 $\varphi(sj)\le s\varphi(j)$，$D/s\ge(1-o(1))X^{.0726}$，$\varphi(s)/s=1+o(1)$，得到
$$
 M_N\ge(.0726-o(1))\frac{\varphi(N)}N(\log X)
                 \sum_{(s,N)=1}h_s/s
 =(.0726\cdot.00043985-o(1))\frac{\varphi(N)}N\log X .
$$
当 $(b,N)>1$ 时 $V_b=0$。故反演左边只需付 $\sum_{b\le K,(b,N)=1}1/b$，代入上面的调和和即得 (16)。

### 补偿系数还能给出更强的检测

这里只看[拉盖尔系数](trial-adversary.md)及同样支撑上的有界替代系数。对允许的素数集 $\mathcal P$ 的所有子集乘积 $b$，写 $z_b=b\sum_{b\mid k}\beta_k/k$。支撑外置零。记
$$
 H_*=\sum_{q\in\mathcal P}1/(q+1),\quad
 D_*'=\prod_{q\in\mathcal P}(1+1/q).
$$
在此段 $D_*'$ 仅是归一化常数。由反演，
$$
 \sum_b\frac{\mu(b)z_b}b=1,\qquad
 \sum_b\frac{\omega(b)\mu(b)z_b}b=-\sum_{q\in\mathcal P}\frac{\beta_q}q .
$$
因为 $\sum_{b\mid k}\omega(b)\mu(b)$ 只在 $k$ 是素数时取 $-1$，其余平方自由 $k$ 都给零。权 $1/(bD_*')$ 下，各素数独立以概率 $1/(q+1)$ 入选，$\omega(b)$ 的均值为 $H_*$，方差至多 $H_*$。两式相减并用 Cauchy，得到
$$
 \max_b |z_b|\ge
 \frac{H_*-\sum_q|\beta_q|/q}{D_*'\sqrt{H_*}} .
$$
$|\beta_q|\le1/45$，而 $H_* \sim H_1=\log\log X$，$D_*'=(.001+o(1))\log X/H_1^4$。因此下界为 $\gg H_1^{9/2}/\log X$。与上界 $(\log X)^{-1+o(1)}$ 相容，锁定的是对数指数 1，不是精确最优常数。

对式 (L) 校准后的系数，按 (N) 求和得 $bV_b/W=z_b M_N+O_A(Z^{-A})$。互素指示只会再丢掉 $p\mid N$ 的至多常数个大素数，每个涉及一个 $kp$，代价可忽略。故这套补偿下 $\max_b b|V_b|/W\gg H_1^{9/2}\varphi(N)/N\gg H_1^{7/2}$，最后用 Mertens 乘积估计。也就是说，$F_N$ 检验可在每个小窗口都变弱，换成截断约数个数后，至少有一个小窗口中的同类偏移会增长。

## 2. 一个窗口的短 Möbius 和

若可以直接按 $m$ 加权，不必搜索 $b$。对任意 $K<R$，令
$$
 L_K(m)=\sum_{d\mid m,\ d\le K}\mu(d).
$$
若只动 $p\in I/k,\ 1\le k\le K$ 的素数且 $l/K>\max(K,W)$，那么每个被改变的素数在 $I$ 内唯一的倍数为 $kp$，且 $L_K(kp)=1_{k=1}$。于是
$$
 \sum_{m\in I}L_K(m)F_N(m)E(m)
 =\sum_{p\in I}\Delta(p)F_N(p).
$$
这也能检测第一项允许的所有改动。它仍不能说明真实的 $T_N(\Lambda)$ 小。更进一步，[分离证明式 (13)](separated.md)允许直接从小因子上的数据恢复真实的有符号素数和，误差小于任意固定对数负幂。真正尚需的输入是对其右边、每个目标的一侧上界或下界（取决于符号约定）。本节的两项检测没有用数值逼近代替该输入。
