# 从高模数原始核还原全素数

这是两套参数共用的最后一步。这里证明一个蕴含关系，并逐项注明需要的外部结果。取 $0.49<\Theta<0.53$ 和局部光滑度 $0<\eta_0\le 10^{-12}$。固定版本用 $10^{-12}$，另可按[有理指数版本](epsilon.md) 缩小。唯一要从本目录其余证明传入的是下面的 (H)。

## 输入和输出

在每个充分大的尺度 $X$，让 $a$ 是任意一个整数。它可以在选定 $X$ 后选择，所有模数共用，常数与 $a$ 无关。令 $\mathcal D$ 为与 $a$ 互素、奇、平方自由且最大素因子不超过 $X^{\eta_0}$ 的正整数族，含 1。用
$$
 G_d(n)=\prod_{p\mid d}(1_{n\equiv a\bmod p}-1/p).
$$
假定存在固定 $\kappa>0$，对每个**公共**半开区间 $I\subset(X/2,X]$ 一致有
$$
 \sum_{\substack{d\in\mathcal D\\ X^{.49}\le d\le X^\Theta}}
 \left|\sum_{n\in I}\Lambda(n)G_d(n)\right|\ll X^{1-\kappa}. \tag{H}
$$
[六重恒等式和三自由槽](triple.md)说明任意系数双线性块 (B) 如何推出 (H)。该恒等式对 $\Lambda$ 逐点成立，没有替换素数权。

则取全局 $\eta=\eta_0/2$（固定版本为 $5\cdot10^{-13}$），对每个固定 $\epsilon,A>0$、每个充分大的 $x$、每个共同 $a\in\mathbb Z$，有
$$
 \sum_{\substack{q\le x^{\Theta-\epsilon}\\q\ \mathrm{squarefree}\\
                  (q,a)=1,\ P^+(q)\le x^\eta}}
 \sup_{I\subseteq(0,x]}
 \left|\pi(I;q,a)-\pi(I)/\varphi(q)\right|
 \ll_{\epsilon,A} x(\log x)^{-A}. \tag{P}
$$
$\pi$ 计所有素数，$I$ 遍历半开区间，可随 $q$ 改变。这里先固定 $\Theta$ 和 $\eta_0$，常数允许依赖二者。若主项只计与 $q$ 互素的素数，每项的差至多 $\omega(q)/\varphi(q)$，也可吸收。此式不允许对每个 $q$ 独立选 $a_q$。光滑度很小，此处只论渐近结论。

## 从 (H) 到高段素数原始核

写 $Q=X^\Theta$。由逐素数展开，
$$
 |G_d(n)|\le\sum_{b\mid d}\frac b d1_{n\equiv a\bmod b},
 \qquad \sum_{n\in J}|G_d(n)|\le\tau(d)(1+|J|/d)
$$
对任意区间 $J$ 成立。换求和次序并写 $d=bc$，可得所有 $d\le Q$ 的总界 $X^{o(1)}(|J|+Q)$。这个界包含 $a=n$，无须控制 $\tau(a-n)$。在 $n=m^2$ 时，每个 $b$ 上最多 $2^{\omega(b)}$ 个平方根类，故总费 $X^{o(1)}(\sqrt X+Q)$。三次及以上直接用 $|G_d|\le1$，总费 $X^{1/3+o(1)}Q$。两者均省固定幂。

只对左端点 $X/2$ 固定的前缀应用 (H)，先除去高次幂。在步长 $X^{1-\nu}$ 的公共网格上将各前缀界相加。这里 $0<\nu<\min(\kappa,2/3-\Theta)/2$。对每模独立选出的网格余段，使用上面的逐模界再求和，即使各段位置不同，总费仍为 $X^{o(1)}(X^{1-\nu}+Q)$。因此逐模前缀最大值之和仍省幂。分部求和去掉 $\log p$，再取两个前缀之差。得到 (H) 对素数计数且上确界进入模数和的版本。

## 低段的独立来源

用经典 Bombieri–Vinogradov 定理。具体采用 [Koukoulopoulos, *Primes in short arithmetic progressions*, v2 第 1 页，式 (1.1) 之前的长区间陈述](https://arxiv.org/pdf/1405.6592#page=1)。它控制 $(Y,2Y]$ 中带 $\log p$ 的全素数和相对 $Y/\varphi(q)$ 的误差，先对单位剩余类取最大，再对 $q\le Y^{1/2}/(\log Y)^B$ 求和，得到对任意给定对数幂的节省，$B$ 随之选择。这里只用这个经典陈述。

具体地，对 $X/2\le t\le X$ 将 $(0,t]$ 从上向下倍减分割至 $O(X/(\log X)^D)$。保留各段有 $X^{.49}\le Y^{1/2}/(\log Y)^B$，因为 $D,B$ 均固定。底段逐模按整数类计数，带对数权总费 $\ll (X/(\log X)^{D-1}+X^{.49})\log X$，这里和下文用
$$
 \sum_{q\le Q}1/\varphi(q)\ll1+\log Q.
$$
该式由 $q/\varphi(q)=\sum_{b\mid q}\mu^2(b)/\varphi(b)$ 及收敛的 $\sum_b\mu^2(b)/(b\varphi(b))$ 得到。取 $q=1$ 的同一输入获得全素数主项的替换误差。以上先对每个固定 $t$ 成立。将 $t$ 放在网格 $X/(\log X)^C$ 上求和，网格间逐模用整数类计数，费用为 $O((X/(\log X)^C+X^{.49})(\log X)^2)$。先按想要的节省选 $C$，再取足够大的 $D$ 及 BV 节省幂，最后取 $X$ 充分大。取前缀差并用分部求和，得到
$$
 \sum_{\substack{q\le X^{.49}\\(a,q)=1}}\|D_q\|
 \ll_{A'}X(\log X)^{-A'}\quad\text{对任意 }A'>0,
$$
其中 $D_q(I)=\pi(I;q,a)-\pi(I)/\varphi(q)$，范数是在 $(X/2,X]$ 内的区间上确界。全程无须令公开文献中未显式给出的光滑度大于某个数。

## 两次约数换和

令 $C_d(I)=\sum_{p\in I}G_d(p)-\pi(I)/(d\varphi(d))$，此处 $p$ 为素数。平方自由时
$$
 rD_r=\sum_{d\mid r}d C_d,\qquad
 dC_d=\sum_{u\mid d}\mu(d/u)uD_u .
$$
第一式由 $\prod_{p\mid r}(1+pG_p(n))=r1_{n\equiv a\bmod r}$ 及 $\sum_{d\mid r}1/\varphi(d)=r/\varphi(r)$ 得到，第二式是反演。对 $d\ge X^{.49}$ 的修正项总量至多 $X^{.51+o(1)}$。对低段 $C_d$ 先用第二式及 BV，再对所有 $r$ 用第一式。$\mathcal D$ 对取约数封闭，每次换和的代价至多 $\sum_{k\le Q}1/k$。任意给定的对数节省均可保留。

## 偶模和最底段

对奇素数及偶平方自由模 $2r$，由 $(2r,a)=1$ 有 $D_{2r}=D_r$，故奇模结果至多加倍。将 $(0,x]$ 向下分成上述倍减段，直到底段长度 $O(x/(\log x)^D)$。所有保留段均有 $x^\eta\le X^{\eta_0}$、$x^{\Theta-\epsilon}\le X^\Theta$，界按 $X$ 求和。底段直接数各同余类中的整数，费用 $\ll x(\log x)^{1-D}+x^\Theta$。取 $D>A+2$ 即得 (P)。

对照 [Stadlmann, Adv. Math. 2025, DOI 10.1016/j.aim.2025.110190](https://doi.org/10.1016/j.aim.2025.110190) 的[预印本 v3 定理 1](https://arxiv.org/pdf/2309.00425#page=1)，该定理取 $\Theta=.525$、共同 $a\in\mathbb Z$、$q\mid\prod_{p<x^\delta}p$、前缀计数且主项限互素素数。这里的光滑度可再缩小以满足严格不等号。这一对照不承担 (H) 的证明，也不作纪录认定。
