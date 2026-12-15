# 同一反射序列上的两种筛与粗糙合数损失

2026 年 12 月 15 日 · joodty 与 GPT · 解析推导，需独立复核

## 1. 可直接检验的改进

固定充分大的偶数 $N$，$Z=\log N$，$S=\mathfrak S(N)$。取 [原题的窗口](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/README.technical.md)，$m\in I=(l,R]$，$W=R-l\asymp N^h$，$m\asymp N^x$，$n=N-m\asymp N$。本篇 $m$ 是待筛为素数的一边。设 $0\le a(m)\le C$，除非 $n$ 无小于 $N^\alpha$ 的素因子，否则 $a(m)=0$。实际应用是 $n$ 由特定的三颗或更多素数组成。设有
$$
 \sum_{m\in I}a(m)=(I_0+o(1))W/Z,\qquad
 \sum_{\substack{q\le N^{2d},\ (q,2N)=1\\q\ \mathrm{sf}}}
  3^{\omega(q)}\left|\sum_{q\mid m}a(m)-\frac{\sum a(m)}{\varphi(q)}\right|
 =o(SW/Z^2).                                                        \tag{1}
$$
内和均限制在窗内。取 $I_0>0$，$5.05\le x/d\le5.8$，$0<b<\min(\alpha,d/2)$，$4.01d+2b<h$，各严格不等式留固定余量。记
$$
 \mathcal U=2 I_0/d,\quad
 T=\frac{Z^2}{S W}\sum_{m\in I,\ m\ \mathrm{prime}}a(m).
$$
经典 Selberg 上界为 $T\le\mathcal U+o(1)$。对任意固定 $0<\eta\le.005$，有更强的
$$
 T\le\mathcal U-\frac{\eta^2}{1-\eta^2}
 \left\{(\log 3-1)\mathcal U-\frac{4C}{b^2}\sum_{k=2}^5
      \frac1{k!}\int_{[1/2,1]^k}
         1_{\left|\sum u_i-k+1\right|\le 2\eta}
         \prod_i\frac{du_i}{u_i}\right\}+o(1).                     \tag{2}
$$
积分和为 $O(\eta)$，因此可以取得严格的固定改进。乘回 $x$ 才是对 $\sum_{m\ {\rm prime}}(\log m)a(m)$、以 $SW/Z$ 为单位的上界。这里只减少反射扣款，不能从另一个单标记公式的 $.0047$ 门槛直接扣除。

## 2. 粗糙合数与平方权

删去 $(m,N)>1$ 的情形，因 $n$ 粗糙，必有某个 $\ge N^\alpha$ 的素数同时除 $m,N$。这样的素数个数有界，费用 $O_C(WN^{-\alpha}+1)$。如果把这些点从分布公式中也删掉，由固定次约数界，总费仍省幂。只看粗糙合数时还可忽略 $m$ 中 $\ge N^{d/2}$ 的素数平方，费用 $\ll W N^{-d/2}+N^{x/2}$；原窗口中 $h>x/2$。

用 (1) 在 $m$ 上对 $z=N^{d/2}$ 作一维线性下筛。筛层 $N^{2d}$，比值 4，$f(4)=2e^\gamma\log(3)/4$，筛积 $(2e^{-\gamma}+o(1))S/\log z$。故所有素因子都 $\ge z$ 的 $m$ 的总质量按 $SW/Z^2$ 归一至少是
$$
                     \mathcal U\log3-o(1).                         \tag{3}
$$
另一方面用 [SoloReflection §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloReflection.md) 的最优 Selberg 系数 $\lambda_j$，半径 $D=N^d$，记
$$
 L(m)=\sum_{j\mid m,\ j\le D}\lambda_j,\qquad
 \frac{Z^2}{SW}\sum_m a(m)L(m)^2\le\mathcal U+o(1).                  \tag{4}
$$
(4) 直接用 (1)，无需逐模数的更高层估计。对素数 $m$ 有 $L=1$。若 $m$ 已粗糙且平方自由，则两颗不等的小素数之积必大于 $D$。记落在 $[z,D]$ 内的 $k$ 颗为 $p_i$，$u_i=\log p_i/\log D$。有
$$
                      L(m)=1-k+\sum_i u_i+o(1).                     \tag{5}
$$
为检查一致性，定义 $G_N(t)=\sum_{j\le t,\ (j,2N)=1}\mu^2(j)\prod_{\ell\mid j}1/(\ell-2)$。对 $1\le t\le D$，有 $G_N(t)=\log(t)/(2S)+O((\log Z)^{O(1)})$。这是将上述文献 §6 的卷积另在奇素数 $\ell\mid N$ 处把局部因子改为 $1-\ell^{-1-s}$，绝对值和及对数矩只多出 $\prod_{\ell\mid N}(1+1/\ell)$ 和 $1+\sum_{\ell\mid N}\log\ell/\ell$ 的因子。按 $\ell\le Z$ 与 $\ell>Z$ 分开即可。于是 $\lambda_p=-(p-1)/(p-2)\cdot G_{Np}(D/p)/G_N(D)=-(1-u_p)+o(1)$，即得 (5)。

## 3. 薄片的双筛上界

对 $|L(m)|<\eta$ 的上述粗糙合数，(5) 表明 $k\ge2$，且 $|\sum u_i-k+1|<2\eta$。若 $k\ge7$ 则 $\sum u_i>5.8$。若 $k=6$，余积指数以 $D$ 为底严格在 0 与 1 之间，而余积只能为 1 或大于 $D$，故也不可能。因此 $2\le k\le5$。

固定其乘积 $r$，写 $m=rt$。有 $r\le N^{4.01d}$。对每个素数 $\ell<N^b$，$t$ 要避开 $0,N/r\bmod\ell$。因为 $(r,N)=1$ 且 $b<d/2$，禁类数 $\nu_\ell$ 在 $\ell\mid N$ 时为 1，其他时为 2。用半径 $N^b$ 的 Selberg 上筛（边界可取严格小于），合格整数个数至多
$$
 \frac{W}{r}\frac{4S+o(S)}{b^2 Z^2}+O(N^{2b+o(1)}).
$$
确实，平方展开后每对约数的同余计数误差至多 $2^{\omega([d_1,d_2])}$，最优系数模不超过一。分母 $\sum_{j<N^b}\mu^2(j)\prod_{\ell\mid j}\nu_\ell/(\ell-\nu_\ell)$ 的渐近主项为 $(bZ)^2/(4S)$，把它与 $\tau(j)/j$ 作 Dirichlet 卷积比较即可。局部常数积 $\prod_\ell(1-1/\ell)^2/(1-\nu_\ell/\ell)=1/(2S)$，误差由与 §2 一样的绝对对数矩估计为 $O(Z(\log Z)^{O(1)})$。

对 $r$ 求和，取整余项省固定幂。由素数倒数和，乘 $C$ 后的主项即不超过 (2) 的积分项。记该项为 $E$，由 (3)–(4) 有
$$
      T+\eta^2(\mathcal U\log3-T-E)\le\mathcal U+o(1).
$$
解出 (2)。此处只用相同序列的两个筛估计，没有假定两者的极端偏差彼此独立。
