# 原窗口及反射窗口的三次约数矩与加权对角

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

**2026 年 12 月 14 日 · 初等纸面引理**

设 $N\ge3$ 为整数，$A,H$ 为非负整数，$2A\le N,\ A+H\le N$，且 $H\ge N^{0.817}$。记
$$
 L_0=A+\lfloor H/4\rfloor,\quad R_0=A+\lfloor H/2\rfloor,\quad
 \mathcal I=(L_0,R_0]\cap\mathbb Z,\qquad \mathcal L=1+\log N.
$$
记 $\tau(n)$ 为正约数个数，$\Lambda$ 为 von Mangoldt 函数。对任意整数 $0\le L\le D\le N$ 和 $|c_q|\le1$，定义
$$
 F(n)=\sum_{1\le q\le D}\frac{c_q}q
       \sum_{\substack{r\mid q\\r>L}}\sum_{\substack{d\mid r\\d\mid N-n}}\mu(r/d)d,
 \qquad n\in\mathcal I. \tag{1}
$$
这对应 Raw（项目模块 `HourRaw`） 的 field 与 Isolate（项目模块 `SoloIsolate`） 的 test。本文不要求模数平方自由，也不用素数的分布定理。

**对角引理。** 任取正整数对的子集 $\mathcal J\subseteq\{(i,j):ij\in\mathcal I\}$，有
$$
 \boxed{\quad
 \sum_{(i,j)\in\mathcal J}(1+\Lambda(j)^2)|F(ij)|^2
 \ \le\ 64H\mathcal L^{22}.
 \quad} \tag{2}
$$
这特别适用于两条边均超过 $\lfloor L_0^{1/3}\rfloor$ 的行。式 (2) 是按平移或分块作 Cauchy 后、行权 $i$ 已经消去的对角。它不对仍保留额外因子 $i$ 的原始 Gram 对角声称相同上界。

## 1. 以分数背包选出小约数

对任意 $1\le n\le N$，存在 $d\mid n,\ d\le H$，使得
$$
 \tau(n)^3\le16\,\tau(d)^4. \tag{3}
$$
事实上只需 $H\ge N^{3/4}$。若 $n\le H$，取 $d=n$。否则写 $n=\prod_p p^{e_p}$，将每个素数的第 $m$ 次使用分别记作一项，$1\le m\le e_p$。赋予它成本与收益
$$
 a_{p,m}=\log p,\qquad b_{p,m}=\log((m+1)/m).
$$
全部项的成本是 $\log n$，收益是 $\log\tau(n)$。按 $b/a$ 从大到小排列。同一素数的各项成本相同且收益严格递减，故必按 $m=1,2,\ldots$ 出现。任何完整前缀都对应某个约数 $d$，总成本恰为 $\log d$，总收益恰为 $\log\tau(d)$。

取成本不超过 $\log H$ 的最长完整前缀，再补入下一项的一个分数，使成本正好为 $\log H$。这个分数允许为零。按所排的顺序，补齐的前段每单位成本的平均收益至少是整体平均值。具体地，可把最后用到的那一项拆为相同比率的两项，前段的每个比率都不小于后段的每个比率，整体平均是两段平均的成本加权平均。因此补齐后的总收益至少为
$$
 \frac{\log H}{\log n}\log\tau(n)\ge\tfrac34\log\tau(n).
$$
丢掉分数项最多损失 $\log 2$。前缀约数所以满足 $d\le H$ 和 $\log\tau(d)\ge(3/4)\log\tau(n)-\log 2$。乘四再指数化得到 (3)。特别地，
$$
 \tau(n)^3\le 16\sum_{\substack{d\mid n\\d\le H}}\tau(d)^4. \tag{4}
$$

## 2. 两个短区间上的三次矩

先给出调和和的直接证明。令 $\tau_{16}(d)$ 为积等于 $d$ 的有序十六元正整数元组数。对素数幂，
$$
 (e+1)^4\le {e+15\choose 15}=\tau_{16}(p^e).
$$
从 $e=0$ 起归纳即可。取 $x=e+1\ge1$，左右两边到下一项的比率分别为 $(1+1/x)^4$ 和 $1+15/x$，前者由二项展开不超过后者。利用乘法性并放宽十六个变量的乘积限制，
$$
 \sum_{d\le H}\frac{\tau(d)^4}d\le
 \sum_{d\le H}\frac{\tau_{16}(d)}d
 \le\left(\sum_{a\le H}\frac1a\right)^{16}\le(1+\log H)^{16}. \tag{5}
$$

令 $J$ 为 $[1,N]$ 中含至多 $H$ 个整数的任意连续整数区间。对 $d\le H$，其中 $d$ 的倍数至多 $H/d+1\le2H/d$ 个。交换 (4) 的有限求和并用 (5)，得
$$
 \sum_{n\in J}\tau(n)^3
 \le32H(1+\log H)^{16}\le32H\mathcal L^{16}. \tag{6}
$$
原区间 $\mathcal I$ 和反射区间
$$
 N-\mathcal I=[N-R_0,N-L_0)\cap\mathbb Z
$$
各含 $R_0-L_0\le H$ 个整数。又 $R_0\le(N+A)/2\le3N/4$，所以反射端也全是正整数，(6) 可在两边分别使用。由 $xy^2\le(x^3+2y^3)/3$，
$$
 \sum_{n\in\mathcal I}\tau(n)\tau(N-n)^2\le32H\mathcal L^{16}. \tag{7}
$$
该步不假设两边的约数函数独立。

## 3. 对角估计及平移长度

从 (1) 取绝对值，写 $r=du,\ q=duv$，放宽 $r>L$，有
$$
 |F(n)|\le\sum_{d\mid N-n}\sum_{uv\le D/d}\frac1{uv}
 \le \mathcal L^2\tau(N-n). \tag{8}
$$
每个 $n$ 至多对应 $\tau(n)$ 个有序分解 $ij=n$，并且 $1+\Lambda(j)^2\le2\mathcal L^2$。结合 (7)–(8)，
$$
 \sum_{(i,j)\in\mathcal J}(1+\Lambda(j)^2)|F(ij)|^2
 \le2\mathcal L^6\sum_{n\in\mathcal I}\tau(n)\tau(N-n)^2
 \le64H\mathcal L^{22},
$$
即 (2)。

若先前步骤给出的分块后能量下界为 $cHP/(\log N)^6$，$c>0$ 固定，则取
$$
 P=\lceil(\log N)^{29}\rceil
$$
已有 $64H\mathcal L^{22}=o(HP/(\log N)^6)$。若用未除以 $P$ 的总滑动和，主项和对角同时多乘 $P$，结论相同。这只能说明大能量不能全部来自对角。所余有符号移位和还需要另作估计。本引理未经 Lean 形式化。
