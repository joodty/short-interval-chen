# 让第四颗素数参与两次平方，估计中间带的一部分真实贡献

2026 年 12 月 15 日 · 条件性纸面研究稿 · [有限复算](triple_four.py)

## 1. 直接在真素数上得到什么

沿用 [triple](triple.md) 的所有 $X,N,I,W,B,\mathcal R$ 及第 2 节解析输入。对 $s=Pqr\in\mathcal R$，加一颗不同的素数 $\ell$，记
$$
      v_0=s\ell,\qquad w=\log_X\ell,\qquad
      d=\log_X s,\qquad d'=d+w .
$$
这里仍用 $x,y,z$ 分别表示 $q,r,P$ 的指数。所有分母限奇平方自由、与 $N$ 互素。第 2 节给出 47559 个四维小盒的选区 $\mathcal L$，其 $w\in(.015,.022)$、$d'\le.3956$；采用开内部或半开盒均可，排除最左端点。取
$$
     \theta=.000001,\qquad
     \mathcal V_4=\{v_0 e\le D:\ v_0\in\mathcal L,\quad
        e\le X^\theta\ \text{或}\ P^+(e)<X^{\theta/24}\}.
$$
仍取 $D=\lfloor N^{.498}\rfloor$。在上述输入下，对每个充分大的偶数 $N$ 和指定远端窗，有某个固定 $\epsilon>0$ 使
$$
 \begin{aligned}
  \left|\sum_{p\in I\ {\rm prime}}\log p
          \sum_{v_0\in\mathcal L}A_{v_0}K_{v_0}(N-p)\right|
      &\ll W X^{-\epsilon},\\
  \left|\sum_{p\in I\ {\rm prime}}\log p
          \sum_{v\in\mathcal V_4}A_vK_v(N-p)\right|
      &\le (5.7\cdot10^{-24}+o(1)) B .                              \tag{1}
 \end{aligned}
$$
第一条允许带 $\sum_{e\le X^\theta}$。第二条还用到 [projection](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的筛均值和联合上筛。两式之间有包含关系。

这组四素数分母都实际出现。仅用第 3 节的一维筛输入和有理复算，就有
$$
  A_{s\ell}\ \ge\ \frac{.132\,\mathfrak S(N)}{w\log N}>0,\qquad
  \liminf\frac W B\sum_{v_0\in\mathcal L}\frac{A_{v_0}}{v_0}>.00160 .       \tag{2}
$$
这个系数质量没有给出真素数上的正负偏差。它验证 (1) 处理了非零层。$A_{s\ell}$ 的方向与 $A_s$ 相反，证明中允许 $\ell$ 之前插入更大的普通素数，不能直接套接 $\ell$ 后的下筛就断言系数为正。

## 2. 让第四颗素数轮换所在位置

沿用 [triple (3)](triple.md) 的双线性判据。其内块素数的固定指数下界由 $.035$ 改为 $.0149$，仍满足 [bridge §2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) 的任意固定正下界要求。$\ell$ 在 $q,r$ 之下，且这四颗全都在额外的 $X^\theta$ 修正因子之上。故外、内两侧没有交叉的互素障碍。将 $P$ 及修正因子放在外侧，其余三颗按短边 $a$ 重新选外内位置。

将原 $\mathcal R$ 中每盒与 $w$ 方向的半开格子相乘，边长均为 $.0005$，第四维下端依次从 $.015$ 到 $.035$。$d_+$ 记四个坐标上端之和，要求 $d_+\le.3978$。取 $\{\ell,q,r\}$ 的一个非空子集作内块，指数上端之和为 $v$，剩余外块指数上端之和为 $u=d_+-v$。对每颗内块素数选 $0,1,2$，表示在两份中合共释放的次数。每份释放的因子可由预先指派次数的第一或第二份相乘得到。释放总指数下、上端记 $t_-,t_+$。令
$$
 \begin{split}
 \nu&=\max(0,\,2d_++4v+t_+-1.35625+.00002),\\
 a_0&=\max(.27119,\,u+.00001),\\
 a_1&=\min(.37125,\, .7425-d_+-v+t_--\nu-.00001).
 \end{split}
$$
若 $a_1>a_0$、$\nu\le.12875$，且
$$
   2d_++4v+t_+-1.74250+2\nu
       +(.5-2v-t_+)_++(t_++2d_+-1)_+\le-.00002 ,
$$
记下区间 $[a_0,a_1]$。对于同一内块只需保留右端最大的区间。只选这些区间的并覆盖 $[.27119,.37125]$ 的盒。程序中的预筛
$3d_++5v+a_0\le2.09875$
由 $t_--\nu\le1.35625-2d_+-4v-.00002$ 与 $a_0\le a_1$ 导出，不影响选区。只要 $a$ 落在指定区间，便有 $u<a$、$E_0=d'+v_{\rm actual}-.7425+a<t-\nu$，且 [triple (3)](triple.md) 两行费用均严格负。再把任意小于等于 $X^\theta$ 的修正因子放到外侧，固定原 $\nu$，所耗指数余量至多 $.000002$。

例如各维下端为 $(.042,.0665,.2701,.015)$ 的盒，三段如下，端点的重合只选一种处理。

| $a$ 范围 | 内块 | 释放总数 | $\nu$ |
|---|---|---|---:|
| $[.27119,.28642]$ | $\ell,q,r$ | $r$ | $.00197$ |
| $[.28611,.36342]$ | $q,r$ | 两份 $r$ | $.00697$ |
| $[.31311,.37125]$ | $\ell,r$ | 两份 $r$ | $0$ |

第一行中 $\ell$ 必须留在内侧。强行从头到尾把它并入 $P$，会在第一段上失去 $u<a$。

**素数展开的其余部分。** 仍以 $.39994$ 作分界，Type I 最坏指数和 $.39994+.397801<.87125$。三自由变量在 [switch (44)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/switch.md) 用公共因子 $q$，因 $x\in[.0385,.067]$，$d''\le.397801$，$\sigma\le.09991$，有
$$
  4d''-1.485+\sigma<1.61375-2\sigma-3d'',\qquad
  4d''-1.485+\sigma<d''-2x<1.7425-2\sigma-3d''.
$$
后一项的上界右端减去 $.12875$ 仍为正。故有效指数 $d''-2x$ 可按该稿实相位分档。四颗大素数各自从 $K$ 改成单位核时的丢弃费用 $\ll W X^{-.0149+o(1)}$，修正因子上的整除指示仍用倒欧拉函数展开。这证明了主解析估计的适用范围。

**接回真系数。** 对任何非零的 $c_{s\ell e j}$，$ej$ 除了小于 $q$ 外还可能有素数大于 $\ell$。在短尾部分，把 $K_e$ 展开后固定未命中因子和 $j$，只付相应的调和和。$j$ 中素数 $\ge\ell$ 的个数不超过 $8$。枚举 $\ell$ 在 $j$ 的降序素数表中的插入位置，并排除相等。其前的 Rosser 检验合为 $s$ 乘常数不超过 $D$，本位如受检则是 $s$ 乘固定前缀再乘 $\ell^3$ 进行比较，之后是 $s\ell$ 乘一个只依赖 $ej$ 和插入位置的数不超过 $D$。小模数 $e\le X^\theta$ 中没有能在 $\ell$ 之前插入的素数。所有这些比较在每个外内分法上都是两个单变量的乘积比较，可用秩分离。于是第一条 (1) 及其短尾版成立。

长光滑尾在 [triple §5](triple.md) 取 $k=1,\beta=\theta/24$。允许 $j$ 中有比 $\ell$ 更大的素数，照前段先决定插入位置，再接只含小于 $X^\beta$ 素数的筛，前缀恒等式、两级别差的绝对值比较和非负联合上筛均不变。由复算，$\limsup\sum_{v_0\in\mathcal L}1/v_0<.000229$。现 $\tau(v_0)=16$，$\sum_j1/j\le .112/\beta+o(1)$，故按 $B$ 归一后的费用上极限至多
$$
 \tfrac12\cdot16\cdot2\cdot6\cdot .000229
         \cdot\frac{.112\cdot24}{\theta}\cdot\frac4{\theta}
               \rho(23)<5.7\cdot10^{-24}.
$$
仍须先删去与短尾相交的部分，交集的额外平滑限制仅在小因子上，按短尾估计。这给出 (1)。

## 3. 单独核算 $A_{s\ell}$ 有正质量

下面的符号证明不依赖上述谱推导。要处理
$$
     2 A_{s\ell}
        =-\sum_{\ell\mid j}\lambda^+_{s,j}\,\ell/j .                    \tag{3}
$$
写 $L=\log\ell$，$T=\log E_s/L$，$E_s=\lfloor D/s\rfloor+1$。所有入选盒都有 $5.65<T<8.46$，因为
$(.498-d')/w+1\ge .1024/.022+1>5.65$ 且 $(.498-d)/w\le.1267/.015$。记
$$
        V_\ell=\prod_{2<p<\ell,\ p\nmid N}(1-1/p).
$$
在 $\ell$ 之前把大于 $\ell$ 的素数按降序列出，其后为小于 $\ell$ 的原 Rosser 尾部。给定这个前缀后，后段期望使用 [Suzuki 引理 14.7](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97) 的一维上下筛界，密度为 $1/p$，已去掉 $p\mid N$。删去素数不增加维数条件中的逆积，误差对下述紧集一致。

把标准线性筛函数都除以 $2e^{\gamma_E}$，分别记作 $g$（下）和 $G$（上）。用到
$$
 \begin{gathered}
  g(u)=0\ (1\le u\le2),\qquad g(u)=\log(u-1)/u\ (2\le u\le4),\\
  G(u)=1/u\ (1\le u\le3),\qquad
  G(u)=\left(1+\int_2^{u-1} g(t)\,dt\right)/u\ (3\le u\le5).
 \end{gathered}
$$
$g$ 不减，$G$ 不增。对更大的参数分别用 $g(4),G(5)$ 作下、上界。

在 (3) 中，设已选的前缀在 $\ell$ 之前有偶数颗，剩余级别的对数比为 $t$，下一颗指数 $\log p/L$ 上限为 $a$。其归一化贡献以 $E(t,a)$ 从下估。奇数颗时先提出负号，以 $O(t,a)$ 从上估。两者归一化因子均为 $2e^{\gamma_E} V_\ell$，不计已经选定前缀的倒数。所需递推是
$$
\begin{split}
 E(t,a)&=0\quad (t\le3),\\
 E(t,a)&=g(t-1)-\int_{1}^{\min(a,t/3)}
            O(t-b,b)\frac{db}{b}\quad(t>3),\\
 O(t,a)&=G(t-1)-\int_1^a E(t-b,b)\frac{db}{b}\quad(t\ge2).
\end{split}                                                            \tag{4}
$$
这里对 $t\le3$ 的第一行仅指偶数颗时，奇数颗仍用第三行，且积分中 $E$ 的非正参数按 0 处理。

确实，在偶数颗后立即接 $\ell$ 要求 $t>3$，接完余下的是下筛；若先接另一颗 $p>\ell$，要求 $3b<t$，再转为奇数颗。奇数颗后立即接 $\ell$ 则无需该检验，余下的是上筛，当前 $t>2$ 由上一颗受检素数保证。若改接 $p$，则下一步转成偶数颗，$t-b\le3$ 时没有有效续接。停止时剩余筛级别与 $\ell$ 的对数比为 $t-1+o(1)$。取 $\log E_s$ 作为精确初级别，并按原始严格前缀比较，取整误差只影响筛均值的 $o(1)$。在奇数层，因对更深的偶数层作减法，使用偶数层下界来求奇数层上界，反向亦然。深度有界，各层大素数倒数和均有界。逐层 Mertens 把大素数倒数和换成 (4) 的积分；也可直接按下列固定网格在素数和上估计，只用每个格子的倒数和为 $\int db/b+o(1)$。剔除整除 $N$ 的大素数仍只影响 $o(1)$。这些说明给出
$$
     2A_{s\ell}\ge 2e^{\gamma_E} V_\ell\,(E(T,3)+o(1)).
$$

**网格如何向安全的方向取整。** [程序 sign()](triple_four.py) 取 $n=120$，把 $t,a$ 按 $1/n$ 分格，$j=\lfloor nt\rfloor,\ k=\lfloor na\rfloor$。$b$ 落在第 $i$ 格时，$t-b$ 落在 $j-i-1$ 或 $j-i$ 两格。整格的积分权介于 $1/(i+1)$ 与 $1/i$。算 $E$ 下界时，若 $3i\le j,\ i\le k$，扣掉两份 $O$ 上界的最大正部除以 $i$。算 $O$ 上界时，先取两份 $E$ 下界的最小值 $c$。第 $i$ 格只要可能出现就加 $(-c)_+/i$，只有 $i<k,\ j-i-1\ge3n$ 时才减 $c_+/(i+1)$。在 $t=3$ 处 $g(2)=0$，保守下界仍适用。$G$ 的积分作右端上和，所有步骤按 $10^{-12}$ 单位向不利方向取整。对数用 $\log u=2\operatorname{artanh}((u-1)/(u+1))$ 的前 20 项加几何尾界。得到整个输入带的一致下界 $.066019420683$，从而可取 $.066$，另有固定余量。

最后
$$
   V_\ell=(2e^{-\gamma_E}+o(1))\,\frac1{w\log X}
         \prod_{p\mid N,\,p>2}\frac p{p-1},\qquad
   \prod_{p\mid N,\,p>2}\frac p{p-1}\ge\mathfrak S(N).
$$
末式由 $C_0=\prod_{p>2}(1-1/(p-1)^2)$ 的各局部因子得到。把 (4) 的下界代回，按各盒的四坐标上端求调和下和，得到 (2)。实际算出的加权下和超过 $.001711$。

## 4. 交叠及限度

* $e=1$ 时 $\liminf\sum 1/v_0>.00021715$。其中 42503 盒在 [bridge (1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) 以外，给出 $>.00019510$ 的保守下界。检测只使用该稿的必要条件，$w$ 与 $z$ 合并为外块。额外小因子只能抬高 $d'$ 和外块大小，不能把这批失败条件变成成功。余下盒与该稿重叠时可按该稿对交集作省幂估计后再剔除，因仅 $q,r$ 够大而且是普通素数。
* 由于 $.015<w<.022$，与 [triple (2)](triple.md) 不交，因为那里每颗额外素数的指数至多 $.015$。同样的原始三素数 $s$ 可以出现于两稿，但实际分母不同。标记指数小于 $.271$，亦与 [positive_far](positive_far.md) 不交。与 [direct §1.1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 比较，若分母至多 $N^{.3978}$，$q$ 之后的后缀指数至多 $.0265+o(1)$，在 $2x$ 检验即失败。$s$ 本身已超过 $N^{.37124}$，大于 $N^{.035}$ 的部分正是 $s$，与 [projection §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的低前缀不交。
* [triple_hidden](triple_hidden.md) 的未观测带延伸到 $.0353$。本稿仍未接近其上端，且只在选中的四维盒内有 (1)。首先还要面对的是真实单颗 $w\in(.022,.0353)$ 以及多颗同时出现的情形。不能把 (2) 从先前的障碍费用中扣除。
