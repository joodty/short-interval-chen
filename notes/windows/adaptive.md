# 带符号原和的分段截断与两处没有消失的误差

这里回到 [28d6519 的单标记原和](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/pointwise/anchor.md)。这一篇不使用四标记权的任何余量。证明只需 Timofeev 和一维筛，不依赖项目谱矩。附 [整数复算](adaptive.py) 及 [结果](adaptive.txt)。

## 1　先把真实窗口已给的分布用足

沿用 $h=\log_N H,\ x=\log_N\max(H,R),\ \zeta=x-h,\ Z=\log N,\ B=S W/Z$。设
$$
 \ell_0=.40849,\ \delta=.4945\ \text{（近端）},\qquad
 \ell_0=.37124,\ \delta=.498\ \text{（远端）}.
$$
令 $D=\lfloor N^\delta\rfloor$。对与 $2N$ 互素的平方自由 $v$，记
$$
 A_v=\sum_{v\mid d} c_d v/d,\qquad K_v(t)=\prod_{p\mid v}(1_{p\mid t}-1/p),
\qquad T(E)=\sum_{m\in I,\ m\ {\rm prime}}\log m\sum_{v\in E} A_v K_v(N-m).
$$
$c_d$ 是[原级别的前缀系数](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/attack/projection.md#1-要估计的量)。标记位至多一个，其余素数降序，偶数长度前缀积乘末颗平方须不超过 $D$，系数是 $\mu(d)$，含标记时再乘 $1/2$，原筛限保持不变。原题待估模数为 $N^{\ell_0}<v\le D$。

现在取
$$
 \ell=\min(\delta,h-x/2-.000001),\qquad L_*=\lfloor N^\ell\rfloor.
$$
按 [Timofeev 的分布范围](https://arxiv.org/pdf/1405.6592#page=1)，任何选定的 $N^{\ell_0}<v\le L_*$ 子集只付 $o(B)$。理由是 $|A_v|\le 1+\log D$，将 $K_v$ 展成同余指示，落到任一模数 $b\le L_*$ 的系数总绝对值 $O(Z^2)$。单位模型给出的均值是 $1/(v\varphi(v))$，在这段绝对和省幂。这里的子集不能随 $m$ 改变。若 $L_*=D$ 就结束这份原和的估计。

## 2　按降序读入真实因子，留下全部小尾

对 $v>L_*$ 按素因子从大到小读。已读部分的乘积记为 $s$，设 $a=\log_N s,\ G=\ell-a$。空前缀用 $r=12$。其余按下面从左到右第一条 $G\ge g$ 的格子取 $r$。没有格子就停止，将其留在尚未估计的集合。

|$g$|.034|.010|.003|.001|.0001|.00001|.0000025|.0000001|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|$r$|16|17|19|20|22|24|25|28|

令 $b=G/r,\ Y=N^b$。下一颗若小于 $Y$，立刻收下整个分母。否则把该颗乘入 $s$，重复上述步骤。$Y$ 随读入只减不增，所以每个停在 $s$ 的组选中**全部**满足 $v=s e>L_*$，$P^+(e)<Y$，$v\le D$ 的可用分母，各组互不相交。记这些组为 $\mathcal V_s$，与第一节的全部新低模合称 $\mathcal L$。

**估计。** 对两个原题端点及其上方全部合法窗口，
$$
 \sum_s |T(\mathcal V_s)| < 1.3\cdot10^{-9}B,
 \qquad |T(\mathcal L)| < 1.3\cdot10^{-9}B .
$$
绝对值只在合并整组后取。并未把某个完整组的费用分配给其任意子集。

证明沿用 [projection §§2–4](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/attack/projection.md) 的联合上筛。为说明对新截点的适用性，列出关键步骤。令 $Q=\{p<Y:p\nmid2N\}$。把系数中的其余大因子记为 $j$，只需 $(j,s)=1,\ P^-(j)\ge Y,\ j<D/L_*,\ c_{sj}\ne0$。取 $E_j=\lfloor D/(sj)\rfloor+1$。更大的 $j$ 不能留下 $v>L_*$。因 $E_j>L_*/s$ 且 $r\ge12$，$Q$ 在原有的各个筛限以下。小素因子继续前缀检验，按 $\omega(sj)$ 的奇偶分别给出原 Rosser 上、下筛 $f_{E_j}^{\pm}(t;Q)$。这是逐个前缀展开，并用 $\sum_{k\mid d}(k/d)K_k(t)=1_{d\mid t}$。因而对 $K_s(t)\sum_j(c_{sj}/j)f_{E_j}^{\pm}(t;Q)$ 扣去它自身展开中 $v\le L_*$ 的部分，恰得高模组。低模项作真实和减单位均值后由同一 Timofeev 界支付，降序前缀的可选个数有与 $N$ 无关的上界。

令 $\rho_D$ 为 Dickman 函数，$g_b(y)=4\rho_D(y/b-1)/y$。在各小素数处按 $1/(p-1)$ 独立命中，[原前缀筛均值界](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97) 和一维差分方程给出上下筛之差 $G_E=f_E^+-f_E^-\ge0$ 的均值至多 $(g_b(\log_NE)+o(1))S/Z$。这里用 $s'(F^+(s')-F^-(s'))=2e^\gamma\rho_D(s'-1)$，由差分方程逐段积分即得。

向共同的完全避开指示 $J_Q$ 比较，展开 $K_s$ 时令 $w\mid s$，真实同余模数为 $t_0=s/w$，外层系数绝对值 $1/w$。$J_Q$ 用 $L_*/t_0$ 级别夹住。每个 $f_{E_j}^{\pm}-J_Q$ 固定同号，绝对值至多 $G_{E_j}$。为控制它在真素数上的贡献，先对 $m$ 用级别 $C=H N^{-\delta-\epsilon} wj$ 的上筛，筛限 $C^{1/3}$，取 $\epsilon=.001$。有 $Y<C^{1/3}<m$，而 $CE_j\ll H N^{-\epsilon}w/s$。两层展开后每对模数取整只损 $O(1)$。条件于 $t_0\mid N-m$，筛 $m$ 时剔除 $2t_0$ 的素因子，先限制 $m$ 为奇数。条件于小素数对 $N-m$ 的命中状态后，各奇素数对 $m$ 的局部概率至多 $1/(p-1)$。上筛均值界适用，完全避开事件使 $Q$ 内的命中率恰为 $1/(p-1)$。不超过 $2x/(h-\delta-\epsilon)<7$ 的倍率覆盖了该非负项真实和及模型项。详见上述联合上筛证明，尤其是有公共素因子时不能把两次同余当成独立事件。

取 $g_b(G)$ 共同放大两种费用，得
$$
 \frac1B\sum_s|T(\mathcal V_s)|
 \le 8\sum_s \frac{2^{\omega(s)}}{s}\sum_j\frac1j\,
               \frac{4\rho_D(r-1)}G + o(1).
$$
每一档令 $b_0=g/r$，空前缀用 $g=.37124$。$D/L_*\le N^{.13}$，于是按 Mertens 乘积，$\sum_j1/j\le .13/b_0+o(1)$，每档 $\sum_s 2^{\omega(s)}/s\le(.5/b_0)^2+o(1)$，空前缀后一项取 1。所有截点指数均有固定正下界。用 $u\rho_D(u)=\int_{u-1}^u\rho_D(t)dt$ 的左端点上和递推，整数检查九行总和小于 $1.268\cdot 10^{-9}$，足以吸收渐近项。

## 3　和旧分组如何同时使用

若 $h\ge.87125,\ \zeta\le .09$，则 $\ell\ge.390624$。旧 [anchor §1](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/pointwise/anchor.md) 的 $\mathcal A$ 核心 $Pqr$ 指数至多 $.38845$，在读完它之前有 $G>.001$。对应 $b\ge.001/20$，大于其附尾素数上限 $.000002/24$。故 $\mathcal A\subseteq\mathcal L$。若需单独估计 $\mathcal A$，可对每个 $Pqr$ 固定 $b=.000002/24$，用同一证明，$G/b>12000$。以 $r=28$ 的上界已足够。这样每一组都含完整的旧尾。**既然已把 $\mathcal A$ 放进 $\mathcal L$，总账不再另扣 $.011668B$。**

令 $\mathcal D$ 为裸 $Pqr$ 测试盒，三个指数分别在 $(.328,.344),(.044,.050),(.037,.044)$。$\mathcal D\cap\mathcal L$ 只能在 $v\le L_*$。确实空前缀阈值不超过 $.498/12$，不可能吸收 $P$；读到 $P$ 后 $b\le(.498-.328)/16<.037$，故也吸收不了 $q,r$。所以
$$
 T(\mathcal L\cup\mathcal D)
 =T(\mathcal L)+T(\mathcal D)+o(B).
$$
也可在 $\mathcal D$ 内选任意已定价的格子作同样的合并。这里用了第一节可对任意低模子集估计。未把另一个包含高模尾的组随意拆开。

## 4　剩余模数中一个没有通过的具体检验

使用 [positive (5)](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/pointwise/positive.md) 的记号。$\rho'=2h-x$，短段参数 $a\le\rho'/2$，长段为 $b'=\rho'-a$，外模指数 $u<a$，内模 $y=d-u$，两份实际放开的因子总指数为 $t$。必要的数值条件为
$$
 E=u+2y-b'<t,\qquad
 \tfrac72d+\tfrac32y+\tfrac12t-2\rho'-\tfrac12\zeta+2(a-d)_+<0.
$$
这里“必要”限于直接套用这个充分判据。

* 远端 $x=1,\ h=.87125$，取 $a=.350$。整个 $\mathcal D$ 上 $P$ 再乘任何一颗均超过外模范围，故 $u\le p$，$y\ge q_0+r_0>.081$。$b'=.3925$，$E>.0975$。即使把可选的离散 $t$ 放宽成连续实数，第二式左侧仍 $>.052375$。子盒 $p>.342,\ q_0>.049,\ r_0>.042$ 远离任何低模入口。
* 近端 $x=h=.817$，取 $a=.360$。取 $p\in(.343,.344),q_0\in(.049,.050),r_0\in(.043,.044)$。仍有 $u\le p,\ y>.092$，$E>.070$，第二式左侧 $>.0615$。更大区域的逐模上筛费用障碍见 [近端复算](box.md)。

这些分母均可由真实前缀通过，$p+3q_0<.494$，且 $3r_0>\delta-d$。它们没有被本篇的小尾分组吸收。上面两个数是估计中的指数余项，不能解释成真素数和的偏差下界。两个区间也不能与其所在的整盒重复计费。
