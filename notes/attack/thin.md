# 只删去趋于零比例的素数，仍足以造成两倍预算的偏差

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待独立复核

[基础构造、记号及积分证书](spacing.md) · [有限恒等式复算](thin_check.py) · [两个目标的估计](paired.md)

## 1. 结论

加强 [spacing 第 1 节](spacing.md) 的反例。保留该稿中远端的 $H=\lceil(2X)^{.87125}\rceil$，$Z=\log X$，$W=|I_A|\asymp H$，$B_N=\mathfrak S(N)W/\log N$ 和原单标记场 $F_N$。仍可选 $\gg X/H$ 个**不同**的偶数 $N_i\in[X,2X]$，各有一个合法窗口 $I_{A_i}$，这些窗口互不相交。存在同一个素数子集 $\mathcal P$，在每个选中窗口同时有
$$
 \begin{aligned}
 \sum_{p\in I_{A_i}\setminus\mathcal P}\log p
     &\ll W\,(\log Z)^5/Z=o(W),\\
 \sum_{p\in I_{A_i}\cap\mathcal P}(\log p)F_{N_i}(p)
     &<-.0096 B_{N_i}.
 \end{aligned}                                                       \tag{1}
$$
所有以 $p$ 求和的指标均为素数。选中窗口原来都有 $\theta(I_A)\ge .995 W$。因所用素数均与 $X$ 同阶，被删除的素数个数比例也趋于零。可以保留选中窗口以外的全部素数。

**限制。** 选择集合时可看整批目标，固定后对所有目标使用同一个集合。未要求该集合满足原题完整的同余估计。这不是全体素数的反例，也不推出任何一个真实的 Chen 计数失败。它表明共同的素数支撑、原有对数权、局部二矩以及相对误差为 $o(1)$ 的总质量，合在一起仍不足以保证 $-.0047B_N$。

## 2. 只在没有小素因子的余数上动手

令 $L_2=\log Z,\ Y=X^{1/L_2^2},\ U=X^{.00003}$。记 $P_Y$ 为所有奇素数 $a<Y$ 的积，$V_Y=\prod_{a\mid P_Y,\ a\ \mathrm{prime}}(1-1/a)$。设
$$
 J(t)=1_{(t,P_Y)=1},\quad J_0(t)=\sum_{\substack{b\mid(t,P_Y)\\b\le U}}\mu(b),
 \qquad g(t)=1-J(t)+J(t)w(t),
$$
其中 $w$ 是 [spacing (2)–(3)](spacing.md) 的 $13.4\sum_{s=Pqr}xyz\,1_{s\mid t}$。在 $1\le t\le2X$ 上 $0\le g\le1$。除 $J(t)=1$ 外均保留原权。以下渐近地 $Y<X^{.020}$，故 $(s,P_Y)=1$。

若 $J\ne J_0$，存在 $b'\mid(t,P_Y)$ 满足 $U<b'\le UY$，逐颗相乘首次越界即可。对长度 $V\asymp X$ 或 $V\asymp W$ 的正整数段，$UY=o(V)$，这样的 $t$ 至多
$$
 \ll V\sum_{\substack{b'\mid P_Y\\b'>U}}\frac1{b'}
 \le V U^{-1/\log Y}\prod_{a\mid P_Y,\ a\ {\rm prime}}(1+a^{-1+1/\log Y})
 \ll V\exp(-.00003 L_2^2+O(L_2)).                                  \tag{2}
$$
因此右边的倒数尾也比任意固定负对数幂小。固定一颗素数 $p$ 在全部偶目标上平均时，$t=N-p$ 在 $[1,2X]$。可在 (2) 上乘固定次约数权和固定对数幂，仍省任意对数。用 Cauchy 和
$\sum_{t\le2X}\tau(t)^j\ll_j X Z^{2^j-1}$ 即可，后式由 $\tau^j\le\tau_{2^j}$ 及调和和得到。尤其把 $F_N$ 的 $d,v$ 两层逐项取绝对值后至多 $O(Z^2\tau(t))$，按 $s$ 求和的命中数至多 $\tau(t)$，而 $|J_0|\le\tau(t)$。这个说明也适用于只取 $s\mid v$ 或 $s\nmid v$ 的部分。这里不能拿任意的 $X^{o(1)}$ 去乘 (2)。

## 3. 为什么删得少，偏差仍然大

仍按 [spacing 第 4 节](spacing.md) 固定一颗窗口内的素数 $p$ 后，对所有偶目标取平均 $\mathbb A$。先算 $JwF_N$。

**若 $s\nmid v$。** 换成 $J_0$ 后把该稿 (4) 中的 $s$ 换成 $sb$。有
$$
                    (v,sb)\le X^{.37110}U=X^{.37113},\qquad
                    v/(v,sb)\gg X^{.00011}.
$$
该均值至多 $1/(sb(v/(v,sb))^2)$。给定 $s,b$，先按 $(v,sb)\mid sb$ 分成至多 $\tau(sb)=X^{o(1)}$ 组，用平方倒数尾估计剩余因子。在 $d$ 上的 $v/d$ 只花调和和，$\sum_{s,b}1/(sb)\ll Z^2$。总均值省固定幂。计数换完整均值的总误差至多
$X^{.498+.43740+.00003-1+o(1)}$，因为每段展开两个整除条件和核时只付约数个余类，见该稿 (5)。把 $s=1$ 单独代入同一证明，利用 $v>L$，还得到 $\mathbb A[J F_N(p)]$ 省任意对数幂。不乘 $J$ 的 $\mathbb A F_N(p)$ 用该稿第 7 节。

**若 $s\mid v$。** 必有 $d=sj$。在此处先保留完整的 $J$。因 $s>L$，对给定 $d$，$v=sa$ 可取遍 $a\mid j$。在 $s\mid t$ 时
$$
 \sum_{a\mid j}\frac{a}{j}K_{sa}(t)
       =\frac{\varphi(s)}s\sum_{a\mid j}\frac a j K_a(t)
       =\frac{\varphi(s)}s 1_{j\mid t}.                              \tag{3}
$$
此时 $sj\mid t$ 保证 $(sj,N)=1$，因为 $p>sj$。因此若 $(j,P_Y)>1$ 整项为零。其余项才把 $J$ 换成 $J_0$。在原筛系数的每个常值段，$1_{sj\mid t}J_0(t)$ 的完整均值是
$$
                 \frac1{sj}\sum_{\substack{b\mid P_Y\\b\le U}}\frac{\mu(b)}b
                         =\frac{V_Y+O_A(Z^{-A})}{sj}
$$
对每个固定 $A>0$ 成立。截断与计数误差如前，倒数误差求和至多再付固定对数幂。

令 $E=\lfloor D/s\rfloor+1$。由 [spacing §5](spacing.md)，在 $\widetilde c_{sj}$ 中留下的正是系数 $-1/2$ 乘级别 $E$ 的上筛，只许奇素数 $Y\le a<E^{1/3}$。$E^{1/3}>Y$ 对整个区域一致成立。由该稿 (6) 的首个失败前缀论证，
$$
 V_Y\sum_{\substack{j\\(j,P_Y)=1}}\lambda_E^+(j)/j
 \ \ge\ V_Y\prod_{Y\le a<E^{1/3},\ a\ {\rm prime}}(1-1/a)
 \ =\prod_{2<a<E^{1/3},\ a\ {\rm prime}}(1-1/a).                   \tag{4}
$$
这正好恢复原来的乘积下界。因标记项的符号为负，(3)–(4) 仍给 [spacing (7)](spacing.md) 中相同的主项上界。由该稿 364708 个内接盒的下和及严格余量，最终
$$
                      \mathbb A[g(N-p)F_N(p)]<-.00972/Z .
$$

## 4. 真正删除的质量

固定 $N$。被改动的素数 $m$ 必满足 $J(m)=J(N-m)=1$。记对奇素数 $a<Y$，$\nu_a$ 是 $0,N\bmod a$ 的不同余类数。取 $k$ 为不超过 $.00003 L_2^2$ 的最大偶数，只保留至 $k$ 颗素数的容斥即给上界，所有乘积都 $\le U$。相应独立模型与完整乘积之差至多第 $k$ 层（用 $k-1$ 层下界），即
$(\sum_{a<Y}\nu_a/a)^k/k!\le (O(L_2)/k)^k$，可省任意对数幂。此处求和只取奇素数，端点误差仍为 $O(U(1+\log U))$。

令 $\nu(b)=\prod_{a\mid b}\nu_a$，这里 $a$ 仅遍历素因子。每个 $b$ 有 $\nu(b)\le\tau(b)$ 个禁类组合，故上述端点误差按约数和成立。

故这批整数至多
$$
 W\prod_{2<a<Y,\ a\ {\rm prime}}(1-\nu_a/a)+O(W/Z^4)
 \ll \frac{W}{(\log Y)^2}\prod_{a\mid N,\ a>2\ {\rm prime}}\frac{a-1}{a-2}
        +O(W/Z^4)\ll W\,L_2^5/Z^2 .
$$
最后的积在 $a\le Z$ 部分由 Mertens 给 $O(\log Z)$，其余部分由 $N\le2X$ 只给有界倍数。每颗素数质量至多 $O(Z)$，即得 (1) 的删量。

最后按 [spacing §6](spacing.md) 取不同的见证目标。每个可用窗的平均信号加 $.0096B_N$ 后仍小于 $-.00007W/Z$，故候选目标数为 $X^{1-o(1)}$。窗内只在 $J(N-p)=1$ 且 $F_N(p)\ge0$ 时删掉该素数，其余全保留。这样逐项不增加 $g$ 所给的带符号和。把不交各窗拼起来即得 (1)。

[脚本](thin_check.py) 用有理数核对 (3)、带小素数禁令的完整周期均值及指数余量。素数极限、渐近起点和全部原题均不属脚本检查范围。
