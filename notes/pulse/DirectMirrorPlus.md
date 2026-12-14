# 每一对短移位都可留下正矩形和

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文加强[同分母自由相位模型](DirectMirror.md)。保留该稿的设定、窗和限制。改动后每个指定的 $g,h$ 都可用，且可以减完整均值。不要求先选择差集。这里继续放松原筛的相位关系，不能据此推断原题存在例外。本文在纸面上完成推导，未作 Lean 核验。

## 1　构造目标

沿用前稿 $P=N^{.325},Q=N^{.493},\mathcal L=1+\log N$。写 $X=N^{.1625}$，$\mathcal P_1,\mathcal P_2$ 分别为 $[X,2X]$ 和 $[3X,6X]$ 中的素数，$\mathcal D=\{pr:p\in\mathcal P_1,r\in\mathcal P_2\}$。令
$$
 G_s(n)=\sum_{p\in\mathcal P_s}\frac{C_p(n)}{p-1},\qquad
 \delta_s=\sum_{p\in\mathcal P_s}\frac1{p-1}
 \sim \frac{\log 2}{.1625\log N},\qquad
 G(n)=-\mathcal L G_1(n)G_2(n).
$$
这里 $G(n)$ 改为这个新函数，$|G_s(n)|\ll1$ 对 $1\le n\le H$ 成立。称含 $\mathcal P_s$ 中任意因子的整数为第 $s$ 组活跃。$G_s(n)$ 在活跃点至少 $1-\delta_s$，其余点等于 $-\delta_s$。

**结论。** 前稿 (1) 的模型可同时满足其加法频率界、本原偶乘法谱精确同模长、完整协方差 $\ll_*N^{-.493}$ 及一维界，并对本稿的 $G$ 满足前稿 (4)。带 $\log p$ 的素数和为
$$
 -\left((\log 2/.1625)^2+o(1)\right) W/\log N .
$$
加权对角 $\ll H\mathcal L^5$，行能量 $\gg H^2$，有同样的稠密强列对。统一对所有整数 $1\le h,g\le N^{.203}$，
$$ C(h),C^*(h)\gg H\mathcal L,\qquad
 \sum_{i,j} M_{ij}M_{i,j+h}M_{i+g,j}M_{i+g,j+h}
 \gg H\mathcal L. \tag{1}
$$
若在每个有效格点减去四角乘积对行变量 $i$ 的完整周期均值，(1) 继续成立。列变量同理。

## 2　合成分母的搬运

按前稿 §§2–5 取同样的 $q$ 候选和阈值 $B$，先以 $\mathcal D$ 代替原 $\mathcal P$ 做乘法谱预选。三重积的重数至多 $(3!)^2$，长度 $O(P^3)$，故仍只需丢弃 $O_*(P^3/Q)$ 个候选。把前稿 $g_q$ 中单素数换为 $d\in\mathcal D$，整体乘 $-\mathcal L$，并取 $Z=\lceil\mathcal L^8\rceil$。$\epsilon z/d$ 既约，且 $24ZP<Q$，仍无碰撞。加法系数 $\ll1/(Q\mathcal L^6)$，本原变换的上界仍为 $o(B)$。投影 $\Pi_u$ 的非主项估计只用 $d\asymp P$ 的整数计数，代价多一个对数不碍事。

现复核前稿 (6)–(7) 中的中心化。为防混淆，把前稿的 $d=q/u$ 改记为 $b$，写 $t=u/v,\ n=vm$。反演后的有理频率项为
$$ e_{tpr}(-\epsilon z m\bar b),\qquad
 b\asymp Q/u,\quad ub\in\mathcal Q . $$
Taylor 次数固定，$b$ 权 $(Q/(ub))^k$、$p,r$ 权 $(X/p)^k,(X/r)^k$ 均不超过 1。外层系数和及 $k\ge1$ 部分仍如前稿。按 $b\bmod t$ 分组后，将指数按 $t,p,r$ 分解。模 $t$ 因子在该组内固定。将另外两个因子分别写成
$$
 e_p(-\epsilon z m\overline{trb})=
 \frac{C_p(m)}{p-1}+
 \left(e_p(-\epsilon z m\overline{trb})-\frac{C_p(m)}{p-1}\right)
$$
及交换 $p,r$ 的等式。即使 $p\mid m$ 也有效。

### 双均值

两个都取均值时，$u=1,k=0$ 合成 $G$。其他项由 $\sum_{p\in\mathcal P_s}|C_p(m)|/(p-1)\ll1$ 逐点估计，与前稿一致。它们的和 $\ll_* N^{-.001}$。

### 双中心

对一组 $b\equiv b_0\bmod t$ 的模 $pr$ 计数向量，在模 $p$、模 $r$ 两个变量分别减去单位类平均。这正是两处都取括号后的系数向量，至多差单位类排列。其平方范数至多把原向量在全部类上补零后，分别减去全部类平均所得的平方范数。理由是支于单位类且两个方向的和都为零的向量空间，嵌入全体类后仍有两个方向的和均为零，较小空间的正交投影范数不大于较大空间的对应范数。故此平方范数至多
$$
 \frac1{pr}\sum_{a(pr)}^*
     \left|\sum_{b\equiv b_0(t)}c_b e_{pr}(ab)\right|^2 .
$$
星号关键，模 $p$ 或 $r$ 的单独频率已经消失。对 $pr\asymp P$ 求和，写 $b=b_0+tl$，用加法大筛得
$\ll_*P^{-1}(P^2+Q/(ut))\sum |c_b|^2$。对不同 $b_0$，对应的模 $t$ 频率不同。总系数平方和仍 $\ll_*P Q/u$。

需要的任意子集 Gram 估计现在用
$$
 C_t(k')\sum_{p\in\mathcal P_1} C_p(k')
       \sum_{r\in\mathcal P_2} C_r(k')\ll_*tP,\quad 0<|k'|\le H.
$$
完整的模 $tpr$ 最简频率间隔 $\gg1/(tP^2)$。故前稿 (10)–(11) 仍成立，双中心部分满足前稿 (6)–(7)。

### 单中心

以 $p$ 取均值、$r$ 取中心为例。暂时固定 $p$ 并去掉 $C_p(m)/(p-1)$，其余和记为 $Y_p(m)$。与单素数证明相同，对每一模 $t$ 类单独对 $r$ 作一次方差估计，再合并。此时总系数平方和至多
$$
 \ll_* \frac{X^2+Q/(ut)}X\,\frac Q u
 \le_* KQ/u,\qquad K=X+Q/X.
$$
这里不能简单把 $K$ 当成 $X$。实际 $K=N^{.3305+o(1)}$。为得到足够小的二阶误差，可利用 $b$ 中的模数因子，或不把这项与双中心共用同一截断阈值。以下采用后者。

对 $m$ 使用 $\sum_p|C_p(m)|/(p-1)\ll1$ 作加权 Cauchy，各 $p$ 项给权 $O(1/p+1_{p\mid m})$。在全集 $m\le H/v$ 上，权 $1/p$ 的部分直接用大筛。权 $1_{p\mid m}$ 的部分改写 $m=pj$，频率被乘以 $p$ 后仍保持最简，因为 $(p,tr)=1$。因此合计至多
$$
 \ll_* (H/v+tX^3)KQ/u.
$$
对任意 $M$ 个位置，行 Gram 法给出对角和非对角上界 $O_*(tX^2)$ 和 $O_*(tX)$。按 $p$ 及上述权求和，使用 $\sum_p\#\{m\in\mathcal S':p\mid m\}\ll M$，得
$$
 \ll_* (tX^3+MtX)KQ/u .
$$
乘回 $w^2/t$，求 $u=vt$ 的和，得到单中心误差 $E'$ 的两个界
$$
 \sum_{n\le H}|E'(n)|^2\ll_* HK/Q,\qquad
 \sum_{\mathcal S}|E'(n)|^2\ll_* (K/Q)(X^3+MX).
 \tag{2}
$$
这次全窗均方界略弱于双中心，但任意子集界强得多。取 $V'=N^{.01}$，因 $K X/Q\ll1$，在 $|E'|>V'$ 处的绝对和
$$
 \ll_* K X^3/(Q V')=N^{.315+o(1)} .
$$
大值删去后四次均值 $\ll_* (V')^2 K/Q\ll_*N^{-.1425}$。交换 $p,r$ 同理。

### 同时插值

先把两个单中心误差、双中心误差分别取实部。对各自大值集上的误差施以前稿 §4 的核插值，三份修正相加，允许大值集重叠。双中心用原阈值 $N^{.081}$。所需修正的系数总绝对值仍 $\ll_*N^{.401}$，核的交叉影响 $\ll_*N^{-.092}$。因此确定性误差四次均值仍 $\ll_*N^{-.004}$，每个加法系数 $\ll1/(Q\mathcal L^6)$，本原变换 $o(B)$。按前稿 §5 补成相同模长即得
$$
 \sum_{n\le H}\tau(n)|\mathcal F(n)-G(n)|^4\ll H\mathcal L^{-100},\qquad
 |f_q(a)|\ll 1/(q\mathcal L^6).
 \tag{3}
$$
因此固定平移下，替换最多四个矩阵项、同时保留绝对值至多 $\mathcal L^{10}$ 的权，误差 $\ll H\mathcal L^{-10}$。这里只比前稿多用 $\|G\|_\infty\ll\mathcal L$。

## 3　完整均值

前稿 §6 完整协方差与任意剩余类估计仍适用。进一步，考虑固定的四个项 $\mathcal F((i+a_k)b_k)$ 在 $i$ 上的完整均值。展开后，若 $(q_k,b_k)>1$，整份为零，由本原 Gauss 和性质。否则固定 $q_1,\ldots,q_4$，令 $d=[q_1,\ldots,q_4]$。频率同余
$$
 \sum_{k=1}^4 a'_k b_k d/q_k\equiv0\pmod d
$$
在所有类上的解数为 $\prod q_k/d$，因为映射到模 $d$ 的加法群是满射。限制各 $a'_k$ 为单位只会减少。因此固定分母元组对完整均值的贡献 $\ll1/(d\mathcal L^{24})$。$d$ 只含 $[N^{.0013},N^{.095}]$ 中至多 52 个素因子，每个 $d$ 上只有有界个元组，且
$$
 \sum_d1/d\le \prod_{N^{.0013}\le s\le N^{.095},\,s\text{ 素}}(1+1/s)\ll1
$$
由 Mertens 估计成立。故完整均值一致 $\ll\mathcal L^{-24}$，在 $\ll H\mathcal L$ 个格点上扣去无碍。对任何固定个数的线性平移项都可同样处理。

## 4　单个移位、行能量与列对

暂去掉整体的 $-\mathcal L$。若 $i$ 对两组都活跃，则两个格点上的 $G_1G_2$ 均有固定正下界。取 $i=prt,\ p\in\mathcal P_1,r\in\mathcal P_2,\ 1\le t\le N^{.04}$。这些表示唯一，倒数和 $\gg1/\mathcal L$，每行共同有效的 $j$ 有 $\gg H/i$ 个。由此单移位二次积的正贡献 $\gg H/\mathcal L$。

单个组的二次积为负，须 $i$ 在该组不活跃而 $j,j+h$ 恰一活跃，此时积的绝对值 $\ll1/\mathcal L$。另一组若两格都不活跃，另给 $O(1/\mathcal L^2)$。否则另一组至少有一个位置活跃。若两组的活跃乘数落在同一列或行列各一处，计数至多
$$
 \ll H\mathcal L
 \left(\sum_{p\in\mathcal P_1}1/p\right)
 \left(\sum_{r\in\mathcal P_2}1/r\right)\ll H/\mathcal L.
$$
这里另一组必须给出正的二次积才有总负贡献，所以若无活跃行，该组在两列同时活跃或同时不活跃。故负贡献合计 $\ll H/\mathcal L^2$。对含 $\Lambda(j)\Lambda(j+h)$ 的负项，活跃的列必须为 $p^k,\ p\asymp X,\ k\ge2$，因为 $j>T\gg X$。对应行数合计 $\ll H\sum_{p\asymp X,k\ge2}1/p^k\ll H/X$，可吸收全部对数。恢复 $\mathcal L^2$ 并用 (3) 即得 (1) 中的二阶结论。

行能量只取 $i=pr$，$\sum1/(pr)\gg1/\mathcal L^2$，恢复 $\mathcal L^2$ 后即有 $\gg H^2$。对角界由 $|G|\ll\mathcal L$ 和 (3) 直接得到。要找强列对，可取 $p\in[X,1.1X]$、$r\in[3X,3.3X]$，$i=pr\in[3P,3.63P]$，列 $j,k$ 都在 $[.10H/P,.12H/P]$ 且两组都不活跃。整个公共支撑上 $G(ij)=G(ik)$，这些特别的 $i$ 上 $|G(ij)|\gg\mathcal L$。故 $i$ 加权内积 $\gg P^2$。由 (3) 舍掉平方误差大于 $P/\mathcal L^6$ 的列，损失 $o(H/P)$ 个，剩余列对仍满足前稿 §7 的结论。

## 5　相邻两行的三次命中界

对任意 $0<|g|\le N^{.203}$，有
$$
 \sum_{\substack{1\le i\le H,\ i+g>0\\
 i\text{ 两组均活跃},\,i+g\text{ 第二组活跃}}}\frac1i
 \ll\mathcal L^{-2}.
 \tag{4}
$$
两组可交换。写 $i=prt,\ p\in\mathcal P_1,\ r\in\mathcal P_2$，取 $s\in\mathcal P_2$ 整除 $i+g$。若 $s\mid g$ 则 $s\mid i$，这样的 $s$ 只有有界个，谐和和 $\ll\mathcal L/X$。其余情形 $(t,s)=1$，固定 $t,s$ 得
$$
 pr\equiv -g\bar t\bmod s .
$$
所需的二元上筛为，对非零 $c\bmod s$，
$$
 \#\{p\in\mathcal P_1,r\in\mathcal P_2:pr\equiv c\bmod s\}
 \ll X/\log^2 X . \tag{5}
$$
由此再对 $t\le H$ 求倒数和，乘 $O(X/\log X)$ 种 $s$ 和 $X^{-2}$，即得 (4)。

### 5.1　(5) 的初等证明

对素数 $s$，令 $K(a,b)=\sum_{x\ne0\bmod s}e_s(ax+b/x)$。由正交关系
$$
 \sum_{a,b\bmod s}|K(a,b)|^4
 =s^2\#\{x+y=z+w,\ x^{-1}+y^{-1}=z^{-1}+w^{-1}\}\le3s^4.
$$
各变量取非零类。若 $x+y\ne0$ 则 $xy=zw$，解至多两种排列，若为零则直接计数。当 $ab\ne0$，有 $K(a,b)=K(1,ab)$，每个乘积重复 $s-1$ 次，故 $|K(a,b)|\ll s^{3/4}$。恰一个参数为零时和为 $-1$。

取 $y=X^{.01}$。考虑平方自由 $d\le y$，以
$$
 B_y=\sum_{d\le y,\,d\ {\rm sf}}1/\phi(d),\qquad
 \sum_{f\mid d,\ d\le y,\,d\ {\rm sf}} \lambda_d/d
       =\frac{\mu(f)}{B_y\phi(f)}
$$
定义 $\lambda_d$。反演得 $\lambda_1=1,\ |\lambda_d|\le d$。由 $\gcd(d,e)=\sum_{f\mid d,e}\phi(f)$，
$$
 \sum_{d,e}\lambda_d\lambda_e/[d,e]=1/B_y.
$$
且 $B_y\gg\log y$，因为每个整数写成平方自由部分与平方数的积，谐和和至多为 $\sum_{d\le y,\,d\ {\rm sf}}1/d$ 的常数倍。

以 $(\sum_{d\mid m}\lambda_d)^2$ 分别上界两个区间内的素数指示。展开后固定两个最小公倍数 $a,b\le y^2$，把两个变量分别写成 $au,bv$，令 $I_1,I_2$ 为 $u,v$ 的相应整数区间。$s>y^2$。单位同余 $uv\equiv c/(ab)\pmod s$ 的计数为
$$
 \frac{s-1}{s^2}|I_1||I_2|+O(s^{3/4}\log^2 s)
 =\frac{3(s-1)X^2}{s^2ab}+O(s^{3/4}\log^2 s).
$$
这是把两个区间按模 $s$ 的计数作离散 Fourier 展开，归一化后各自系数绝对和 $\ll\log s$，非零频率对用上面的 $K$ 界。若交换两组，两个原区间的长度仍为 $X,3X$。端点取整的主项变化 $O(1)$。故上筛后的总费用
$$
 \ll X/B_y^2+y^8 X^{3/4}\log^2 X\ll X/\log^2 X .
$$
这证明 (5)。

## 6　每对给定移位的四次下界

仍暂去掉整体 $-\mathcal L$。对每组 $s$，四角的 $G_s$ 乘积为负当且仅当两行恰一活跃且两列也恰一活跃。此时其绝对值 $\ll1/\mathcal L$。当两行都活跃或两列都活跃时，四角全为正且乘积有固定正下界。其余正情形下，至少两个格点不活跃，乘积 $\ll1/\mathcal L^2$。

先给正下界。在 $N^{.38}\le i\le N^{.42}$ 内分出 $\gg\mathcal L$ 个不交二进区间 $[Y,2Y)$。令 $i,i+g$ 同时在第一组活跃。对第一组的两个不同素数作中国剩余定理，因 $Y\gg X^2$ 有固定幂余量，每对素数给出 $\gg Y/X^2$ 个 $i$。每个 $i$ 的表示重数有固定上界。故这样的 $i$ 有 $\gg Y/\mathcal L^2$ 个。对每个 $i$，在 $[.29H/i,.40H/i]$ 内对 $j,j+h$ 和第二组重复此论证，因为 $H/i\ge N^{.397}$ 且 $X^2=N^{.325}$。所有角落均有效，故正贡献 $\gg H/\mathcal L^3$。

负部分不妨设第一组的乘积为负。这一组已要求一行一列活跃，有效格点数至多 $O(H/\mathcal L)$，按两个活跃因子在其交点处计数即可。若第二组的正乘积 $\ll1/\mathcal L^2$，则此类负部分 $\ll H/\mathcal L^4$。否则第二组两行活跃或两列活跃。前一情形选出两组均活跃的行 $i'$，另一行是 $i'\pm g$，用 (4)。对给定 $i'$，第一组活跃列 $j'$ 满足 $j'\le H/i'$，共有 $\ll H/(i'\mathcal L)$ 种。故总格点数 $\ll H/\mathcal L^3$。乘以第一组负乘积的绝对值，仍为 $\ll H/\mathcal L^4$。两列活跃时交换行列即可。

恢复 $\mathcal L^4$、使用 (3)，并由 §3 扣去完整均值，得 (1)。同一个模型同时适用于全部短移位。
