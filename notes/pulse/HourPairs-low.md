# 低导子统一估计与三素数总量

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日，供[配对复核与推广](HourPairs.md)使用的研究证明稿。这里证明所需的解析输入，未在 Lean 中形式化显式公式、零密度和混合大筛。复核时尤其请检查第 4 至 6 节。以下所有常数可以无效。

## 1. 精确陈述

令 $X\le N<2X$，$N$ 为偶数，$2A\le N$，$A+H\le N$，$H\ge X^{0.650}$。写
$$
 L=A+\lfloor H/4\rfloor,\quad R=A+\lfloor H/2\rfloor,\quad
 W=R-L,\quad \ell=\log X.
$$
只对与 $N$ 互素的奇平方自由模数求和。令
$$
 M_q(n;N)=\frac1{\varphi(q)}\sum_{\chi\bmod q}^{*}\chi(n)\overline{\chi(N)},
 \qquad P_q=\sum_{n\in I} f(n) M_q(n;N),
$$
星号表示本原。模一有唯一特征。考察三种 $(I,f)$。

* 直筛取 $I=(L,R]$，若 $n=p$ 为素数则 $f(n)=\log p$，否则为零。
* 反射取 $I=[N-R,N-L)$。第一种 $f(n)$ 为 $xyz=n$ 的有序素数三元组个数乘 $1/6$，三个素数都大于 $X^b$。第二种权为 $1/4$，只要求 $X^a\le x\le(2X)^b$，$y,z>X^b$。取 $a=19/200$，$b=181/600$，允许各因子相同。

对任意固定 $B>0$，一致有
$$
 \sum_{1<q\le X^{0.03}} |P_q| \ll_B H\ell^{-B}. \tag{1}
$$
直筛取 $P_1=W+O_B(H\ell^{-B})$。反射取
$$
 P_1=(I_f+o(1))W/\log N,\qquad
 I_f=c\iint\frac{du\,dv}{uv(1-u-v)}. \tag{2}
$$
这里 $u,v>b$，第一种 $c=1/6$ 且 $1-u-v>b$，第二种 $c=1/4$ 且 $a\le1-u-v\le b$。

本节下限 $0.650$ 已低于 $1-b=419/600$。因此不能再直接沿用原低模数稿 §3（早期笔记，未收录）中对两条未标记边各单独作均方的做法。我们对同一频率下整个乘积先求小于一次的矩，再与二次矩插值。这个做法也能处理靠近 $N$ 量级的移动素数窗口。

## 2. 混合乘法大筛的一个证明

若复系数 $b_n$ 支于 $n\asymp Y$ 且 $U,Q\ge1$，则
$$
 \int_{-U}^U\sum_{q\le2Q}\frac{q}{\varphi(q)}
 \sum_{\chi\bmod q}^{*}\Big|\sum b_n\chi(n)n^{it}\Big|^2dt
 \ll (Y+Q^2U)\sum |b_n|^2 . \tag{3}
$$
先简证不积分的估计。若系数支于长 $J$ 的任意整数段，将 $F(\alpha)=\sum b_n e^{2\pi i n\alpha}$ 乘上单位相位，把频率移到 $[0,J]$。分母至多 $2Q$ 的既约分数模一两两距离至少 $1/(4Q^2)$。以它们为中心取长度 $1/(4Q^2)$ 的不交小段。每个中心处的 $|F|^2$ 至多是段平均加该段上 $\int 2|F'||F|$。求和，用 Parseval 与 Cauchy，得到 $(4Q^2+4\pi J)\sum |b_n|^2$。对本原特征，Gauss 和将 $\chi(n)$ 写为单位类上的 $\overline{\chi}(r)e^{2\pi i rn/q}$ 之和除以模长 $\sqrt q$ 的常数。取绝对值平方后将本原扩大到全部特征，用正交，乘上 $q/\varphi(q)$ 后恰被对应分母的既约点平方和控制。这个恒等式在 $(n,q)>1$ 时也成立，因为本原特征在模 $q/(q,n)$ 的退化同态核上非平凡。

再将 $\sum b_n\chi(n)\delta_{\log n}$ 与 $1_{[-1/(2U),1/(2U)]}$ 卷积。按 Fourier 核 $e^{-ist}$，后者的变换在 $|t|\le U$ 上模至少是正绝对常数乘 $1/U$。由 Plancherel 可支付 $O(U^2)$ 后估计滑动短和的均方。每一短和支于长 $O(Y/U+1)$ 的整数段，每个 $n$ 在积分中只出现长度 $1/U$，由上段即得 (3)。无须将短和起点也算入其长度。

## 3. 平滑代价与分盒

取 $K=B+20$，$\delta=\ell^{-K}$。把区间指示与固定形状、支于 $[-H\delta,H\delta]$ 的光滑单位质量非负核卷积，得到 $F$. 在直筛令尺度 $Y_1=R$ 并取一个光滑素数权，在窗口及过渡区等于一，支于 $[R/8,4R]$。在反射分别按素数尺度 $Y_i$ 二进分段，先交上规定的固定范围，再将各段指示与宽 $\delta Y_i$ 的光滑核卷积。仅保留扩张后乘积支撑与窗口相交的盒。反射窗口及过渡区位于 $[X/8,3X]$，故盒的个数 $O(\ell^3)$，有
$$
 Y=Y_1Y_2Y_3\asymp X,\quad Y_1\gg X^a,\quad
 Y_2,Y_3\gg X^b,\quad Y_i\ll X^{1-a-b}=X^{181/300}.
$$
直筛时记 $Y=Y_1$。两种情形都有 $H\ll Y\ll X$。

为说明过渡代价，对奇平方自由模数，逐素数正交给出
$$
 M_q(n;N)=1_{(q,n)=1}\prod_{p\mid q}\left(1_{p\mid N-n}-\frac{1}{p-1}\right).
$$
展开并用 $\sum_{j\le Z}1/\varphi(j)\ll 1+\log Z$，有
$$
 \sum_{q\le Z}|M_q(n;N)|
 \ll \ell\sum_{\substack{d\le Z,\ d\mid N-n\\(d,N)=1}}1,\qquad Z=X^{0.03}. \tag{4}
$$
该调和估计可由 $j/\varphi(j)=\sum_{k\mid j}\mu^2(k)/\varphi(k)$ 直接推出。对窗口端点的两段，先按 $d$ 数整数，费用至多 $O(\ell^2(H\delta\ell+Z))$，已包括直筛的 $\log p$ 及模一。反射三元组的有序表示数有绝对常数上界。

对反射盒中第 $i$ 个素数的边界过渡段，枚举这条边的整数 $v$。若 $d\mid N-vm$ 且 $(d,N)=1$，必有 $(v,d)=1$。余下的两个素因子之积 $m$ 落在一条模 $d$ 的剩余类中，且至多有两种有序表示。由 (4)，单盒单边总费用至多
$$
 O\left(\ell(\delta Y_i+1)\sum_{d\le Z}
       \left(\frac{H}{Y_i d}+1\right)\right)
 \ll \delta H\ell^2,
$$
因为 $Y_i\gg X^a$，$ZY_i\ll X^{0.633334}=o(H)$。加总各盒仍满足 (1) 的精度。由此可以在显式公式中使用光滑因子，不借用对硬截断的高阶频率衰减。

## 4. 共用零点的分数次矩

令 $r=1$ 或 $3$ 为因子数，$Y=\prod_i Y_i$，$U=10(Y/H)X^{0.002}$。每条边用相应光滑权 $\psi_i(v/Y_i)$，支撑在固定紧正区间，归一化变量上的 $j$ 阶导数为 $O_j(\ell^{Kj})$。设
$$
 A_i(\chi,t)=\frac1{Y_i}\sum_{p\ {\rm prime}}
       \psi_i(p/Y_i)w_i(p)\chi(p)p^{it},\qquad
 P(\chi,t)=\prod_{i=1}^r A_i(\chi,t).
$$
直筛取 $w_1(p)=\log p$，反射各边取一。取 $\theta=19/20$。对每个固定 $1<q\le X^{0.03}$，
$$
 \sum_{\chi\bmod q}^{*}\int_{-U}^U |P(\chi,t)|^\theta dt
 \ll \ell^{C_K}. \tag{5}
$$
若 $q\le\ell^J$，其中 $J$ 任意固定，则右边可换成 $O_{J,K,D}(\ell^{-D})$，$D$ 任意。$q=1$ 时各边减去主极点积分后，误差的乘积满足同一加强估计。

证明用 [Thorner–Zaman 定理 2.1，式 (2.1)](https://arxiv.org/pdf/2108.10878#page=4) 的固定模数密度估计
$$
 \sum_{\chi\bmod q}N_\chi(\sigma,V)\ll(qV)^{2.41(1-\sigma)},\quad V\ge1.
$$
在 $q=1$ 时非平凡零点也属于模二主特征，使用模二的估计。取 $V=2U$，因 $Y\ll X$ 与 $H\ge X^{0.650}$，有
$$
 q V\ll Y X^{-0.618}\ll Y^{0.382}\le Y^{0.383},
 \qquad 2.41\cdot 0.383<0.95.
$$
这给临界线项和密度求和都留下固定余量。

对本原非主特征写 $\mathcal E_i=A_i$。在 $q=1$ 时令
$$
 \mathcal M_i(t)=\frac1{Y_i}\int_0^\infty
     \psi_i(v/Y_i)\frac{w_i(v)}{\log v}\,v^{it}dv,\qquad
 \mathcal E_i=A_i-\mathcal M_i.
$$
对任意固定的大整数 $j$，$|t|\le U$，有
$$
 |\mathcal E_i|\ll \ell^{C_{K,j}}
 \left(Y_i^{-1/2}+
       \sum_{\rho=\beta+i\gamma}Y_i^{\beta-1}(1+|t+\gamma|)^{-j}\right). \tag{6}
$$
这里的和含相应 $L(s,\chi)$ 的非平凡零点，按重数。具体地，用 $\psi_i(v/Y_i)w_i(v)/\log v$ 乘 $\Lambda(n)$ 取代素数和，按素数幂平凡计数，归一化误差 $O(Y_i^{-1/2}\ell^2)$。对这个光滑权取 Mellin 变换，沿 $\Re s=2$ 积分 $-L'/L(s,\chi)$ 乘权的变换在 $s+it$ 的值，移至 $\Re s=-1/2$。实部在该条带内时，变换除以 $Y_i$ 后的模为
$O_j(Y_i^{\Re s-1}\ell^{C_{K,j}}(1+|\Im s+t|)^{-j})$。这是在 $\log v$ 上分部积分的直接结果。跨过主极点产生上面的 $\mathcal M_i$，可能的零点 $s=0$ 可并到 $Y_i^{-1/2}$ 项。新直线上由函数方程、Gamma 因子的对数导数及右侧绝对收敛，$|L'/L|\ll\log(q(2+|\Im s|))$。横边取趋于无穷且与零点纵坐标距离至少常数倍 $1/\log(q(2+|\Im s|))$ 的高度，利用单位高内 $O(\log(q(2+|\Im s|)))$ 个零点和局部部分分式公式即可。取极限得到 (6)。

取 $j=2000$。因 $U\gg X^{0.002}$，在 $|t|\le U$ 上，$|\gamma|>2U$ 的尾项至多 $O(U^{1-j}\ell)$，可并入 $Y_i^{-1/2}$。记 $\nu_i=\log Y_i/\log Y$，则 $\nu_i>0$ 且 $\sum\nu_i=1$。把剩余零点写成一张共同的表，令 $z_\rho=Y^{\beta-1}$，$v_\rho=(1+|t+\gamma|)^{-j}$，额外放入 $z_*=Y^{-1/2},\ v_*=1$。由单位高零点数界，$\sum v_\rho\ll\ell$，这里包括附加项。加权幂平均给
$$
 \prod_i\sum_\rho v_\rho z_\rho^{\nu_i}
 \le \left(\sum_\rho v_\rho\right)^{r-1}\sum_\rho v_\rho z_\rho.
$$
这一步同时使用同一个特征、同一个频率和同一张零点表，允许盒的各边不等长。升至 $\theta<1$ 次幂后用次可加性。因为 $j\theta>1$，每个零点的核积分至多为常数。故左边的误差乘积分数矩不超过固定对数幂乘
$$
 q UY^{-\theta/2}+
 \sum_{\chi\bmod q}^{*}
 \sum_{|\gamma|\le2U}Y^{-\theta(1-\beta)} .
$$
第一项有幂节省。第二项按 $m\le(1-\beta)\log Y<m+1$ 分组，每组代价
$O(\exp(-(\theta-2.41\cdot0.383)m))$，得 (5)。

当 $q\le\ell^J$，用 [Thorner–Zaman 式 (2.4)](https://arxiv.org/pdf/2108.10878#page=5) 及 [Siegel 界的实零推论](https://people.math.harvard.edu/~elkies/M259.02/free_q.pdf#page=5)。可能的实零有 $1-\beta\gg_J q^{-1/(2J+2)}\gg_J\ell^{-1/2}$。其余零点有 $1-\beta\gg_J \ell^{-2/3}(\log\ell)^{-1/3}$。因此上面的 $m$ 从至少常数倍 $\ell^{1/3}(\log\ell)^{-1/3}$ 开始，任意固定对数损失都能吸收。相同理由由 (6) 及 $Y_i\gg X^a$ 给出每条单边误差在该范围内均为 $O_D(\ell^{-D})$。这就证明全部断言。

## 5. 二次矩及插值

对 $Q\le q<2Q$ 且 $q\le X^{0.03}$，(3) 直接用于整个乘积。合并后的未归一化系数平方和 $\ll Y\ell^2$，因为完整有序素数分解至多六种。又 $Q^2U/Y\ll X^{0.062}/H$，所以
$$
 \sum_{q\asymp Q}\sum_{\chi\bmod q}^{*}\int_{-U}^U |P|^2dt\ll\ell^2.
$$
以 $v=|P|$，取 $R_*=Q^{-1/21}$。逐点有
$$
 v\le R_* v^{19/20} + R_*^{-20}v^2
$$
（按 $v^{1/20}\le R_*$ 与否分两种情形）。因此由 (5)
$$
 \sum_{q\asymp Q}\frac1{\varphi(q)}
 \sum_{\chi\bmod q}^{*}\int_{-U}^U |P|dt
 \ll Q^{-1/21}\ell^{C'_K}. \tag{7}
$$
此处可用 $q/\varphi(q)\ll \ell$。分数矩中的 $C_K$ 与小模数截点 $J$ 无关。先选 $K$，再选 $J>21(C'_K+B+10)$。于是 $Q\ge\ell^J$ 的部分求和后，仍可支付盒数和所需精度。更小的 $q>1$ 在第 4 节用强化后的 (5)，并用 $|P|\ll\ell$，即可得到任意固定负对数幂。这个插值的测度空间版本见 [low_moment](../../lean/ShortIntervalChenHourPairsScale.lean)。

## 6. 反演、主极点与实际端点

$\widehat F(t)=\int F(v)v^{-it}dv/v$ 满足
$$
 |\widehat F(t)|\ll_j (H/Y)(1+|t|H\delta/Y)^{-j}.
$$
在反演中每盒乘回 $Y$，所以主频段 $|t|\le U$ 的绝对误差至多是常数乘 $H$ 再乘上节积分。外段直接用 $|P|\ll\ell$，即使为全部模数多付 $X^{0.03}$，相对 $H$ 的代价也至多
$O_j(X^{0.03}\ell U (X^{0.002}\delta)^{-j})$。例如取 $j=1000$ 就有固定幂次节省。这完成 (1)。

对模一，将 $\prod_i A_i$ 展成所有 $\mathcal M_i$ 与 $\mathcal E_i$ 的乘积。全是误差的项用第 4 节，混合项中一条主边有 $|\mathcal M_i(t)|\ll\ell^{C_K}(1+|t|)^{-2}$，另一条误差边有任意负对数幂的一致界。其余边有平凡的对数界。因子个数有限，费用仍为 $O_B(H\ell^{-B})$。全是主项时撤回 Mellin 反演。直筛得到 $\int F(v)dv=W$。三元反射得到对 $F(xyz)$ 以 $dx\,dy\,dz/(\log x\log y\log z)$ 及平滑边权积分。对于边端点的还原，固定处在过渡区的 $x$ 后，另两条边内 $yz$ 的区间长 $O(H/x)$。固定 $y$ 后可直接对 $z$ 积分，合计 $O(H/x)$，故单盒代价 $O(\delta H)$。其余边同理。还原 $F$ 的端点每盒也只付 $O(\delta H)$。

合计硬边界盒后改变量 $m=xyz$，$u=\log_X y,\ v=\log_X z$。积分变为
$$
 c\int_I\frac{dm}{\log X}
 \iint_{\mathcal D(m)}
 \frac{du\,dv}{uv(\log_X m-u-v)} .
$$
由于 $m\asymp X$，各个分母有统一正下界，变动域与 (2) 的极限域只相差有限条宽 $O(1/\ell)$ 的边界带。这给出 (2)。所有代价都对 $N,A,H$ 的合法选择一致。

**使用范围。** 此处没有调用原项目的 GRH 相关模块。固定模数零密度、零点无零区和 Siegel 界均是纸面引用。前述解析步骤没有因为某个有限不等式在 Lean 中通过而自动得到机器核验。

## 7. 去掉人为分盒边界后的短窗版本

将 $0.650$ 进一步放宽到任意固定 $k>7/12$。此处只断言 (1) 的上限换成 $X^\lambda$，其中 $\lambda=\lambda(k)>0$ 可以很小，(2) 不变。对 $7/12<k\le0.65$，先取
$$
 c>12/5,\quad 0<\lambda<0.03,\quad \epsilon_0>0,\quad
 \tfrac12<\theta<1,\qquad c(1-k+\lambda+\epsilon_0)<\theta .
$$
例如 $k=0.600$ 可取 $c=2.41,\lambda=0.005,\epsilon_0=0.002,\theta=0.99$。取 $U=10(Y/H)X^{\epsilon_0}$，将第 4 节的 $2.41$ 换成 $c$，按 Thorner–Zaman 定理 2.1 允许取任意这样的 $c$。此时 $q(2U)\ll Y X^{-k+\lambda+\epsilon_0}\ll Y^{1-k+\lambda+\epsilon_0}$，仍有严格余量。选择足够大的固定分部积分阶数，使 $U$ 以外的两个尾估计按原证明成立。第 5 节插值改为
$$
 v\le Q^{-(1-\theta)/(2-\theta)}v^\theta+
       Q^{1/(2-\theta)}v^2 .
$$
按 $v\le Q^{-1/(2-\theta)}$ 与否立得。于是 (7) 的节省指数变为 $(1-\theta)/(2-\theta)>0$。模数乘上一段固定对数幂不影响最终结论。

当 $k$ 接近 $7/12$ 时，不能继续引用第 3 节的 $X^\lambda Y_i=o(H)$。某条边可能已有 $Y_i>H$。因此把素数轴上的分盒改为**光滑恒等分解**。具体地，取一个非增的光滑函数 $\psi$，区间 $[0,1]$ 上为一，$[2,\infty)$ 上为零。函数 $\psi(v)-\psi(2v)$ 的全部二进缩放在 $v>0$ 上的和恒等于一，支撑在 $[1/2,2]$。先只对真正的素数边界 $X^a,X^b,(2X)^b$ 作相对宽度 $\ell^{-K}$ 的平滑，再乘这个恒等分解。实际有端点误差的盒中，相关一边必有 $Y_i\ll X^b$，从而 $X^\lambda Y_i\ll X^{b+0.03}=o(H)$。其余盒没有人为的端点误差，各条边的导数仍满足第 4 节所需的界。用 Mellin 反演撤回主积分时，先把光滑恒等分解求和，再撤回真边界的平滑，费用不变。直筛仍只用 $Y_1=R$ 一个尺度。

这个论证只扩展了**低导子**和**总量**，不能未经重新验算就把主稿第 3 节的高导子曲线外推到更低的 $k$。配套的短窗计数见[主稿 §6](HourPairs.md)。

**形式核对。** PairsZeros.common、fractional、strips（项目模块 `HourPairsZeros`） 分别核对第 4 节的共同权表不等式、给定主控函数后的分数矩积分以及零点条带的有限几何级数。对 (6) 先截到 $|\gamma|\le2U$，常数项作为表中额外一行。未形式化的关键输入仍有显式公式本身和零密度估计。
