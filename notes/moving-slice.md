# 移动窗口中一族五素因子模数的分布估计

**joodty · v1.1.0**　[阅读指南](../RESULTS.zh.md) · [验证范围](../FORMALIZATION.md) · [MIT](../LICENSE)

> 本文为待复核的阶段研究。旧结论的分析输入与 GRH 相关依赖见[原稿说明](../PAPER.zh.md)。文中的“项目模块”沿用原环境的名称，省略 ShortIntervalChen 前缀。可独立使用的公开模块附源码链接。没有整题验收结论。

2026 年 12 月 14 日，研究稿。续[原点窗口稿](prime-slice.md)及[主记录 §7–9](rectangle.md)。任务 L-goldbach-cut-7c10a347ab9f2a189f5c090a。下文是待独立复核的解析论证，Lean 只验证文中指明的有限恒等式、分组和参数预算。

## 1. 断言与尺度

仍取充分大的偶数 $N$，$2A\le N,\ A+H\le N$，这一次允许任意位置 $A\ge0$，要求 $H\ge N^{0.87125}$。写 $L=A+\lfloor H/4\rfloor,\ R=A+\lfloor H/2\rfloor$。于是 $R-L\asymp H$，$R\le3N/4$，$R\asymp L$。

$w(z)=\log_N z$。取任意一批与 $N$ 互素的模数 $q=p r s v u$，五个因子均为素数，指数 $(w(p),w(r),w(s),w(v),w(u))$ 分别在下列五个中心的 $0.00001$ 以内：

$$
(0.24550,\ 0.08410,\ 0.02400,\ 0.01200,\ 0.00600).
$$

有 $0.37155\le d=w(q)\le0.37165$。本稿对这族模数主张

$$
\sum_q\left|\sum_{\substack{L<\ell\le R\\\ell\ {\rm prime}}}
(\log\ell) M_q(\ell)\right| \ll H N^{-\delta},\qquad
M_q(n)=1_{(n,q)=1}\prod_{z\mid q,\ z\ {\rm prime}}
\left(1_{z\mid N-n}-\frac1{z-1}\right) . \tag{1}
$$

存在某个固定 $\delta>0$ 即可。§5 把 $M_q(\ell)$ 换成 $1_{\ell\equiv N\bmod q}-1/\varphi(q)$。最远位置 $R\asymp N$、最短允许长度时，短矩形上分别对两侧用大筛给出的模数门槛 $H/\sqrt R$ 对应指数 $0.37125$。五段之和超过该值；各自也符合 $w(p)+3w(r)<0.49999$ 和 $w(prs)+3w(v)<0.49999$ 的筛选条件。这两个比较不保证所有筛权非零或全部待处理模数形状都能覆盖。

## 2. 分解

对模数取任意模不超过 1 的权。与原点稿 §2 一样，$1\le n<N$ 上掩码的绝对值总和为 $N^{o(1)}$，素数幂代价 $\ll N^{1/2+o(1)}$。用五阶 Heath–Brown 恒等式，对每个变量及模数因子分二进层。令 $h$ 是算术变量各尺度乘积的底 $N$ 对数，$\zeta=\max(0,\log_N(R/H))$。非空层有

$$
h=\log_N R+O(1/\log N),\quad
0.87124\le h\le1.00001,\quad \zeta\le h-0.87124.
$$

用 $\tau=0.3749 h,\ g=h-2\tau=0.2502h$ 重作原点稿 §2 的三分。小 Möbius 因子的指数至多 $0.201<g$，且 $4g>h$。

* Type I 有指数超过 $h-\tau$ 的光滑变量。固定其他变量后按原点稿的容斥消去主项，硬区间上作分部求和，代价 $\ll N^{d+\tau+o(1)}\ll N^{0.747}$。
* Type II 能将乘积分成两组，指数皆至少 $\tau$。在 §3 处理。
* Type III 的三个大变量指数 $u_1\le u_2\le u_3$，其余之和 $\sigma$。有 $u_1+u_2+u_3+\sigma=h,\ u_3+\sigma<\tau,\ 2\sigma<3\tau-h$，三个大变量均只带平滑权或再乘一个对数。在 §4 处理。

[MovingSplit](../lean/ShortIntervalChenAsterMovingSplit.lean) 中 trichotomy、short_weight、thresholds 已核验上述分类及接下来所用的长度。

## 3. Type II 和两次沿同一列差分

### 3.1 使用有效长度

令两侧的数值尺度为 $U,V$，$UV\asymp R$。取 $\Delta=\min(1,H/R)$，将第一侧切为长度 $c_0 U\Delta$ 的区间，$c_0$ 是足够小的绝对常数。每片可用的第二侧落在一个长度 $O(V\Delta)$ 的区间中，按需要再分成常数个长度 $c_0V\Delta$ 的片。第一侧切成 $O(\Delta^{-1})$ 片，所用矩形的面积和 $\ll UV\Delta\ll H$。可将系数补零，矩形稍扩张仍有 $mn<N$。用主记录 §7.7 的 Fourier 分离保留精确的硬截断。

写短边有效长 $J=N^a$、长边 $M=N^b$，忽略常数倍，$a\le b$。两侧所在的整数位置可以远大于长度。第一次 Poisson 多出的平移相位与短边的两列变量无关。现在有
$$
a\ge\tau-\zeta\ge0.2461,\qquad a+b=h-2\zeta\ge0.7424.
$$

每个模数素因子层以一个实际值为代表，以下用 $p_0,r_0,s_0,v_0,u_0$ 表示指数，$d$ 为五者之和。每个模数切成 $x_0 y_0$，两因子尺度为 $X=N^x,Y=N^y$，$x+y=d$。

### 3.2 两个较长的范围

* 当 $0.288\le a\le0.331$，取 $x_0=psvu,\ y_0=r$。用原点稿 §3.2 的共享一列方法，外层固定第一份 $y_1$，第二份 $y_2$ 全部变化。即该节的 $s_2=1,T=Y$，使用参数 $(t_1,t_2)=(0,r_0)$。
* 当 $a\ge0.331$，取 $x_0=pr,\ y_0=svu$，用主记录 §7 的四标签估计，$(t_1,t_2)=(y,y)$。

原点稿 §3.3 的三个代价指数在各自范围都 $\le-0.0001$。多因子 $x_0$ 只增加了 $t\mid x_0$ 的选择，展开并按 $t$ 固定后各代价随 $X/t$ 单调增加，允许取 $t=1$ 检查。

### 3.3 更短时利用剩余周期

设 $0.2461\le a\le0.288$。从 $p$ 乘以 $\{s,v,u\}$ 中任意子集的积得到八种实际 $x_0$，其指数近似 $0.2455+0.006j,\ 0\le j\le7$。可以选到
$$
x\ge0.245,\qquad 0.0001\le a-x\le0.0062.
$$

重复主记录 §7.2–7.3。对 $x_0=tc$ 写 $P=X/t,\ e=\log_N t,\ H_t=PY^2/M$。在第一层对 $c,m$ 用 Cauchy，令短边之差 $n'-n=ck$，去掉 $k=0$ 和 $(y_1,y_2)\ge N^\eta$，相对二次矩代价 $N^{o(1)}(P/J+N^{-\eta})$。取 $\eta$ 充分小，因为 $y_i$ 的素因子均大于 $N^{0.005}$，留下的 $y_1,y_2$ 互素。$m$ 的 Poisson 只需 $0<|h_1|\ll N^\eta H_t$，且 $(h_1,y_1y_2)=1$。$H_t$ 太小时没有频率。

第二次 Cauchy 保留 $c,k,n,y_1$ 在外，内层对 $y_2,h_1$ 求和。外层计数 $\ll J^2Y$，去除短边系数后可以保留 $n,n+ck$ 都在短边区间内的硬截断。于是如原点稿 §3.2，须估计
$$
\frac1{J^2Y}\sum_{c,k,n,y_1}
 \left|Y^{-1}\sum_{y_2,h_1} w_{c;y_1,y_2,h_1}
 K_{c;y_1,y_2,h_1}(n,n+ck)\right|^2.
$$
权的模 $\ll N^{o(1)}$，与 $n$ 无关；$K$ 是主记录 §7.3 的局部乘积。第二次展开令另一份为 $y_4,h_2$。置 $Z=h_1y_4-h_2y_2$。若 $Z=0$，约分得 $y_2=y_4,\ h_1=h_2$，平凡估计相对代价 $\ll N^{\eta+o(1)}H_t/Y$。

现在 $Z\ne0$。固定除 $n$ 之外的指标。分解周期为两两互素的
$$
A_1=y_2,\quad A_2=y_4/(y_2,y_4),\quad Q=cy_1\asymp PY.
$$
$y_2,y_4$ 共有的素因子处两边整个局部函数划给 $A_1$。前两周期的函数只用有界性。对素数 $z\mid Q$，若 $z\nmid Z$，局部函数是 $1_{z\nmid n} e_z(C_z/n)$ 加 $O(1/z)$，其中 $C_z\ne0\bmod z$。在 $z\mid c$ 处直接合并两个逆元相位，在 $z\mid y_1$ 处两个局部常数交叉项各带 $1/(z-1)$。若 $z\mid Z$，只用常数上界。

### 3.4 差分估计的细节

依次用步长 $A_1,A_2$ 作 van der Corput 差分。对区间长至多 $J$ 的和，支集外补零。以 $D_i=\lfloor J/A_i\rfloor$ 为平移次数，平均 $jA_i\ (1\le j\le D_i)$ 后在母区间用 Cauchy，周期 $A_i$ 的因子先移到绝对值之外。每次归一化平方至多常数乘 $D_i^{-1}$ 加上对 $1\le k_i<D_i$ 的短移位相关绝对值平均。交集仍是一个区间，即使 $A_2=1$ 也适用。最终四个逆元极点的位移为 $0,b_1,b_2,b_1+b_2$，$b_i=k_iA_i$。

若 $z\nmid Z b_1 b_2$，差分有非零简单极点，即使两位移相等或相反也成立，见主记录 §9 和 [Pole](../lean/ShortIntervalChenAsterPole.lean)。加任意线性扭曲后用 [Weil 界](https://msp.org/ant/2014/8-9/ant-v8-n9-p.pdf#page=72) 得 $O(\sqrt z)$。至多删四点，局部误差项总损 $O(1)$。其余素数用平凡界，CRT 和区间完成给出末次归一化上界

$$
N^{o(1)}(Q^{-1/2}+\sqrt Q/J)\sqrt{(Q,Z k_1 k_2)} .
$$

$(A_1 A_2,Q)=1$ 在此删除了两个步长。对每个正整数区间 $1\le k\le D$，$\sum_k\sqrt{(k,Q)}\ll DN^{o(1)}$，对正倍数计数即可。两次均值不等式后原来的 $n$ 和除以 $J$ 至多

$$
N^{o(1)}\left[(Y/J)^{1/2}+(Y/J)^{1/4}+
\left((Q^{-1/2}+\sqrt Q/J)\sqrt{(Q,Z)}\right)^{1/4}\right].
$$

固定 $y_2,y_4,h_1,h_2$ 后 $Z$ 是非零且多项式大小，对 $c,y_1$ 的选择以全部同尺度整数上包，可用同一约数计数平均 $\sqrt{(Q,Z)}$，代价 $N^{o(1)}$。$k$ 有 $O(J/P)$ 种可能。故第二次平方的非退化部分至多 $N^{2\eta+o(1)} H_t^2$ 乘上式方括号去掉公因子后的量。

令 $E=2d-x-e-b$ 为 $H_t$ 的指数。短边所需条件为
$$
x-e-a,\ d-e-b\le-0.0001,\qquad
2E+0.0005\le
\min\{(a-y)/4,\ (d-e)/8,\ (2a-d+e)/8\}.
$$
[MovingFactors](../lean/ShortIntervalChenAsterMovingFactors.lean) 的 choose_short、shift_margin、five_cover 已核对八种实际因子选择和三段余量。取 $\eta$ 足够小，两次开方及所有二进分层后仍省一固定幂。

## 4. Type III 共用一个 Mellin 平移

### 4.1 只对窗口作 Mellin 反演

取足够小的固定 $\epsilon>0$，以 $HN^{-\epsilon}$ 为过渡宽度平滑乘积窗口，损失 $O(HN^{-\epsilon+o(1)})$。写权为 $\Phi(n/R)$，支集上 $|\log(n/R)|\ll\Delta$，$j$ 阶导数 $\ll_j(N^\epsilon/\Delta)^j$。取

$$
\widehat\Phi(t)=\int_0^\infty \Phi(x)x^{-it}\frac{dx}x .
$$

有 $\widehat\Phi^{(j)}(t)\ll_j\Delta^{1+j}$，用在 $N^{\zeta+2\epsilon}/2\le |t|\le N^{\zeta+2\epsilon}$ 光滑过渡的固定缩放函数截频，尾和任意省幂。将 $t$ 分为中心 $|t|\ll1$ 和正负两侧的光滑二进包 $|t|\asymp T=N^\lambda$，中心取 $T=1$。取 $\epsilon$ 足够小，则 $\lambda+0.8712\le h$。以 $\Delta$ 提出权的大小后，剩余权关于 $t/T$ 的各阶导数 $\ll_j N^{2\epsilon j}$。这里把窗口右端作为基准是为了该导数界。

三大变量尺度 $U_i=N^{u_i}$，冻结其余变量的积 $c\asymp C=N^\sigma$，合并系数 $\gamma_c\ll N^{o(1)}$。非互素时贡献为零。对固定的 $q,c$ 按原点稿 §4.1 三维 Poisson，得到

$$
\frac{U_1U_2U_3}{q^2}
 \sum_{h_1h_2h_3\ne0} K_q(h_1h_2h_3/c)\prod_{i=1}^3 I_i(t,h_i),
$$

另有 Mellin 相位 $(c/R)^{it}$。$K_q$ 是原点稿中各归一化三维 Kloosterman 函数加中心化修正的乘积，各局部缩放为 $N\overline{q/z}^{\,3}\bmod z$，$z\mid q$ 为素数。非单位输入时定义为零。记 $e(x)=\exp(2\pi ix)$，
$$
I_i(t,k)=\int W_i(z)(\log(U_i z))^{e_i}(U_i z)^{it}
                  e(-kU_i z/q)\,dz,\quad e_i\in\{0,1\}.
$$
这里 $W_i$ 是固定紧支于正数区间的平滑分割函数。频率绝对尺度 $H_i=qT/U_i$。

当 $|k|$ 大于足够大的常数倍 $H_i$ 时分部积分给 $\ll_j(\log N)(|k|U_i/q)^{-j}$。在其余范围用二阶导数检验得 $\ll(\log N)T^{-1/2}$，中心包用平凡界即可。故
$$
\sum_{k\ne0}|I_i(t,k)|\ll N^{o(1)} H_i T^{-1/2}.
$$
若 $H_i$ 很小则只有尾项，按 $\sum_{k\ge1} (k T/H_i)^{-j}$ 得同一结论。

用 Deligne 的归一化三维 Kloosterman 界 $|\mathrm{Kl}_{3,z}|\le3$，五个局部因子之积一致有界。按绝对值计入 $O(N^d)$ 个模数、$O(C)$ 个小因子积和 $\Delta T$ 的积分代价，除以 $H\asymp N^h\Delta$，基本代价指数为

$$
\rho=2d-h+\sigma+\tfrac52\lambda.
$$

若 $\lambda\le0.04$，则 $\rho\le-0.01$，已经完成。这一步及 §4.4 的余量见 [MovingPhase](../lean/ShortIntervalChenAsterMovingPhase.lean)。

### 4.2 在高频包中保留驻相

现在 $\lambda>0.04$。每个 $H_i\ge N^{0.035}$。除去任意次幂可忽略的部分，只需同号的 $k,t$，且 $|k|\asymp H_i$。这是在驻点远离固定支集时分部积分的结果。令 $z_0=q|t|/(2\pi |k|U_i)$，代入 $z=z_0 v$ 有精确等式

$$
I_i(t,k)= T^{-1/2}\exp\left(it\log\frac{q|t|}{2\pi\mathrm e |k|}\right)A_i(t/T,k),
$$
$$
A_i=T^{1/2}z_0\int W_i(z_0v)(\log(U_i z_0v))^{e_i}
                  \exp(it(\log v-v+1))\,dv.
$$

$A_i$ 关于 $t/T$ 的任意固定阶导数为 $O_j(\log N)$。事实上，对相位求一次导数带出 $T(\log v-v+1)$，在 $|v-1|\ll T^{-1/2}$ 内为常数阶。外部按 $|v-1|\asymp D$ 分层，每个导数损 $O(1+TD^2)$，沿 $v$ 分部积分每次赢 $O((TD^2)^{-1})$；多积分几次后求和即可。给 $t/T$ 再乘一个在本包上等于 1 的固定紧支光滑权，就可在稍大的固定区间作 Fourier 级数，各项系数关于级数指标任意次幂衰减且对 $k$ 一致。三个级数的线性相位都可以并入下文的 $\kappa t$。这一步不会把随 $t$ 变化的系数留在 Cauchy 外层。

令 $l=|h_1|\asymp U=H_1,\ r=|h_2 h_3|\asymp B=H_2 H_3$。同号影响并入 $K_q$ 的局部缩放。用约数界合并 $r$，需相对 $BUC$ 估计

$$
I=\frac1T\int\chi(t/T)\sum_{r,l,c}a_r b_{lc}K_q(rl/c)
 \exp(i(F(t)-t\log(rl/c)))\,dt,\quad
 F(t)=3t\log |t|+\kappa t .
$$

$a_r,b_{lc}$ 与 $t$ 无关，模为 $N^{o(1)}$，$\chi$ 支持在固定一侧的包上并满足 §4.1 的导数界，$c,l$ 均限制在模 $q$ 单位上。可以依次对各 Fourier 指标使用对 $\kappa$ 一致的估计，再用系数衰减求和。

### 4.3 先平均共同平移，再开平方

设 $W_0=N^{0.02}$，有 $W_0=o(T)$。将**整个**积分作 $t\mapsto t+v$，对 $0\le v\le W_0$ 平均。这是等式。把 $a_r r^{-it}$ 留在外层，对 $t,r$ 一同用 Cauchy，补到包含原 $r$ 支集的整个固定倍数区间。平方展开并交换求和积分后有

$$
\left|\frac{I}{BUC}\right|^2\ll
 \frac{N^{o(1)}}{W_0^2(UC)^2}
 \int_0^{W_0}\!\!\int_0^{W_0}
 \sum_{l,c,l',c'} |J|\ |S|\ dv\,dv',
$$
$$
S=\frac1B\sum_{r\asymp B}
 K_q(rl/c)\overline{K_q(rl'/c')}r^{-i(v-v')},
$$
$$
J=\frac1T\int\chi((t+v)/T)\overline{\chi((t+v')/T)}
 \exp i\left(F(t+v)-F(t+v')-t\log\frac{lc'}{l'c}\right)dt .
$$

标量 $(l/c)^{-iv}(l'/c')^{iv'}$ 取模后为 1。两份权在 $t$ 上的支集都包含于预先选定的稍大区间，故补全后积分没有额外端点。令 $k=lc'-l'c$。按 $t/T$ 求导，相位导数为

$$
3T\log |(t+v)/(t+v')|-T\log(lc'/(l'c)).
$$

第一项的绝对值与 $|v-v'|$ 可比，二阶及以上各固定阶导数为 $O_j(|v-v'|)$。所以多次分部积分可得：

1. $k=0$ 时仅需 $|v-v'|\le N^{3\epsilon}$。
2. $k\ne0$ 时仅需 $|k|\ll UC W_0 N^{3\epsilon}/T$。

其余部分任意省幂。每个固定 $k$ 对应的四元组个数至多 $UC N^{o(1)}$，因为枚举 $lc'$ 就确定了 $l'c$，再用两次约数界。当 $k=0$，用 $|S|\ll1$，由有效平移面积得到 $N^{3\epsilon+o(1)}/(UCW_0)$。

对于非零 $k$，用原点稿 §4.2 基于 [Fouvry、Kowalski、Michel 推论 3.4](https://people.math.ethz.ch/~kowalski/sums-of-products.pdf) 的区间估计，局部伸缩相同的判据正是 $z\mid k$。$r^{-i(v-v')}$ 的总变差 $O(1+|v-v'|)$，故

$$
|S|\ll N^{o(1)} W_0\sqrt{(q,k)}(q^{-1/2}+\sqrt q/B).
$$

按非零倍数计数，$\sum_{0<|k|\le K}\sqrt{(q,k)}\ll KN^{o(1)}$，若 $K<1$ 则和为空。综上

$$
\left|\frac I{BUC}\right|^2\ll N^{3\epsilon+o(1)}
\left\{\frac1{UCW_0}+
\frac{W_0^2}{T}\left(q^{-1/2}+\frac{\sqrt q}B\right)\right\}. \tag{2}
$$

对角处只用 [Deligne 的超 Kloosterman 和界，推论 2.2.17](https://www.research-collection.ethz.ch/server/api/core/bitstreams/eb48b17e-71ec-48fc-9d70-2a2d125cc33e/content#page=32)。选择先平移再 Cauchy，给对角多出 $W_0^{-1}$。并未把不同的三个 Mellin 变量当作独立随机量。

### 4.4 三项余量

写 $U_*=d+\lambda-u_1$，$B_*=2(d+\lambda)-u_2-u_3$。由 (2) 开方后三项的节省指数分别为
$$
\frac{U_*+\sigma+0.02}{2},\qquad
\frac d4+\frac\lambda2-0.02,\qquad
\frac{B_*}2-\frac d4+\frac\lambda2-0.02.
$$
在 $0.3715\le d\le0.3717$ 及 §2、§4.1 的约束下，它们分别至少超过 $\rho$ 达 $0.007,0.009,0.011$。见 MovingPhase.large_band。取 $\epsilon$ 足够小，支付平滑、截频和求和损失后还有固定幂次节省。结合 §2–3 即为 (1) 的纸面推导。

## 5. 普通同余偏差

同原点稿 §5，展开真因子后权的增长为 $N^{o(1)}$。本次所有真因子 $d_0>1$ 有 $N^{0.00599}\le d_0\le N^{0.3657}$。用主记录 §8 的立方根分解，单变量代价 $\ll R^{1/3}N^{0.3657+o(1)}$。其余两侧的数值尺度均 $\gg R^{1/3}$。按 §3.1 变成有效边长 $J,M\gg R^{1/3}\Delta$ 的短矩形。对 $d_0\asymp D_0$ 直接用本原特征展开和[乘法大筛](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Parkcitylectures.pdf#page=49)，相对矩形面积的代价与原点稿同式，

$$
N^{o(1)}(D_0^{-1}+J^{-1/2}+M^{-1/2}+D_0/\sqrt{JM}).
$$

此处 $\sqrt{JM}\asymp H/\sqrt R\gg N^{0.37125}$，故各项均有固定节省。得到某个固定 $\delta'>0$ 使

$$
\sum_q\left|\sum_{\substack{L<\ell\le R\\\ell\ {\rm prime}}}
(\log\ell)\left(1_{\ell\equiv N\bmod q}-\frac1{\varphi(q)}\right)\right|
\ll H N^{-\delta'}.
$$

主项保留窗口中实际的素数对数总和。本稿没有据此声称任意模数族可达该水平，亦没有证明整个 Chen 筛的正下界。深层解析工具均为纸面引用。

## 6. 只差分一次的四因子区域

本节把上面的估计推广到另一类模数。以下 $p,r,s,v$ **表示四个素因子的指数**。写 $d=p+r+s+v,\ G_0=2d-0.7424$，要求
$$
\begin{gathered}
0.242\le p\le0.246,\quad0.080\le r\le0.0849,\quad
0.026\le s\le0.034,\quad0.012\le v\le0.015,\\
0.3713\le d\le0.3735,\qquad p+3r\le0.4999,\\
\max(6v,\ 6s-8v)\le2p-d-8G_0-0.0026.
\end{gathered}
$$
例如 $(0.24595,0.08465,0.02975,0.01315)$ 的和等于 $0.3735$；$(0.244,0.083,0.0307,0.014)$ 的和等于 $0.3717$，落在区域内部。所述两种偏差估计对该区中的所有模数仍然成立，取任意子集也可以。

在 §3.3 第二次 Cauchy 前写 $y_2=f z_2$，将 $f$ 与 $c,k,n,y_1$ 一同留在外层。设 $z_2$ 的尺度为 $T_0=N^t$，此处 $t$ 只指指数，§3.3 的展开除数改记为 $t_0$，$e=\log_N t_0$。另一份 $y_4=fz_4$，判退化的整数改为 $Z=h_1z_4-h_2z_2$。第二次平方的外层计数上界成为 $O(J^2Y^2/T_0)$，内和归一化为 $1/T_0$。故 $Z=0$ 项相对费用为 $N^{\eta+o(1)}H_{t_0}/T_0$。

$Z\ne0$ 时，用周期 $A=\operatorname{lcm}(y_2,y_4)\ll Y T_0$ 做一次差分，即可去掉整个第二列。$Q=cy_1$ 上的系数仍由 $Z$ 判定，因为 $f$ 是模 $Q$ 的单位。完成并平均移位及 $c,y_1$ 后，§3.4 的方括号变成

$$
(Y T_0/J)^{1/2}+(Q^{-1/2}+\sqrt Q/J)^{1/2} .
$$

记 $E=2d-x-e-b$。该方法需要
$$
x-a,\ E-t\le-0.0001,\qquad 2E+0.0005\le
\min((a-(d-x)-t)/2,\ (d-e)/4,\ (2a-d+e)/4).
$$

从 $a=0.2461$ 起，按 $p+v,\ p+s,\ p+s+v,\ p+r$ 各加 $0.0001$ 作四个分界点。区间端点两侧任选其一。

| 从短到长 | $x$ | 变化部分 $t$ 或双完成参数 | 估计 |
|---|---|---|---|
| 1 | $p$ | $s$ | 一次差分 |
| 2 | $p+v$ | $s$ | 一次差分 |
| 3 | $p+s$ | $r$ | 一次差分 |
| 4 | $p+s+v$ | $(0,r)$ | 共享一列 |
| 5 | $p+r$ | $(s+v,s+v)$ | 四标签 |

这里所有因子均由真实素数分配。§4 只需使用较宽的 $d$ 范围，低频代价指数 $\le-0.005$，高频三项余量分别至少 $0.003,0.004,0.007$。真因子指数至多 $0.3615$，仍适用 §5。[MovingFour](../lean/ShortIntervalChenAsterMovingFour.lean) 已验证 five-way 分组 four_cover、例子 four_sample、筛条件 four_actual 及 small_band_four、large_band_four 的全部数值余量。

以上各段采用足够小的 $\eta,\epsilon$，例如分别 $10^{-7},10^{-7}$。$P=X/t_0$ 若为常数量级按常数计，所有 $t_0$ 的调和权代价为 $N^{o(1)}$。
