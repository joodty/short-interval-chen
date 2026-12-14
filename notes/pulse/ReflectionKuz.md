# 反射侧的带符号估计与共振 Kuznetsov 变换

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026-12-14，独立审查稿。本文把[单变量完成稿](Reflection.md)中第二次平方后的 $c$ 也保留下来，对**可分离的模数权**作逐目标估计。结论只在下面列明的参数区成立。未证明全题的逐目标下界。所有 $N^{o(1)}$ 约数损失都可与任意小的固定正幂合并。下文 $w(t)=\log_N t$，量级常数造成的 $O(1/\log N)$ 视作小误差。

## 1　结论与谱输入

沿用单变量稿 §1 的 $\mu=1$ 反射记号。$N$ 为偶整数，$H=N^h,\ h\ge .817,\ H\ll N$。取
$$
 \zeta=1-h,\quad \alpha=w(U)\le1/2,\quad
 a=\alpha-\zeta,\quad b=1-\alpha-\zeta,\quad
 X\asymp N,\quad 0<X\le N,\quad N-X\ll H^2/N^{.817}.
$$
于是 $a\le b,\ a+b+2\zeta=1$。实际 $X=N-L$ 满足此式。取算术权、乘积窗、模数分解 $q=X_0Y_0,\ X_0\asymp N^x,\ Y_0\asymp Y=N^y$ 如[单变量稿 (P2)](Reflection.md)。只对奇平方自由且与 $N$ 互素、$(X_0,Y_0)=1$ 的项求和。模数权要求为 $\lambda_1(X_0)\lambda_2(Y_0)$，模至多 $N^{o(1)}$。可对至多 $N^{o(1)}$ 个这样的和再用三角不等式。允许另保留互素条件，其他选择须由分离的支集或权重体现。真实筛进入这一形式的方法见[模数分离稿](ArithmeticSplit.md)。

对 $Y_0$ 在平方的两份中可各选一因子，指数 $t_i\in[0,y]$，选法可不同，但不能依赖 $c$ 或算术变量。各由 $Y_0$ 与固定标签单独决定，按尺度分层。写
$$
 E_0=x+2y-b,\quad t=t_1+t_2,\quad Q_0=2y+t,\quad K=.183 .
$$
假设以下严格不等式有固定正余量，
$$
 \begin{aligned}
 &x<a,\quad y>0,\quad E_0<t,\\
 &\mathcal F(Q_0,b-a):=Q_0-\tfrac12+
 \tfrac12\max(K,\tfrac12-Q_0)
 +\tfrac14\max(K,Q_0-2(b-a))
 +\tfrac14\max(K,Q_0)<0 .
 \end{aligned} \tag{K1}
$$
在下述三矩界下，(P2) 给定的 $S$ 满足 $S\ll H N^{-\rho}$，其中 $\rho>0$ 有效地依赖于余量。此处不能把模数上的带符号和换成绝对和。

所用的谱输入取如下形式。令 $\mathfrak q=r_0s_0,\ (r_0,s_0)=1,\ (N,\mathfrak q)=1$，尖点为 $\infty$ 与 $1/s_0$。按 [Pascadi 的命题 3.5](https://doi.org/10.1017/fmp.2026.10025) 的谱项归一化，$\rho_{\mathfrak a,f}$ 表示包含各自标准谱权的 Fourier 系数。对两端任意有界权 $a_m,b_n$，$m\asymp Z_*,n\asymp L_*$，双线性谱和逐谱项取绝对值，所需界为
$$
 \begin{aligned}
 &\sum_{|t_f|\le T}^{\rm spec}
 \left|\sum_m a_m\rho_{\infty,f}(Nm)\right|
 \left|\sum_n b_n\rho_{1/s_0,f}(\pm n)\right|\\
 &\quad\ll N^{o(1)}\sqrt{Z_*L_*}\,
 (T^2+\sqrt N/\mathfrak q)^{1/2}
 (T^2+Z_*^2/\mathfrak q)^{1/4}
 (T^2+L_*^2/\mathfrak q)^{1/4}. \tag{K2}
 \end{aligned}
$$
$T\ge1$，包括旧型、例外谱、Eisenstein 连续项及适用的全纯项，全纯按权 $k\le T$ 截取。正负号或共轭按公式取。所有参数有固定多项式上界。三矩的推导与归一化见[谱矩稿](Spectrum.md)。下文只在 (K2) 明示的范围内使用这个输入。

## 2　第一次平方后保留什么

向内平滑，展开 $X_0=t_0 c$，固定 $t_0$，取
$$
 p_0=x-w(t_0),\qquad P=N^{p_0},\qquad J=N^a,\qquad
 M'=N^b,\qquad G=N^\eta .
$$
此处 $p_0$ 表示实指数，不是素数。跟随[单变量稿 §2](Reflection.md)在 $(c,m)$ 上第一次 Cauchy，消去 $\lambda_1(t_0c)$ 和长边算术权。对角与大公因子相对费用 $N^{o(1)}(P/J+G^{-1})$ 在变换前单独加入。剩下 $n'=n+ck,\ 0<|k|\ll J/P$。设两份整数 $Y_0$ 为 $y_1,y_2$，$g=(y_1,y_2)<G$。沿 $m$ 的 Poisson 周期 $q'=cy_1y_2/g$，保留
$$
 0<|j|\ll GH_0,\qquad H_0=PY^2/M'=N^E,\qquad
 E=p_0+2y-b,\qquad (j,y_1y_2/g^2)=1 .
$$
归一化前因子为 $1/(UJY^2)$，另有 $PY^2/q'\ll G$ 可留在平滑权中。完整连续权含实相位 $e_{\mathbb R}(-jX/(q'n))$，余下幅度 $B_j(n/U)$ 见单变量稿 §2 的显式积分。

### 2.1　交叉的共同素数

固定 $g$，把 $y_1/g$ 的素数标红、$y_2/g$ 的素数标蓝。在独立均匀染色下分别乘 $2^{\omega(y_i/g)}$ 和颜色指示，再取期望，精确给出两份剥去 $g$ 后互素的指示。见[模数分离稿式 (6)](ArithmeticSplit.md)。先对期望用三角不等式，在固定染色下继续。于是第二次展开后第一与第三份同色，第二与第四份同色，异色始终互素。颜色代价 $N^{o(1)}$。这是同极点合并的前提。

### 2.2　中心化常数与 $g$ 上的完整变换

在 $p\mid y_i/g$ 的局部变换中，保留 $1_{p\nmid n_i}$，其中 $n_1=n,n_2=n'$。把括号中的逆元相位和 $1/(p-1)$ 展开。选常数的素数之积记 $d_i\mid y_i/g$，这给出 $1/\varphi(d_1d_2)$。其余位置保留原来的逆元相位。**频率互素条件在展开后仍须保留。**

对 $p\mid g$，两份因子强制 $p\nmid nn'$。写 $a_p=j\overline{q'/p}\bmod p$。局部完整变换除去这个掩码后正好是
$$
 \left(1_{p\mid k}-\frac1{p-1}\right)e_p(a_p N\bar n)
 -\frac1{p-1} e_p(a_p N\overline{n'})
 +\frac{p1_{p\mid j}-1}{(p-1)^2}. \tag{K3}
$$
因为 $(p,c)=1$，两个指定的 $m$ 剩余类相同恰当 $p\mid k$。末项是单位上的 Ramanujan 和。按选用常数、第一、第二极点把 $g=g_0g_1g_2$ 分开。在 $p\mid g_1g_2$ 处保留所选极点的单位掩码，其余重复的单位掩码可并入平方外的算术权。$g$ 的拆解只有 $N^{o(1)}$ 种，(K3) 的系数有界，固定 $k$ 后只可能随 $j$ 而变，均不依赖 $c$。

### 2.3　固定因子与变动因子

令 $D=g_0d_1d_2,\ \gamma=w(D)$。固定 $g,d_1,d_2$ 及各自拆解后，写
$$
 y_i=g d_i f_i z_i\quad (i=1,2).
$$
$z_i$ 为原选因子去掉 $g d_i$ 的素因子后的部分。令 $z_1z_2\asymp V=N^{t'}$，则 $t-\gamma-O(\eta)\le t'\le t$。这些选择按 dyadic 尺度分开。$f_1 f_2\asymp N^{2y-\gamma-t'+O(\eta)}$。设 $R_i=g_i f_i$。原周期正是
$$
q'=cD R_1R_2 z_1z_2 .
$$
除去 $D$ 上的极点后，$p\mid cR_1 z_1$ 的主相局部为 $1_{p\nmid n}e_p(jN\overline{q'/p}\bar n)$，$p\mid R_2 z_2$ 的极点为 $n'$。其余单位掩码只涉及 $g,d_i,n,n'$，可留在第二次 Cauchy 外。特别注意 $D$ 仍保留在逆元系数和实相位的分母中。

## 3　第二次平方与释放 $c$

现在固定 $g,d_i$ 及其拆解、染色与 dyadic 层。第二次 Cauchy 的外变量为 $(c,k,n,f_1,f_2)$，外层项数
$$
\ll UJ N^{2y-\gamma-t'+O(\eta)} .
$$
去掉 $\beta_n\overline{\beta_{n'}}$ 和 §2.3 中可外提的掩码。把非负平方和乘 $c/P,n/U,n'/U$ 的固定光滑上包。对 $c$ 可延至全体正整数，仍在内平方中保留 $(c,D R_1R_2z_1z_2)=1$。这里要明确延拓的定义。

在原来平方自由且 $(c,N)=1$ 的支集上，$c$ 的全部局部相位乘积等于
$$
1_{(c,n)=1} e_c(jN\overline{D R_1R_2z_1z_2}\bar n).
$$
把这个右式作为其余 $c$ 的定义。$c=1$ 时按恒等于 1 解释。其他局部因子仍按 §2.3 的定义。先作这一延拓，再展开非负平方。没有在新增的 $c$ 上反推 $n'=n+ck$，也没有把原来有符号的 $c$ 和直接延长。若内层另含任意 $c$ 依赖的筛系数，这一步不能产生所需光滑权。

平方展开后取 $y_3=g d_1 f_1 z_3,\ y_4=g d_2 f_2 z_4$。令
$$
 v=z_1z_2,\quad w=z_3z_4,\quad
 \Delta=(v,w),\quad u=w_N(\Delta)=\log_N\Delta,\quad
 B_1=R_1[z_1,z_3],\quad B_2=R_2[z_2,z_4],\quad B=B_1B_2 ,
$$
其中 $[l_1,l_2]$ 表示最小公倍数。局部符号 $w$ 在本节作为整数使用。由染色与因子分解，$(B_1,B_2)=(D,B)=1$ 且
$$
 B=R_1R_2\,vw/\Delta,\qquad
 Q=2y+t'-u,\qquad B=N^{Q-\gamma+O(\eta)} .
$$
令
$$ Z=(j_1w-j_2v)/\Delta,\qquad
 Z_{\max}=N^{Q+p_0-b},\qquad L_{\max}=N^{Q+p_0-a-\gamma}. \tag{K4} $$
有 $|Z|\ll N^{O(\eta)}Z_{\max}$。固定 $Z$ 后，$w/\Delta,v/\Delta$ 互素，所以频率对数至多
$$ N^{O(\eta)}(1+H_0\Delta/V)\ll N^{\omega+O(\eta)},\qquad
 \omega=\max(0,E-t'+u)\le\gamma+u+O(\eta). \tag{K5} $$
$Z=0$ 时利用 $(j_1,v)=(j_2,w)=1$ 更强地得到 $v=w,\ j_1=j_2$。

取 $A_0\equiv0\bmod B_1,\ A_0\equiv1\bmod B_2$，写 $n''=n+ck A_0$。对所有剩余逆元相位，$n''$ 同时实现 $n\bmod c B_1$ 与 $n'\bmod B_2$。故两份相位相乘（第二份共轭）恰为
$$
 1_{(n'',cB)=1} e_{cB}(N\bar D Z\,\overline{n''}) .
$$
这也可由 $[v,w]/v=w/\Delta,\ [v,w]/w=v/\Delta$ 直接核对。实相位为 $e_{\mathbb R}(-X Z/(cBDn))$。以上身份在同色素数重合时仍成立，不要求 $(v,w)=1$。

沿 $n$ 作 Poisson，除以 $U$，得到
$$
 \sum_{\ell\in\mathbb Z}
 \frac{S(N\bar D Z,\ell;cB)}{cB}
 e_B(-\ell k A_0)
 \int b(s,c/P)
 e_{\mathbb R}\left(-\frac{XZ/(DU s)+\ell U s}{cB}\right)\,ds . \tag{K6}
$$
$S(m,l;q)=\sum_{r\bmod q}^{*}e_q(m\bar r+lr)$。$b$ 是前面两份 $B_j$ 和各光滑上包、$PY^2/q_i'$ 等的积，$s=n/U$ 与 $c/P$ 落在固定紧正区间。只对这两个变量求固定阶导数时损失 $N^{O_i(\eta+\epsilon)}$。因 $|ck|\ll J,\ |j_i|M'/q_i'\ll G^2$，这从原 $B_j$ 积分逐项求导即可。其余算术权只依赖已固定标签与 $j_1,j_2$，不依赖 $c,\ell$。移位的 Fourier 因子 $e_B(-\ell k A_0)$ 仅依赖 $\ell$ 与固定标签。

## 4　计数、零频和广义 Kloosterman 和

以下把指数中的 $O(\eta+\epsilon)+o(1)$ 暂时省略。设 $F_*=N^{2y-\gamma-t'}$。对固定的 $g,d_i$，第二次平方后，(K6) 前因子为
$$
 \frac{F_*}{JY^4\varphi(d_1d_2)^2}.
$$
这里 $U$ 已在 (K6) 的归一化中抵消。对固定 $\gamma$ 层，各 $d_i$ 先用三角不等式后再平方，因此至多再花 $N^{2\gamma}$，恰可抵消 $\varphi(d_1d_2)^{-2}$，$g<G$ 的影响可略。固定 $u$ 层，$k$ 有 $O(J/P)$ 种，$(f_1,f_2)$ 有 $O(F_*)$ 种，$(v,w)$ 的选择至多 $N^{o(1)}V^2/N^u$，每种分解仅有约数个。这里用 $\sum_{\Delta\asymp N^u}(V/\Delta)^2\ll V^2/N^u$。故只要对固定标签估计 (K6) 连同 $c,j_1,j_2$ 的和，再乘
$$
 \frac{F_*^2 V^2}{P Y^4 N^u}=N^{-p_0-2\gamma-u}. \tag{K7}
$$

**$Z=0$。** 用归一化 $n$ 和的平凡界。此时 $u=t'$，频率有 $O(GH_0)$ 种，$c$ 有 $O(P)$ 种，故代价指数
$$
E-2\gamma-t'\le E_0-t+O(\eta)<0 .
$$

**$Z\ne0,\ell=0$。** Ramanujan 和的绝对值至多 $(c,NZ)(B,Z)$，因 $(N,B)=1$。固定非零 $Z$ 后，$\sum_{c\asymp P}(c,NZ)\ll PN^{o(1)}$。用 $(B,Z)\le |Z|$ 和 (K4) 给出 $(B,Z)/B\ll N^{p_0-b+\gamma+O(\eta)}$。频率对总数至多 $N^{O(\eta)}H_0^2$，故 (K7) 后代价指数
$$
2E-b-\gamma-u<0 .
$$
确实，$E\le E_0<t\le2y$，故 $2E<Q_0$。而 (K1) 蕴含 $Q_0<.5-K=.317\le b$。

**$Z\ell\ne0$。** 剩下的 $c$ 和具有 $(c,DB)=1$。用 $\sum_{s_1\mid(c,B)}\mu_{\rm Mob}(s_1)$ 消去 $(c,B)=1$，写 $c=s_1c_1$，仅需 $(c_1,D)=1$。对每个 $s_1\mid B$，设
$$
r_0=D,\qquad s_0=B s_1,\qquad \mathfrak q=D B s_1 .
$$
则 $(r_0,s_0)=1,\ (N,\mathfrak q)=1,\ \mathfrak q\gg N^{Q-O(\eta)}$，不需要 $\mathfrak q$ 平方自由。按 [Pascadi 引理 3.2、命题 3.5](https://doi.org/10.1017/fmp.2026.10025)，
$$
 \frac{S(N\bar D Z,\ell;cB)}{cB}
 =\sqrt D\,
 \frac{S_{\infty,1/s_0}(N Z,\ell;c_1s_0\sqrt D)}
      {c_1s_0\sqrt D} . \tag{K8}
$$
**必须支付 $\sqrt D$。** 若 $Z<0$，同时反转两参数的符号即可。模数集恰为所需的 $(c_1,D)=1$，Kuznetsov 变量为
$$
z=\frac{4\pi\sqrt{N|Z\ell|}}{cB\sqrt D}.
$$

## 5　平滑权与共振谱范围

取非零 dyadic 层 $|Z|\asymp Z_*,\ |\ell|\asymp L_*$。置
$$
 A=\frac{X Z_*}{DU P B},\qquad C=\frac{L_* U}{PB},\qquad
 R=\frac{4\pi\sqrt{N Z_* L_*}}{P B\sqrt D},\qquad
 \beta=\sqrt{X/N}.
$$
有 $R\asymp\sqrt{AC}$，且
$$
 A=N^{\zeta+O(\eta)}Z_*/Z_{\max},\qquad
 C=N^{\zeta+O(\eta)}L_*/L_{\max},\qquad
 R=N^{\zeta+O(\eta)}
    \sqrt{\frac{Z_*L_*}{Z_{\max}L_{\max}}}. \tag{K9}
$$
$A\ll N^{\zeta+O(\eta)}$。在 (K6) 的紧正支撑上，若 $\max(A,C)>N^{C_1\eta}$ 且 $A,C$ 不可比（比例常数由支撑确定），或两符号相异且最大值超过此阈值，积分相位的一阶导数绝对值 $\gg\max(A,C)$。反复分部积分可把这些项总计压至任意小的负幂，$C_1$ 取充分大，$\epsilon\ll\eta$。这也控制了无穷 $\ell$ 尾，故只余 $L_*\ll N^{O(\eta)}L_{\max}$。特别地，$\ell$ 太小而 $A$ 大时不能把非驻相的权仅用平凡界处理。

### 5.1　可分离的测试函数

大参数情形只余同号 $A\asymp C$。令
$$
 s_0'=\sqrt{X|Z|/(D|\ell|U^2)},\qquad s=s_0'\exp(v).
$$
因 $s_0'\asymp1$，$v$ 位于固定紧区间。式 (K6) 的振荡因子化为
$$
\exp(\pm i\beta z)\exp(\pm i\beta z(\cosh v-1)).
$$
第一项留给 Bessel 变换。把 $c/P$ 通过 $z/R,\ |Z|/Z_*,\ |\ell|/L_*$ 代回，改用这三个归一化变量。剩余积分及其任意固定阶导数至多
$$
N^{O_i(\eta+\epsilon)} R^{-1/2}.
$$
具体地，$\cosh v-1=2\sinh^2(v/2)$。令 $u'=2\sinh(v/2)$，相位二次化。每次对 $z/R$ 求导至多带来一因子 $R(u')^2$。在 $|u'|\ll R^{-1/2}$ 内直接估计，在 $|u'|\asymp 2^j R^{-1/2}$ 上以二次相位分部积分超过导数次数加二次，所得界可对 $j$ 求和。该论证也覆盖临界点在支撑外的情况。其余两个变量只作用于幅度，不作用于提出的实相位。

若 $\max(A,C)\le N^{C_1\eta}$，直接对 (K6) 的积分求导即可，损失 $N^{O_i(\eta+\epsilon)}$，不必提出振荡因子。两种情形都可在归一化的 $|\ell|/L_*$ 上作光滑截止后 Fourier 展开。余下系数可依赖具体 $Z,j_1,j_2$。再对 $z/R$ 的光滑紧支撑幅度作 Fourier 展开，保留固定光滑上包 $\Psi(z/R)$，从而得到如下分离。

* 频率对给出只依赖 $|Z|$ 的系数，按 (K5) 聚合后损失至多 $N^{\omega+O(\eta+\epsilon)}$。染色和频率互素限制都可保留。
* $\ell$ 的系数包括 $e_B(-\ell k A_0)$，模至多 1。
* 大参数时测试函数为 $\Psi(z/R)\exp(\pm i\beta z)$ 乘归一化 Fourier 模式，外有 $R^{-1/2}$。小参数时测试函数无此振荡和外因子。

这里可取任意固定阶数的 Fourier 衰减。每个模式的固定阶导数损失仅是模式序号的固定次幂，被更高阶的系数衰减支付。不需要 $j_1,j_2$ 按 $Z$ 光滑变化。

### 5.2　振荡 Bessel 权的估计

大参数时 $R\ge1$。对测试函数 $\phi(z)=\Psi(z/R)\exp(\pm i\beta z)$，其中 $\Psi$ 支于固定紧正区间，任意固定 $j$，所需同号 Bessel 变换均满足
$$
 \ll_j R^{-1/2}\left(1+\frac{|t_f|}{\sqrt R+R\sqrt{1-\beta}}\right)^{-j}. \tag{K10}
$$
常数只用 $\Psi$ 的有限个导数，全纯 $t_f$ 由 $k-1$ 替代。对于离散例外谱，括号可按常数处理。下面给出细节以避免对快速振荡的权套用缓变权估计。

由 [DLMF 10.9.2](https://dlmf.nist.gov/10.9#E2)，全纯 $J_{k-1}$ 核是角变量的 Fourier 系数。先在 $z$ 上积分后，角变量 $u$ 的幅度为某个 Schwartz 函数 $W$ 作用于 $R(\cos u\pm\beta)$。对任意 $B_0>2$，
$$
 \int_0^{2\pi}(1+R|\cos u\pm\beta|)^{-B_0}\,du\ll R^{-1/2}.
$$
这是因为 $|\cos u-v|\le s$ 的测度一致为 $O(\sqrt s)$。每次一阶相位求导带来
$$
 R|\sin u|\ll R\sqrt{1-\beta}
 +\sqrt R\sqrt{1+R|\cos u\pm\beta|}.
$$
更高阶相位导数至多 $R$，可用 $\sqrt R$ 的对应次幂支付。对角变量分部积分即得 (K10)。

对于同号 Maass 核，按 [DLMF 10.32.9](https://dlmf.nist.gov/10.32#E9) 与 [10.27.4](https://dlmf.nist.gov/10.27#E4) 对 $K_{2it}(\pm iz)$ 相加可得
$$
 \frac{\pi i}{\sinh(\pi t)}(J_{2it}(z)-J_{-2it}(z))
 =4\int_0^\infty\cos(z\cosh u)\cos(2tu)\,du .
$$
该式在乘光滑紧支撑权后使用。可先取 $(\delta\pm i)z$ 作 $K$ 函数自变量，$\delta>0$，积分后令 $\delta\downarrow0$。对 $z$ 分部积分给出关于 $\cosh u$ 的任意幂衰减，且对 $\delta$ 一致。因此 $t=0$ 的极限和 $|\Im t|\le1/2$ 的情形均合法。先积 $z$ 后所得幅度为 $W(R(\cosh u\pm\beta))$。由 $\cosh u-\beta\ge u^2/2$，其 $L^1$ 范数为 $O(R^{-1/2})$。$|u|\le1$ 时同样用 $\sinh u=O(|u|)$，$|u|>1$ 时利用 Schwartz 衰减。$j$ 阶导数的 $L^1$ 范数至多 $O_j(R^{j/2-1/2})$。例外谱的额外 $e^{|u|}$ 也被尾部衰减吸收。对偶延拓作 Fourier 分部积分给出 (K10)。

回到实际参数，
$$
 R\ll N^{\zeta+O(\eta)},\qquad
 R^2(1-\beta)\ll N^{2\zeta+O(\eta)}(N-X)/N\ll N^{.183+O(\eta)} .
$$
故 (K10) 只需谱尺度 $T^2=N^{K+O(\eta)}$。对更高谱段按 dyadic 分层，取 (K10) 的 $j$ 大于 (K2) 的多项式增长次数即可求和。乘上 §5.1 的 $R^{-1/2}$，总变换代价为 $O(N^{O(\eta+\epsilon)}R^{-1})$。

小参数时 $R\ll N^{C_1\eta}$。对两种符号使用 [Pascadi 引理 3.4 式 (3.19)–(3.21)](https://doi.org/10.1017/fmp.2026.10025)。例外谱至多损 $R^{-1}$（$R<1$ 时），小实谱的 $1+|\log R|$ 可吸收，高实谱或全纯权的 $|t_f|^{-5/2}+R|t_f|^{-3}$ 经 (K2) 的二次增长后仍可求和。因此两种参数范围都可取代价 $N^{O(\eta+\epsilon)}R^{-1}$ 与谱尺度 $T^2=N^{K+O(\eta)}$。若追踪任意高谱尾，也可对 Bessel 方程分部积分，因测试函数紧支撑、$R$ 至多 $N^{O(\eta)}$，每次付 $N^{O(\eta)}$ 并省 $|t_f|^2$。这允许先截至固定多项式谱范围。

## 6　从谱矩到指数

由 (K9)，§5 给出的 $R^{-1}$ 与谱矩中的 $\sqrt{Z_*L_*}$ 相乘，恰好等于
$$
N^{-\zeta+O(\eta)}\sqrt{Z_{\max}L_{\max}} . \tag{K11}
$$
这一步同时支付实相位接近零的频率、小测试变量与例外谱的损失。代入 (K2)，因 $\mathfrak q\gg N^{Q-O(\eta)}$，两个四次矩的长度指数至多
$$ 2w(Z_{\max})-Q\le Q-2(b-a),\qquad
   2w(L_{\max})-Q\le Q . $$
把 (K5)、(K7)、(K8)、(K11) 与 (K2) 合并，谱矩三个最大值以外的指数为
$$
 \begin{aligned}
 &-p_0-2\gamma-u+\gamma/2+\omega-\zeta
   +(2Q+2p_0-b-a-\gamma)/2\\
 &\hspace{20mm}=Q-\tfrac12-2\gamma-u+\omega .
 \end{aligned}
$$
这里 $a+b+2\zeta=1$。由于 $\omega\le\gamma+u+O(\eta)$，总指数至多 $\mathcal F(Q,b-a)+O(\eta+\epsilon)+o(1)$。对 $Q$ 而言，$\mathcal F$ 递增，因第一项斜率为 1，唯一可能下降的最大值贡献斜率至多 $1/2$。又 $Q\le Q_0$，由 (K1) 省固定幂。先取 $\eta$ 充分小，再取 $0<\epsilon\ll\eta$，第二次平方费用开根后，加上之前的对角和大公因子界，再开根并汇总 $t_0$ 即得 §1 的结论。

## 7　稀疏频率与较强的混合二矩

以下改用[谱矩稿 (S7)](Spectrum.md)。其左侧如 (K2)，右侧可换为
$$
 N^{o(1)}\|a\|_2\sqrt{L_*}\,
 (T^2+\sqrt N/\mathfrak q)^{1/2}
 (T^2+Z_*L_*/\mathfrak q)^{1/2}. \tag{K12}
$$
这里 $b_\ell$ 仍有界。第一端允许任意数列。这个次序很重要，$Z$ 的系数来自频率对，$\ell$ 的系数不一定稀疏。

**加强的充分条件。** (K1) 的第二行可放宽成
$$
 \boxed{\;
 \mathcal G=Q_0-\tfrac12-\frac{t-E_0}{2}
 +\tfrac12\max(K,\tfrac12-Q_0)
 +\tfrac12\max(K,Q_0-(b-a))<0 .
 \;} \tag{K13}
$$
其余假设不变。两次全取时 $Q_0=4y$，$t-E_0=b-x$。新条件至少覆盖 (K1)，因为 $t>E_0$ 且最大值函数为凸函数。零频论证仍成立，具体地 (K13) 强迫
$$
 2E\le2E_0<2y+(t+E_0)/2<.317\le b.
$$

为得到 (K13)，需要在所有非零 $Z$ 层同时兑现稀疏性。设 $m(Z)$ 为给定 $v,w$ 时产生 $Z$ 的频率对数。由 (K5)，对 (K6) 变量分离后任一模式的系数（其模式衰减已提取）有
$$
 \sum_{|Z|\asymp Z_*}|a_Z|^2
 \ll N^{\omega+O(\eta+\epsilon)}
      \sum_{|Z|\asymp Z_*}m(Z).
$$
固定 $\Delta$，记 $v'=v/\Delta,\ w'=w/\Delta$。先选非零整数 $j_1w'$，其绝对值至多 $N^{O(\eta)}H_0 V/\Delta$。再选 $j_2v'$，须有 $0<|j_1w'-j_2v'|\ll Z_*$，故最多 $O(Z_*)$ 个整数选择。两个乘积各只有约数个分解。于是
$$
 \sum_{v',w'}\sum_{|Z|\asymp Z_*}m(Z)
 \ll N^{O(\eta)+o(1)}\frac{H_0 V}{\Delta} Z_*
 \ll N^{O(\eta)+o(1)}(V/\Delta)^2
       H_0^2\,\frac{Z_*}{Z_{\max}} .
$$
每个 $v,w$ 的因子分解、以及 $s_1\mid B$ 的选择数均可由约数界吸收。这是放大非负上界后的计数，不要求所有标签可用。再对 $(v',w')$ 作 Cauchy，按 (K7) 中的全计数 $(V/\Delta)^2$ 归一化，则可用
$$ \|a\|_2\ \text{的平均费用}\ \ll
 N^{\omega/2+O(\eta+\epsilon)+o(1)}
 H_0\sqrt{Z_*/Z_{\max}} . \tag{K14}
$$
按 $\Delta$ 的层汇总后仍成立。若直接用 $H_0$ 而漏掉 $\sqrt{Z_*/Z_{\max}}$，小实相位处 (K11) 的抵消将不再成立。

由 (K12) 和 (K14)，(K11) 的 $\sqrt{Z_{\max}}$ 改成 $H_0$，即另加指数 $(E-t'+u)/2$。重数损失改为 $\omega/2$。两端混合长度有
$$
 w(Z_{\max}L_{\max})-Q=Q+2p_0-a-b-\gamma\le Q-(b-a).
$$
故总代价指数至多
$$
 Q-\tfrac12-2\gamma-u+\frac{\omega+E-t'+u}{2}
 +\tfrac12\max(K,\tfrac12-Q)
 +\tfrac12\max(K,Q-(b-a)).
$$
与 (K13) 比较，记 $\delta_Q=Q_0-Q=t-t'+u\ge0$。其中第一个最大值比 (K13) 最多增加 $\delta_Q/2$（含系数），第二个不会增加。其余差额至多 $-\delta_Q/2-2\gamma-u+\omega/2$。故总差至多 $-2\gamma-u+\omega/2\le O(\eta)$，得证。

## 8　算例与限制

取 $h=.817,\alpha=.5$，即 $a=b=.317$，预留 $\delta=.00004$，若 $x\le a-\delta,\ y\le .3757-a+\delta=.05874$，取 $t=2y$。此时 (K1) 在最坏 $Q_0=.23496$ 的费用指数为 $-.01504$，(K13) 至多 $-.01506$。因此在这一类支集可跨过[单变量稿](Reflection.md)中尚欠的 $.1022$。这些数字是相对第二次平方的费用，不能当作整个素数下界的节省，也未包含两次 Cauchy 开根。

更一般地，固定 $Y_s=D_{\rm sieve}-a+\delta$，若筛权确保 $y\le Y_s$，则全取 $t=2y$ 时 (K13) 足以由
$$
 4Y_s-\tfrac12-\frac{b-a+\delta}{2}
 +\tfrac12\max(.183,\tfrac12-4Y_s)
 +\tfrac12\max(.183,4Y_s-(b-a))<0
$$
推出。若只取一份或部分因子，需分别检查 $t>E_0$ 和 (K13)。真实筛权可选因子的大小有离散约束，不能默认 $t$ 任意逼近 $E_0$。更不均衡的算术盒通常仍需其他支路。本稿不给出全局筛常数的结论，也不涵盖任意模数相位的绝对和。

## 9　复核范围

[标量 Lean 文件](../../lean/ShortIntervalChenPulseReflectionKuz.lean)核对 (K13) 中的共享因子、缺失因子、零频与非零频指数，另检验 $.817$ 均衡算例。解析部分须独立审读。[有限模数脚本](../../certificates/pulse/Chen-20261214-PulseReflectionAudit.py)执行 7668 组 (K3) 检查与 220 组平移提升检查，其中 130 组的 $c$ 与 $B$ 不互素，使用[整体延拓稿 (L1)](Lift.md)。[第二谱端变换稿](ReflectionDual.md)给出保留加性相位的进一步估计。

[局部变换的 Lean 证明](../../lean/ShortIntervalChenPulseReflectionLocal.lean)调用前稿的中心化掩码，定理 shared 在素数域单位群上给出 (K3)，包括加性特征为平凡特征时的 Ramanujan 项。[平移提升的 Lean 证明](../../lean/ShortIntervalChenPulseReflectionLift.lean)中的 simultaneous 和 difference 分别证明两份可逆性条件的合并以及共同分母上的相位差整除式。不要求 $c$ 与其余模数互素。该文件以整数整除和逆元见证为语言，未形式化整个 Poisson 过程。
