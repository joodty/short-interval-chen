# 秩三 Kloosterman 核、三次平移与三坐标剪切

审查范围为[旧稿](../../PROGRESS-2026-12-14.zh.md)式 (1) 的有限域部分、式 (4)、式 (5) 与坏频率分账。这里给出可单独使用的局部引理。应用时须先核实周期和连续权。本篇未处理前两次 Cauchy 的推导、实对角估计或全素数分解。

**结果。** 对下列局部核，式 (4) 与三次平移的五项上界成立。双零扭曲不能直接套用式 (4)。第二个线性系数为零而第一个非零时，单独做绝对和即可。FKM 允许某个分式的零点与另一个分式的极点相同。第 6 节另证新方案所需的四项相关和 (L6) 与平方平均 (L7)。

## 1. 参数与所有局部情形

以 $a$ 表示所有模数共用的一个整数，允许它依赖于 $X$，无需大小限制。下文的 $a$ 替换旧稿局部相位中的 $N$，与旧稿终端因子 $a$ 无关。取平方自由 $M=cM_0b$，$(a\gamma,M)=1$，$h_0>0$，互素非零整数 $v,v'$。保留 $j$ 的一条进程，写

$$
G=G_*+\gamma j,\qquad k=vG-v'F,\qquad C'=\gamma d_0\ell .
$$

其中 $F,G_*$ 固定。对 $p\mid M_0b$，按 $p\mid M_0$ 或 $p\mid b$ 取 $C=0$ 或 $C'$，并在 $\mathbf F_p$ 上定义

$$
\begin{aligned}
f&=F+C,\quad g=G+C,\quad \kappa=vg-v'f=k+C(v-v'),\\
X_1&=vu+fD,\qquad X_2=v'u+gD,\\
(\theta,A_p,B_p)&=(ah_0,A,B)\overline{M/p},\qquad z=\theta\kappa .
\end{aligned}
$$

这里 $D$ 表示旧稿 $D'$。考虑归一和

$$
K_p(j)=\frac1p\sum_{u,D\in\mathbf F_p,\ D X_1 X_2\ne0}
 e_p\!\left(\frac{z}{X_1X_2}+A_pu+B_pD\right),\qquad e_p(x)=e^{2\pi i x/p}.
$$

从原比率相位得到这个核的恒等式为 $vX_2-v'X_1=\kappa D$。在 $p\mid c$ 只要求原始局部被加项模长至多 1，且对 $u,D,j$ 周期均整除 $p$。双和除以 $p$ 后至多 $p$。

### 满秩情形

当 $\kappa\ne0$，加回 $D=0$ 的贡献

$$
R=
\begin{cases}
p^{-1}\displaystyle\sum_{u\ne0}e_p\!\left(\dfrac{z}{vv'u^2}+A_pu\right),&vv'\ne0,\\
0,&vv'=0 .
\end{cases}
$$

若 $vv'=0$，在这条线上至少一个 $X_i$ 恒零。换到 $X_1,X_2$ 后，两个线性系数为

$$
\alpha_1=\frac{A_pg-v'B_p}{\kappa},\qquad
\alpha_2=\frac{vB_p-fA_p}{\kappa}.
$$

记 $r(t)=p1_{t=0}-1$，$\operatorname{Kl}_{3,p}(t)=p^{-1}\sum_{x,y\ne0}e_p(x+y+t/(xy))$。则

$$
K_p+R=
\begin{cases}
r(\alpha_1)r(\alpha_2)/p,&z=0,\\
-(p-1)/p,&z\ne0,\ (\alpha_1,\alpha_2)=(0,0),\\
\operatorname{Kl}_{3,p}(z\alpha_1\alpha_2),&z\ne0,\ (\alpha_1,\alpha_2)\ne(0,0).
\end{cases}
\tag{L1}
$$

第一行分离为两个加法和。第二行中固定 $X_2$，逆元遍历使 $X_1$ 和等于 $-1$。第三行中若 $\alpha_2\ne0$，取 $x=z/(X_1X_2)$、$y=\alpha_2X_2$ 给出双射，余项 $\alpha_1X_1=z\alpha_1\alpha_2/(xy)$。即使 $\alpha_1=0$ 仍成立，且 $\operatorname{Kl}_{3,p}(0)=1/p$。若只有 $\alpha_1$ 非零则交换两坐标。

对 $p>3$，$|\operatorname{Kl}_{3,p}(t)|\le3$ 见 [Polymath8a §6.7，Remark 6.10](https://arxiv.org/pdf/1402.0811#page=69)。该文式 (6.10) 给定义，点态界在后面的注记。$t=0$ 时按两种写法都得 $1/p$。若 $zvv'\ne0$，对删线项使用 [Cochrane–Pinner 定理 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3)。取 $q=p,n=1$、乘法部分 $g=1$、加法相位 $A_pu+z/(vv'u^2)$。按该文 (1.5)–(1.7) 的记号，唯一有限极点为 0，阶 2，故 $L=3$，多项式部分次数参数为 0 或 1。条件 (1.12) 成立，特别是二阶极点排除了 Artin–Schreier 退化。因此 $|R|\le 3p^{-1/2}$。其他情形用 $|R|\le1$。

### 秩亏、坏素数与两种逐点界

$\kappa=0$ 时，如果 $p\mid vv'$，由 $(v,v')=1$ 知恰有一项为零。行列式条件使相应线性式恒零，因而 $K_p=0$。若 $vv'\ne0$，则 $X_2=(v'/v)X_1$，以 $X_1,D$ 作坐标得

$$
B_0=B_p-A_pf/v,\qquad K_p=p^{-1}r(A_p)r(B_0).
\tag{L2}
$$

综上，在 $p\mid M_0b$ 处，只有 $p\mid h_0\kappa$ 且 $p\mid A,B$ 才可能需要 $O(p)$ 的归一费用，其他均 $O(1)$。这包括 $p\mid h_0$ 而 $\kappa\ne0$ 时 (L1) 第一行。$p=2,3$ 的平凡界计入绝对常数。记 $E=(M,A,B)$，乘回 $M$，中国剩余定理给出未归一完整和的两个上界

$$
\ll C_0^{\omega(M)} M c\,h_0(M_0,k)(b,k+C'(v-v')),
\qquad
\ll C_0^{\omega(M)} M cE .
\tag{L3}
$$

前一个上界忽略了频率条件，后一个上界忽略了 $h_0\kappa$ 的条件。$C_0$ 是绝对常数。全程没有对 $a-m$ 用约数界。

## 2. 八个平移与任意加法扭曲

以下取 $p\mid M_0b$，$p\nmid 6vv'h_0E$。令 $s_1,s_2,s_3$ 是模 $p$ 非零的步长，$s_\epsilon=\sum_i\epsilon_i s_i$，$\mathcal C$ 表示复共轭。对任意 $\lambda\in\mathbf F_p$ 有

$$
\left|\sum_{j\bmod p} e_p(\lambda j)
  \prod_{\epsilon\in\{0,1\}^3}\mathcal C^{|\epsilon|}K_p(j+s_\epsilon)\right|
 \ll \sqrt p .
\tag{L4}
$$

若 $B_0=0$，则 $A_p\ne0$。在 $\kappa\ne0$ 处，(L1) 第三行只给 $1/p$，故 $|K_p|\le1/p+3/\sqrt p$。$\kappa$ 的斜率为 $v\gamma\ne0$，唯一的例外位置用 (L2) 直接有界。对乘积中的一份求绝对和，其余用逐点界即可。

若 $B_0\ne0$，则在 $\kappa\ne0$ 处

$$
\alpha_1=A_p/v-v'B_0/\kappa,\qquad
\alpha_2=vB_0/\kappa,\qquad
\phi(j)=z\alpha_1\alpha_2=\theta A_pB_0-\frac{\theta vv'B_0^2}{\kappa}.
$$

这就是式 (4)。写作 $\phi=\alpha+\beta/(\lambda_1 j+\lambda_0)$，其矩阵行列式为 $-\beta\lambda_1=\theta v^2v'\gamma B_0^2\ne0$。它在 $\mathrm{PGL}_2(\mathbf F_p)$ 中。将八项乘积中的删线误差逐项换出，因其余因子一致有界，总损失 $O(\sqrt p)$。至多八个极点先用 (L2) 处理，总费用 $O(1)$。

对主乘积使用 [Fouvry–Kowalski–Michel，§3.3 推论 3.4](https://arxiv.org/pdf/1405.2293#page=18)，取奇秩 $r=3$ 和八个变换 $j\mapsto\phi(j+s_\epsilon)$，共轭由顶点奇偶确定。核对要点如下。

* 原文 §3.3 在推论前列明秩三 Kloosterman 层的几何单值群为 $\mathrm{SL}_3$，导子一致有界，射影自同构群平凡，对偶对应 $\iota(x)=-x$。亦可对照[命题 3.7(2)–(3)](https://arxiv.org/pdf/1405.2293#page=20)，取 $(n,m)=(3,0)$、三个平凡特征与空元组。这里直接用推论对任意分式元组的结论，无需再假定拉回后野分歧点互不相交。
* 不同平移的极点各异，因而对应变换既不相等也不互为 $\iota$ 的复合。同一变换在奇特征下不等于其负。一个变换的零点若与另一个的极点相遇，仍只去掉该极点。$A_p=0$ 时零点移至无穷远，行列式仍非零。
* 当 $\lambda\ne0$ 时推论直接适用。零扭曲时按[定义 1.3 与 (1.4)](https://arxiv.org/pdf/1405.2293#page=4)，需要至少一个变换的非共轭次数与共轭次数之差非零模 3。因无负号配对，该差恰为 $\prod_{i=1}^3(1-T^{s_i})$ 在 $\mathbf F_3[T]/(T^p-1)$ 中对应幂次的系数。取 $\overline{\mathbf F}_3$ 中本原 $p$ 次根代入，三个因子均非零。故至少一个系数非零。这包括多顶点重合、正负步相消等情况。

这证明 (L4)。若有步长为零模 $p$，不调用模 3 计数，付出 $O(p)$。整个证明对固定次数的平移同样有效，隐常数随次数变化。

## 3. 从完整相关和到五项费用

写 $M=P_1P_2P_3Q$，使 $\operatorname{rad}((M,6ch_0vv'E))\mid P_1$，且 $P_i\le L$。令 $L=V/L_D$，$I$ 为长度 $O(L)$ 的整数区间，$W$ 有界且总变差有界，$P(j)$ 是次数至多 4 的实多项式。用 $K$ 表示含 $c$ 部分在内的归一乘积。则

$$
\frac1L\left|\sum_{j\in I}W(j)e^{2\pi iP(j)}K(j)\right|
 \ll_* cE\left[
 (P_1/L)^{1/2}+(P_2/L)^{1/4}+(P_3/L)^{1/8}
 +(\sqrt Q/L)^{1/8}+Q^{-1/16}\right].
\tag{L5}
$$

$\ll_*$ 吸收固定次幂的约数函数、对数与 $C^{\omega(M)}$，也吸收振幅及其总变差的上界。假设 $M$ 至多为 $X$ 的固定次幂。先分部求和去掉 $W$，所以下面的论证必须对所有子区间成立。由 (L3) 的第二个界，逐素数除去上界常数及例外因子的费用，保留的每一周期块模长至多 1。总费用至多 $\ll_* cE$，只需在最终和上乘一次。

对模长至多 1 的 $P_i$ 周期因子 $U_i$ 与其余项 $T$，令 $H_i=\lfloor L/P_i\rfloor$。将 $T$ 在区间外置零，用周期性把和表示成 $H_i$ 个平移的平均，对外层长度 $O(L)$ 的变量用 Cauchy 再展开，得

$$
\left|\frac1L\sum_j U_i(j)T(j)\right|^2
 \ll \frac{1}{H_i}+\frac{1}{H_i}\sum_{1\le h_i\le H_i}
 \left|\frac1L\sum_j T(j+h_iP_i)\overline{T(j)}\right|.
$$

余下的周期因子取差后仍有原周期，区间交仍是区间。每次用 Cauchy 把已有的平均移到平方外。三轮后，原和八次方中三个对角项分别为 $O((P_1/L)^4)$、$O((P_2/L)^2)$、$O(P_3/L)$。剩余实相位至多一次。对余模 $Q$ 的全部加法 Fourier 频率，由 (L4) 和 CRT 得完整和

$$
 \ll_* \sqrt Q\,\sqrt{(Q,h_1h_2h_3)}.
$$

这里 $(Q,P_i)=1$，且每个局部零步只需多付 $\sqrt p$。长度 $O(L)$ 上的几何级数对间距 $1/Q$ 的平移频率取绝对和为 $O(L+Q\log(2Q))$。除以 $QL$ 后给出 $\ll_* (Q^{-1/2}+\sqrt Q/L)\sqrt{(Q,h_1h_2h_3)}$。三次平均利用

$$
\sqrt{(Q,h_1h_2h_3)}\le\prod_i\sqrt{(Q,h_i)},\qquad
\frac1H\sum_{1\le h\le H}\sqrt{(Q,h)}
 \le \sum_{d\mid Q}d^{-1/2}\le\tau(Q).
$$

取八次根即得 (L5)。若原区间须另去掉两个整数对角点，直接分成至多三个区间即可，归一长度仍取原 $L$。

## 4. 坏频率的求和次序

该步要求每个外层参数组先给出一个对整个 $j$ 进程同时有效的双频包络。第一坐标有 $A_*$ 个整数，固定第一坐标后第二坐标有 $B_*$ 个整数，均取连续区间。中心可随外层参数变化，第二中心还可随第一坐标变化。设 $1\le R_0\le\min(A_*,B_*)$。

* 在 $E>R_0$ 的部分，对 $d\mid M,d>R_0$ 作并集估计。相对频数至多 $\sum_d(1/d+1/A_*)(1/d+1/B_*)\le 4\tau(M)R_0^{-2}$。这里固定 $k$ 使用 (L3) 第一个界，它与 $A,B$ 无关。后续对 $b,k$ 的平均需另行证明。
* 在 $E\le R_0$ 的部分，对每一对固定的 $A,B$ 先使用 (L5)。然后按 $d\mid M,d\le R_0$ 计数，$E1_{E\le R_0}$ 在包络上的一次矩至多 $4\sum_{d\mid M,d\le R_0}1/d$。因此无需在 (L5) 的节省中再扣一份 $R_0$。

对旧稿的长区间变量，先固定 $k\bmod |v|$、商模 $\gamma$ 及两份原频率表示，此时 $G\bmod\gamma$ 固定。其余 $(D,\gamma z_1z_2)=1$、$(n,\gamma)=1$、$(\widetilde n,\gamma)=1$ 用 Möbius 反演，再将每个整除条件写成加法特征平均，绝对系数和至多各自模数的约数个数。这些线性频移均可在全进程固定。$n=vu+FD$、$\widetilde n=v'u+GD$，取尺度 $U=V/|v|$、$T=L_D/\gamma$。在 $G$ 随 $j$ 变化时，$\gamma LT/V=1$，故这项仿射代换在 $j/L$ 上不会引入额外大参数。还必须由上游实权的支持与导数界保证，使用同一个包络后各模式权在 $j$ 上的总变差足够小。仅由逐个 $k$ 的模长界无法推出这一点。

## 5. 复算与限度

运行 `python notes/smooth_primes/local_check.py`。脚本对 $p=2,3,5,7$ 穷举 $(v,v',f,g,A_p,B_p,\theta)$ 满足 $(v,v')\ne(0,0)$ 的全部元组，并对 $11,13,17,19$ 追加固定种子样本。共核对 891,927 个局部等式。两边加法相位按剩余类计数，差向量须为全 1 向量的整数倍，利用的正是素数分圆多项式。另检验所有上述 $p>3$ 的三步组合以及分式族中零极点相遇的情形。

作为对旧数表的回归测试，取 $\eta=10^{-12}$，$\log_X L\ge0.100565$，$\log_X M\in[0.384825,0.401125]$，例外部分指数至多 $0.021$。每个周期指数由下到上取到 $0.09378,0.087,0.07345$，最多分别多出 $\eta$。这是因为初始例外乘积小于首个目标，且三个目标与舍入和小于模数下端，逐个乘入剩余素因子即可。于是

$$
0.130595-3\eta\le\log_X Q\le0.146895.
$$

(L5) 五项相对 $cE$ 的节省分别至少为

$$
0.0033925-\eta/2,\quad
0.00339125-\eta/4,\quad
0.003389375-\eta/8,\quad
0.0033896875,\quad
0.0081621875-3\eta/16.
$$

这些数在吸收 $X^{o(1)}$ 前均严格大于 $0.00337$，脚本按有理数核对。此处 $\eta$ 只用于周期取整。上述区间是本节的假设，脚本不推导这些输入，不验证 FKM 或 Weil 界，也不判定全局分布指数。

## 6. 新方案的三坐标剪切

这一节只验证二维步差、三坐标平移方案所需的局部输入。与第 3 节的单变量三次平移分开使用。以下称 $F,G,B$ 为三个坐标，$B$ 是**全局**双 Poisson 的第二个整数频率。$A$ 固定。取 $F,G$ 各自模 $\gamma$ 的一个固定剩余类，在其中写 $F=F_*+\gamma i,\ G=G_*+\gamma j$。这里的步长 $H=(\Delta F,\Delta G,\Delta B)$ 始终以实际整数坐标表示，前两项须含因子 $\gamma$。

### 周期因子的不变性

对任意 $p\mid M$，若 $H\equiv(v,v',A)\lambda\bmod p$，则

$$
\begin{aligned}
\kappa(F+\Delta F,G+\Delta G)&=\kappa(F,G),\\
X_i(u,D;F+\Delta F,G+\Delta G)&=X_i(u+\lambda D,D;F,G),\\
 A_pu+(B+\Delta B)\overline{M/p}\,D
 &=A_p(u+\lambda D)+B_pD.
\end{aligned}
$$

因此 $(u,D)\mapsto(u+\lambda D,D)$ 是完整和之间的保值双射。这不需要除以 $v$ 或 $A$，也不需要 $\kappa\ne0$。模 $c$ 若保留的是原始模 $c$ 的有界周期权 $W_c(n,\widetilde n,D)$，其中 $n=vu+FD,\ \widetilde n=v'u+GD$，同样成立。此处对 $c$ 的假设强于第 1 节的任意有界周期权。要保留完整的 $u$ 和，或按不变量分拆。固定某个 $u\bmod c$ 后单独声称剪切不变一般不成立。由 CRT，周期块在满足上述局部条件的所有步长下均不变。连续实权随平移而变化，无需有此周期性。原和若排除 $k=0$ 和 $k+C'(v-v')=0$，可将其指示留在非周期部分。两次平移后，固定 $F,B$ 沿 $j$ 作和时，四个顶点各至多有两个整数删点，分成至多九个区间即可。

### 余模上的四项相关

取 $p\mid M_0b$ 且 $p\nmid 6h_0vv'A$。对步长 $H$ 定义

$$
\pi_p(H)=(v\Delta G-v'\Delta F,\ v\Delta B-A\Delta F)
   \in\mathbf F_p^2 .
$$

核恰为剪切直线 $\mathbf F_p(v,v',A)$。取两步 $H_1,H_2$，对 $\epsilon\in\{0,1\}^2$ 写 $H_\epsilon=\epsilon_1H_1+\epsilon_2H_2$，$Z(j)=(F,G_*+\gamma j,B)$。若 $\pi_p(H_i)\ne(0,0)$ 对 $i=1,2$ 都成立，则对所有 $\lambda\in\mathbf F_p$，

$$
\left|\sum_{j\bmod p} e_p(\lambda j)
\prod_{\epsilon\in\{0,1\}^2}\mathcal C^{|\epsilon|}
K_p\big(Z(j)+H_\epsilon\big)\right|\ll\sqrt p .
\tag{L6}
$$

这里 $K_p$ 按第 1 节的公式随三个坐标同时变化。设 $\pi_p(H_\epsilon)=(d_\epsilon,e_\epsilon)$、$b_\epsilon=B_0+\overline{M/p}\,e_\epsilon/v$，则 $\kappa_\epsilon=\kappa(j)+d_\epsilon$，$B_{0,\epsilon}=b_\epsilon$。若任何 $b_\epsilon=0$，只对该项取绝对和，其余取上界，由第 2 节得到 (L6)。否则去掉每项的删线误差与极点后，需要控制的四个变换为

$$
 \phi_\epsilon(j)=\theta A_p b_\epsilon
  -\frac{\theta vv'b_\epsilon^2}{\kappa(j)+d_\epsilon}.
$$

即使某步的第一坐标 $d$ 为零，仍可区分变换。若两变换相等，比较极点得 $d_\epsilon=d_{\epsilon'}$，再比较无穷远值，因 $A_p\ne0$ 得 $b_\epsilon=b_{\epsilon'}$。故两个投影相等，反向也成立。若两变换互为负号，极点仍须相同，无穷远值迫使 $b_\epsilon=-b_{\epsilon'}$，主部却要求 $b_\epsilon^2=-b_{\epsilon'}^2$，与 $p>3$ 及非零性矛盾。

在 $\mathbf F_p^2$ 的对偶空间中选线性泛函 $\ell$，使 $\ell(\pi_p(H_i))\ne0$ 对 $i=1,2$ 都成立。两条正交直线的并至多含 $2p-1<p^2$ 个点。若每一投影位置的有符号顶点数均为零模 3，取 $\overline{\mathbf F}_3$ 中本原 $p$ 次根 $\zeta$ 后将有

$$
 0=\sum_\epsilon (-1)^{|\epsilon|}\zeta^{\ell(\pi_p(H_\epsilon))}
   =\prod_{i=1}^2(1-\zeta^{\ell(\pi_p(H_i))})\ne0 .
$$

因此满足第 2 节所引 FKM 推论 3.4 的零频条件。非零频照常成立。这里无需两投影线性无关，也不要求两步各自改动 $\kappa$。对任意只含以上好素数的平方自由余模 $Q$，若 $D_i$ 是 $Q$ 中满足 $\pi_p(H_i)=0$ 的所有素数之积，完整相关和界为 $\ll_*\sqrt{Q[D_1,D_2]}$，方括号表示最小公倍数。不能略去 $p\nmid A$ 的要求。$A_p=0$ 时仅改动 $B$ 的方向可能产生负号或重合，前述无穷远值比较失效。

### 第一层 Cauchy 的平方费用

令 $D_A$ 为满足 $p\mid M_0b,\ p\mid A,\ p\nmid vv'h_0$ 的素数之积。将 $M$ 中整除 $6ch_0vv'A$ 的素数全放进 $P_1$。记 $U_1$ 为第一周期块的局部归一乘积。由 (L1) 与 (L2)，在 $p\nmid h_0$、双零频时，若 $\kappa\ne0$ 则 $K_p$ 仍为 $O(1)$。若 $\kappa=0$ 且 $p\mid vv'$，则 $K_p=0$。故

$$
 |U_1|^2\ll_* c^2 h_0^2
 \sum_{d\mid D_A} d^2\,
 1_{d\mid B}\prod_{p\mid d}1_{\kappa_{C_p}=0\bmod p}.
\tag{L7}
$$

约数展开可由 $\prod_{p\mid D_A}(1+(p^2-1)1_{p\mid B,\kappa_{C_p}})$ 直接得到。两类 $C_p$ 可以不同。固定 $F$，对任意 $d\mid D_A$，$v\gamma$ 在模 $d$ 上可逆。所有 $\kappa_{C_p}=0$ 合起来只限制 $j$ 的一个模 $d$ 剩余类，$d\mid B$ 再限制 $B$ 的一个剩余类。若 $(M,A)\le R_0$，$j$ 与 $B$ 的包络长度 $L_1,B_*$ 都至少为 $R_0$，则平均平方至多

$$
 \ll_* c^2h_0^2\sum_{d\mid D_A}
 d^2(1/d+1/L_1)(1/d+1/B_*)\ll_* c^2h_0^2 .
$$

这也适用于固定常数倍放大的长方盒，并允许第二个区间的中心依赖第一个坐标。若区间实际更短，则以包络计数并以包络长度归一。开根后费用 $\ll_* c h_0$。这个证明把 $A$ 当作固定整数，并将 $B$ 当作可平均的整数。若频率与进程是稀疏耦合的，须先由上游证明完整包络的权与归一化可用。

脚本另检查模 $2,3,5,7,11$ 的剪切恒等式、模 $5,7,11$ 的全部非零投影步对与 $B_0$、以及含两种偏移 $C_p$ 的合模数平方平均。以上局部引理未估计可选平移数、坏步的平均或全局指数。
