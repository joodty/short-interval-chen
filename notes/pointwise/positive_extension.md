# 保留余积和短窗相位，在大标记处再用一次正交

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待独立复核

[第一稿的变换](positive.md) · [第二稿的合数计费](positive_far.md) · [本稿复算](positive_extension_check.py)

## 1. 增量及不可重复计费的区域

沿用 [positive_far](positive_far.md) 的远端参数及全部原始单标记系数，仍对每个充分大的偶数 $N$ 和每一个 $x>h\ge.87125$ 的合法窗口。$I=(l,R]$，$W=R-l$，$Z=\log N$，$B=\mathfrak S(N)W/Z$。令 $v=Pqr$，其中 $P>q>r$ 为与 $N$ 互素的奇素数，指数 $p,q_0,r_0,d$ 依次为 $P,q,r,v$ 的 $\log_N$。本稿 $p$ 专指大标记指数。仍要求
$$
        .37124<d,\qquad p+3q_0\le.498<d+3r_0 .
$$
下列常数均为十进制有理数，$\mathcal U_1$ 为满足这些条件的全族，
$$
\begin{aligned}
  &u=.290+.0001j,\qquad j=0,\ldots,174,\qquad u\le p<u'=u+.0001,\\
  &s=u+.129,\qquad \sigma_*=(3s-1)/2+.00005,\qquad \lambda_*=.12875,\\
  & d\le d^+_u=\text{将下列五项的最小值向下取到六位小数},\\
  &\quad \frac{1.5493+2u}{5.5},\qquad \frac{2u+1.4849-\sigma_*}{5},
       \qquad\frac{2-3\lambda_*-\sigma_*-u'-.00011}{3},\\
  &\quad\frac{4-7\lambda_*-4\sigma_*-3u'-.00022}{4},\qquad
       \frac{4-7\lambda_*-3\sigma_*-u'-(\lambda_*-\sigma_*)_+-.00022}{6}.
\end{aligned}                                                        \tag{1}
$$
定义 $\mathcal U_0$ 为第二稿式 (1) 的原区域，$\mathcal E=\mathcal U_1\setminus\mathcal U_0$。同一标记的档宽保持不变。得到的逐点单侧费用为
$$
 \boxed{\quad
 \sum_{\substack{m\in I\\m\ {\rm prime}}}\log m
           \sum_{v\in\mathcal E} A_v K_v(N-m)>-.001685 B .
 \quad}                                                              \tag{2}
$$
与第二稿合计，$\mathcal U_0\cup\mathcal U_1$ 可以取 $-.002828B$。若只取 $\mathcal U_1$，单独计算得 $-.002372B$。本稿与前稿均不含给 $v$ 再添其他小因子的扩展，不可把扩展中的相同项重计。这里没有证明完整单标记和的下界。

增量有两部分。首先，在固定小模数的立方剩余类之后，保留余积 $e$ 到完整三阶 Kloosterman 和变成二阶和以后。第二次平方先消掉另一颗大素数上的振幅，再将其整数取值放宽，余积不同的两项直接用普通 Kloosterman 和。短窗引起的实振荡需另外处理，见第 3 至 4 节。其次，三自由列的合数消去可越过 $s=3/7$，这时要允许最多七颗大素数。新区域明确包括第二稿中
$7d+3\sigma_*<3.09875$ 已经失败甚至上界低于 $d$ 的部分。

## 2. 三自由列的新判据

使用 [positive §5](positive.md) 的记号和三列 Poisson 变换。考察 $v'=cP$，$c$ 为 $qr$ 的任一约数，$\gamma=\log_N c$，$d'=p+\gamma$。取二进盒，以下指数允许 $O(1/Z)$ 浮动。置
$$
   C=N^\gamma,\quad Y=N^p,\quad E=N^\sigma,\quad T\asymp N^\lambda,\quad
   M=N^{3(d'+\lambda)-x+\sigma},\qquad D_0=2(d'+\lambda)-x+\sigma,
$$
其中 $0\le \lambda\le x-h$，$0\le\sigma\le\sigma_* x$。$C,Y,E$ 依次为 $c,P,e$ 的尺度，$M$ 为三重频率乘积 $n$ 的尺度，$T$ 是实振荡尺度。这里的 $Y,T$ 均为本节的局部记号。$\ll_*$ 允许 $N^{O(\epsilon)+o(1)}$ 的损失，$\epsilon$ 在所有严格余量之后充分小地选取。

三列上保留联合任意有界的 $v',e$ 权（允许 $N^{o(1)}$），各列均是自由整数。设 $p>\max(\sigma,\gamma)$ 留固定余量。在本稿参数范围内，除以 $W$ 后原和的平方可省固定幂，只需
$$
\begin{aligned}
 &4(d'+\lambda)-2x+\sigma< p-\gamma,\\
 & d'+p+\tfrac32\lambda-x+\sigma<\Gamma,\qquad
 \Gamma=\max\left(0,\min\left\{
     \frac{\sigma-\gamma}{2},\ \frac{p-\lambda}{4},\
     \frac{p-2\gamma-\lambda+\sigma-(\lambda-\sigma)_+}{4}
                        \right\}\right) .
\end{aligned}                                                        \tag{3}
$$
要求不等式均有固定余量。$\Gamma=0$ 时直接用旧的非对角估计。每个固定 $c$ 下只按
$t_0=\overline{eP^3}\bmod c$ 分组，**不按实相位再分组**。若 $c=1$，只设一个标签。

第一项为 $P=P'$ 费用，可按 [positive_far §3](positive_far.md) 取实分组指数零。具体地，$M\ge N^{p+\lambda+\epsilon}$ 时完成到模 $P$，只留零频。完整相关均值 $1_{e=e'}-1/(P-1)$，给定 $e$ 后关于 $e'$ 的绝对和有界，因此归一化平方指数至多 $4(d'+\lambda)-2x+\sigma-(p-\gamma)$。$M$ 较短时用 [positive (11)](positive.md)，其末正部关闭时以 $3d'+2\lambda-x+\sigma\le p+\epsilon$ 得上界 $-d'+2\epsilon$，打开时为 $d'+\lambda-x+\max(\sigma,\gamma)<0$。沿 $P=P'$ 这条支路不需要第 3 至 4 节。

对 $P\ne P'$，按 [positive (10)](positive.md) 在 $c,n,t_0$ 上 Cauchy 并沿 $n$ 完成。这里须保留不同余积间的和号，即在该式取绝对值**以前**操作。未经改进的非对角平方费用指数为 $2D_0+p+\lambda/2-\log_N M=d'+p+1.5\lambda-x+\sigma$。以下将其降低 $\Gamma$。只有 $\lambda$ 和 $\sigma-\gamma$ 都有固定正下界时才需要改进，因为在原参数上 $\lambda\le.005$ 或 $\sigma-\gamma\le.01$ 已使旧费用严格负。此后设
$$
                     T\gg N^{.005},\qquad L_1=E/c\gg N^{.01}.
$$

### 2.1 局部核及归一化

记 $\mathrm e(z)=\exp(2\pi i z)$，$\mathrm e_P(z)=\mathrm e(z/P)$。在素数 $P$ 的单位参数上写
$$
 L_P(z)=\frac{1}{\sqrt P}\sum_{a\bmod P}^*\mathrm e_P(a+z\bar a)
                          -\frac1{\sqrt P(P-1)},\qquad L_P(0)=0.
$$
这个二阶核由普通 Weil 界给 $O(1)$。对不同单位 $a,b\bmod P$ 及任一整数 $j$，还有
$$
     \left|\sum_{n\bmod P}L_P(an)\overline{L_P(bn)}
                             \mathrm e_P(jn)\right|\ll \sqrt P.       \tag{4}
$$
略去常数修正及 $n=0$ 只差 $O(1)$。展开两份二阶和并先对 $n$ 求和，剩下 $a/u-b/v+j=0$ 下的 $\mathrm e_P(u-v)$。$j=0$ 时为 $-1$，否则 $v=bu/(a+ju)$，平移 $u$ 后为普通 Kloosterman 和减至多一项。这里无需多核的层论界。

沿 $n$ 完成后的非零频率 $k$ 必与 $PP'$ 互素。单项含 $1/\sqrt{PP'}$ 乘
$$
 L_P(A P'\bar e)\ \overline{L_{P'}(A' P\overline{e'})}\
       I_e(P'/Y,e'/E),                                               \tag{5}
$$
其中 $A=-N_0\overline{c^3k}\bmod P$，$A'=N_0\overline{c^3k}\bmod P'$，$N_0=\pm N$ 与三频同号选择有关。沿用 [positive §5.1](positive.md) 的实积坐标 $X'\asymp N^x$。将 $T$ 精确取为 $3(X'M/E)^{1/3}/(cY)$，令
$$
     a_e=\frac YP(E/e)^{1/3},\qquad
     \kappa=\frac{k M}{P Y T},\quad
     \theta=\max(T^{-1},|\kappa|),\qquad
     \Phi_e(w;X,y)=\big(a_e-y^{-1/3}/X\big)w^{1/3}-\kappa w/X .
$$
可能要同时换号并将 $k$ 反号，以下估计不变。此处 $X=P'/Y,\ y=e'/E$ 均在固定正紧区间，
$$
             I_e(X,y)=\int \psi(w)\mathrm e(T\Phi_e(w;X,y))\,dw .      \tag{6}
$$
$\psi$ 光滑紧支，支撑远离 0。可只保留 $0<|k|\ll_*Y^2T/M$。二阶导数或非驻相给 $|I_e|\ll_*(T\theta)^{-1/2}$。把频率按 $\theta$ 分档，每档至多 $\ll_*\theta Y^2T/M$ 个。故乘 $1/\sqrt{PP'}$ 后支付 $\ll_*Y\sqrt T/M$，正是 (3) 左式所用的旧费用。

固定 $c,t_0,P,k$，剩在 (5) 中的两组 $e,e'$ 分别限于 $eP^3\equiv e'(P')^3\equiv \bar t_0\bmod c$。每组固定素数后至多 $O(L_1)$ 个整数。为提出 (3) 的额外节省，先将 $I_e$ 乘 $(T\theta)^{1/2}$，在
$$
  \frac{1}{Y L_1^2}
  \sum_{P',e'} b_{P',e'}\sum_e b_e L_P(A P'\bar e)
                        (T\theta)^{1/2} I_e(P'/Y,e'/E)               \tag{7}
$$
中取任意模长 $\ll_*1$ 的权。$P'$ 那一份二阶核和其余可分振幅均在 $b_{P',e'}$ 内。$(7)$ 的归一化恰好够用，因每个固定 $c$ 的 $t_0,P$ 至多 $c\cdot O(Y)$ 种，而 [positive (10)](positive.md) 的标签归一在合计 $c$ 后是 $O(c/(Y^2 E^2))$。固定 $P,k$ 后 $\theta$ 不再依赖 $P'$。

## 3. 第二次平方后在两个模数上的 Fourier 平均

在 (7) 先对 $P',e'$ 作 Cauchy，去掉 $b_{P',e'}$。给平方加光滑非负上包，$P'$ 换成区间内的所有与 $c$ 互素的整数 $n'$，仍保留
$e'\equiv\bar t_0\overline{(n')^3}\bmod c$，其余限制可删。原 $P=P'$ 分支不在此式中，扩充时 $P\mid n'$ 上的 $L_P$ 为零。$e$ 的支撑独立于 $P',e'$。第二次平方中 $e=e_1$ 的费用 $\ll_*1/L_1$。$e\ne e_1$ 时，因 $E\ll P$，$A\bar e,A\overline{e_1}$ 是模 $P$ 的两个不同单位。要控制的每个归一化相关为
$$
 \frac{1}{Y L_1}\!
 \sum_{\substack{n',\,e'\in\mathbb Z\\ (n',c)=1\\
                  e'\equiv\bar t_0\overline{(n')^3}\bmod c}}
 F(n')\,J(n'/Y,e'/E),\quad
 F(z)=L_P(Az\bar e)\overline{L_P(Az\overline{e_1})},\quad
 J=\chi(X,y)T\theta I_e\overline{I_{e_1}},                            \tag{8}
$$
$\chi$ 为固定的二维光滑紧支上包，支撑远离两轴。目标界为
$$
                    \ll_* \sqrt{T/P}+
                       \sqrt{\frac{cT}{P L_1}}\sqrt{1+T/E}.           \tag{9}
$$
代入 (7) 并开平方，连同 $1/L_1$ 恰给 $\Gamma$。

先在 $e'$ 上作 Poisson，置
$$
 Y_j(X)=\int J(X,y)\mathrm e(-j L_1 y)\,dy,\qquad
        \Delta=|a_e-a_{e_1}|,\quad U=(1+T\Delta)/\theta .
$$
第 4 节证明，除去可忽略的尾项后 $U\ll_* T$，可只取 $|j|\ll_* U/L_1$，$Y_j$ 的 Fourier 变换可只取 $|\xi|\ll_*U$。还可用
$$
             \|Y_j\|_2^2\ll_*\frac{\theta^2}{1+T\Delta}.              \tag{10}
$$
后面按 $\ll_*$ 处理所有足够小的平滑损失。

(8) 成为
$$
    \frac1Y\sum_{(n',c)=1} F(n')
          \sum_j \mathrm e_c(j\bar t_0\overline{(n')^3})Y_j(n'/Y).
$$
$j=0$ 时将 $(n',c)=1$ 按 $b\mid c$ 容斥，再把 $n'=b m$ 的 $m$ 和完成到模 $P$。每个完整和用 (4) 得 $O(\sqrt P)$。频率步长 $Y/(bP)\asymp 1/b$，有效个数 $\ll_* bU$，由 Cauchy 及光滑采样，$\sum_k|\widehat Y_0(kY/(bP))|\ll_* b\sqrt U$。这里 $\widehat Y_0$ 及其导数的平方积分有界，由 $Y_0$ 的紧支和 $L^2$ 界得出，可在各采样点取长度约 $1/b$ 的不交小区间作一维 Sobolev 估计。代入 $1/(bP)$ 的 Poisson 因子，合计得 (9) 首项。

对 $j\ne0$，记 $H_1=N^{O(\epsilon)} U/L_1$ 为截点，若小于 1 即为空和。对 $n'$ 完成到模 $cP$，记
$$
   Q_c(m,j)=\sum_{z\bmod c}^*
                  \mathrm e_c(m\bar P z+j\bar t_0\bar z^3).
$$
模 $P$ 的完整和独立于 $j$。故 (4) 给的上界为
$$
 \frac{O(1)}{c\sqrt P}
     \sum_{|m|\ll_* cU}
       \left|\sum_{0<|j|\le H_1} Q_c(m,j)
                       \widehat Y_j\left(\frac{mY}{cP}\right)\right|.  \tag{11}
$$
不能逐个 $j$ 取绝对值。任意复数 $b_j$ 有
$$
  \sum_{m\bmod c}\left|\sum_{0<|j|\le H_1}Q_c(m,j)b_j\right|^2
       \ll_* c^2(1+H_1/c)\sum_j |b_j|^2 .
$$
先沿 $m$ 正交，单位 $z\mapsto\bar t_0\bar z^3$ 的纤维至多 $3^{\omega(c)}$。再用另一份加法正交及每类至多 $O(1+H_1/c)$ 项即可。$c=1$ 时此式直接成立。

按长度 $c$ 分 $m$ 块。在同一块内 $\xi=mY/(cP)$ 落在长度 $\asymp1$ 的区间；不同块的稍大区间只有限重叠。固定 $m$ 后以一维 Sobolev 上包
$|\sum_j Q_c(m,j)\widehat Y_j(\xi)|^2$，即用该稍大区间上函数与一阶导数的平方积分。块内先求 $m$ 和应用上式，再合计并用 Parseval，得到 (11) 中绝对值内部各项合计后的平方和至多
$$
                    \ll_* c^2(1+H_1/c)\sum_j\|Y_j\|_2^2 .
$$
因此 (11) 至多
$$
 \begin{aligned}
 &\ll_*\sqrt{\frac{cU}P}\sqrt{1+H_1/c}
       \left(\frac{H_1\theta^2}{1+T\Delta}\right)^{1/2}\\
 &\ll_* \sqrt{\frac{c(1+T\Delta)}{P L_1}}\sqrt{1+T/E}
 \ll_* \sqrt{\frac{cT}{P L_1}}\sqrt{1+T/E}.
 \end{aligned}
$$
这里用 $U=(1+T\Delta)/\theta$ 和 $L_1=E/c$。这证明 (9)。该步骤只用 (4)，在 $c$ 处没有引用三次有理函数的点值估计。

## 4. 实积分的二次估计

证明 (10) 与截断。先看 $T\theta\le N^{\epsilon}$。除去任意小尾项，各份 (6) 只在
$|a_e X-y^{-1/3}|\ll N^{O(\epsilon)}\theta$ 的条带有贡献，因外部可沿 $w$ 多次分部积分。对另一份也一样，所以 $\Delta\ll_* \theta$。此时 $J$ 有界至小幂，关于 $X,y$ 的各阶导数每阶至多损 $T\ll_*1/\theta$。对每个 $X$，$y$ 的长度 $\ll_*\theta$，直接得 (10) 和截断。

其余 $T\theta>N^\epsilon$，有 $\theta=|\kappa|$。令 $\varepsilon_0$ 为 $\kappa$ 的符号。每份 (6) 必须有
$$
              D_e=\varepsilon_0(a_e X-y^{-1/3})\asymp\theta.
$$
否则同样非驻相。选择固定光滑截止使可能驻点均已包括。驻点为 $w_0=(D_e/(3\theta))^{3/2}$。提出 $(T\theta)^{-1/2}$ 和相位
$$
            \Psi_e(X,y)=\varepsilon_0\frac{2T D_e^{3/2}}
                                         {3^{3/2}X\sqrt\theta} .
$$
余下振幅每次对 $X,y$ 求导至多损 $\ll_*1/\theta$。具体地，采用参数 $D_e/\theta,X$，令 $w=w_0 t$，除去驻点值后的相位为固定二次零点的光滑函数乘 $\asymp T\theta$ 的参数。距驻点 $(T\theta)^{-1/2}$ 内按长度估计，外部按距离作二进分段并分部积分。在这些参数上求导只多出 $O(T\theta |t-1|^2)$ 的幂，可由外部更多次分部积分支付。换回 $X,y$ 时才需 $1/\theta$。同理非驻相的尾项在求固定次导数后仍可任意小。

于是 $J$ 是支于两条带交集的振幅乘 $\mathrm e(\Psi_e-\Psi_{e_1})$。仍有 $\Delta\ll\theta$。相位差可写成
$$
  \Psi_e-\Psi_{e_1}
       =\frac{T(a_e-a_{e_1})}{\sqrt{3\theta}}
          \int_0^1\!\sqrt{\varepsilon_0((ta_e+(1-t)a_{e_1})X-y^{-1/3})}\,dt.
$$
根号内各量均 $\asymp\theta$。故 $r$ 阶导数至多 $O_r(T\Delta/\theta^r)$，由此可沿 $y,X$ 分部积分，给出第 3 节的截断，亦有 $U\ll_*T$。尤为重要的是
$$
        \left|\partial_X\partial_y(\Psi_e-\Psi_{e_1})\right|
                             \asymp T\Delta/\theta^2 .
$$
这是因为根号内的两个一阶导数大小均有正下界且同号，混合导数为零，故根号函数的混合导数同号，不随 $t$ 抵消。

把 $\int |Y_j(X)|^2dX$ 展开为 $y,y'$ 两份。对固定 $y,y'$，非空的 $X$ 区间总长 $O(\theta)$，且 $|y-y'|\ll\theta$。中间所有 $y$ 仍在同样大小的条带中。相位差再相减后，关于 $X$ 的一阶导数大小至少是常数乘 $T\Delta|y-y'|/\theta^2$，高阶导数每阶再损 $O(1/\theta)$。按长度 $\theta$ 重标，多次分部积分，内部 $X$ 积分绝对值
$$
   \ll_*\theta\,(1+T\Delta|y-y'|/\theta)^{-2}.
$$
$y$ 在固定紧区间，对 $y'$ 同时用 $|y-y'|\ll\theta$，即得 (10)。这是保留实相位带来的收益。逐项取大小后再求余积平均会遗漏这一步。

## 5. 余积只取小素因子

本节恢复 $D=\lfloor N^{sx}\rfloor+1/2$，$Y_0=N^{\sigma_* x}$，两个字母与三列估计的局部尺度无关。记 $\mathcal B=\{m\in I:\exists a b=m,\ a,b>D\}$，
$$
    L_0=l/D^2,\qquad T_D(m)=\sum_{a\mid m,\ a<D}\mu(a),\quad
    Q(m)=\frac13\!\sum_{\substack{eabc=m,\ e\le Y_0,\ P^+(e)\le L_0\\
                                  L_0<a,b,c<D}}\mu^{*3}(e).
                                                                         \tag{12}
$$
令 $P^+(1)=1$。当 $s$ 越过 $3/7$ 时，$Y_0$ 可能超过 $L_0$。在 (12) 限制 $e$ 的所有素因子，小于等于 $L_0$ 才能入选，因此仍可确保三列各有正幂长度。只用左端 $l$ 定下 $L_0$，无需让截止随 $m$ 移动。

在 $\mathcal B$ 外称 $<D$ 的约数为短，其他约数均 $>m/D$。将素因子分为小（$\le L_0$）与大（$>L_0$）。短约数添小因子只要仍是约数就保持短，见 [positive §2](positive.md)。若 $m$ 具有一颗 $>D$ 的素因子，则 $T_D=1_{m\ {\rm prime}}$ 且 $Q=0$。否则有至少三颗大素因子。含大素因子平方者的总费用为 $N^{o(1)}(W/L_0+\sqrt R)$，略去。设大素因子之积为 $M_0$，小素因子之积为 $t$。

每个短的大因子子积都可再乘 $t$。因此 $T_D(m)$ 只需对大素因子的短子集加 Möbius 符号，之后乘 $1_{t=1}$。三列中每列都须含大素因子，否则将整列和 $e$ 的素因子都添入另一列，就会有 $m<D^2$。只要大因子集合存在三分，每个块的积 $a_i<D$，便有 $a_i t<D$，故
$$
                         mt^2<D^3,\qquad t<Y_0 .
$$
于是 $e$ 取遍 $t$ 的约数，余下小素因子任意分配。每一种无序三分给出
$$
         2\sum_{e\mid t}\mu^{*3}(e)\tau_3(t/e)=2\,1_{t=1}.
$$
若没有三分，$Q$ 自为零。至此含任何小素因子的合数已全部消去。再令
$$
   \mathcal T(m)=1_{m\notin\mathcal B}(T_D(m)+Q(m))
                       =1_{m\ {\rm prime}}+C(m).
$$
除已列出的可忽略整数外，$C$ 只需在全由不同大素数组成、所有素数 $<D$ 且不在 $\mathcal B$ 的合数上计算。

**计数表。** 以下大素数个数记作 $n$。由 $s\le.4364$，$8(1-2s)>1$，$4(1-2s)>s$。故 $3\le n\le7$，四颗的乘积必长。记五颗时长的二元组数为 $f$。

|$n$|$T_D$|合格无序三分数|$C$|
|---:|---:|---:|---:|
|3|$-2$|1|0|
|4|0|3|6|
|5|$6-2f$|$15-2f$|$36-6f$|
|6|0|45|90|
|7|$-20$|175|330|

互补子集恰有一个短，长的二元组两两相交。五颗时，三分形状 $2+2+1$ 的有 $15-3f$ 个，$3+1+1$ 的有 $f$ 个。长边若无公共端点只能构成三角形，所以 $f\le4$。六颗时所有两颗积短，十组三颗积短，合格三分 $2+2+2$ 为 15 个，$3+2+1$ 为 30 个。七颗时所有三颗积短，$3+3+1$ 为 70 个，$3+2+2$ 为 105 个。由此 $C\ge0$。

### 5.1 检验解析条件

按 [positive_far §§3–4](positive_far.md) 估计 $\mathcal T$ 在 $v$ 及其非平凡真约数 $v'$ 上的单位核和。按 (1) 有
$$
  r_0>.035,\ q_0<.070,\quad d\le.38845,\quad
  d+s<.87125,\qquad d-r_0<.3535<.37125 .
$$
一列与二列沿用该稿。具体地，[positive (5)](positive.md) 取两条分配，仍以 $.35$ 为界，因
$$
       d+.35<.7425,\quad d+p<.70,\quad
       5.5d-2p\le1.5493,\qquad 3.5d+2.5q_0<1.5493.
$$
短边指数下限 $sx-(x-h)\ge u+.00025>p$。切分时 (12) 的 $P^+(e)$ 截点分给两侧各自检查，其他条件仍为有限乘积比较。模数只取 $v$ 时才需要分离 $A_v$，此处的附加区域都是有界数目的线性指数比较，按 [positive §6](positive.md) 可分离。

三自由列小于 $D$ 且大于 $L_0\asymp N^{(1-2s)x}$，每个硬端点可用 [positive §5](positive.md) 的方法光滑化。若 $v'$ 不含 $P$，则 $3(d-p+\lambda)-x+\sigma<0$，没有频率。若含 $P$ 则用 (3)。检验时可将 $d'$ 增至 $d$，$\lambda$ 增至 $x-h$，$\sigma$ 增至 $\sigma_*x$，$h$ 降至 $.87125$，再将 $x$ 增至 1。确实 (3) 的第一项差及第二项差减去 $\Gamma$ 内部的各个备选式，对应替换都使不利方向变大。最后只需
$$
 \begin{aligned}
  &5d+\sigma_*<2p+1.485,\\
  &4(d+p+\sigma_*-1)+6\lambda_*\\
  &\qquad <\min\left(2(\sigma_*+p-d),\ p-\lambda_*,\
         3p-2d-\lambda_*+\sigma_*-(\lambda_*-\sigma_*)_+\right).
 \end{aligned}
$$
这四项正是 (1) 中末四个截点，已留出余量。对真约数上的真实素数使用 [positive_far §4](positive_far.md) 的短区间定理时，上限 $.3523$ 改成 $.3535$ 即可。其余的方向与原权 $-A_v$ 完全同前。因此 (8) 型单侧式成立，只需计算本次的 $\sum C\log m$。

## 6. 七颗以内的区域及费用

以 $N^x$ 为底，仍记 $L=1-2s,\ k=5s-2$，新增 $g=(7s-3)_+$。下文的等号或不等号在积分区域中使用，实际端点忽略 $O(1/Z)$ 后的界面。各坐标 $\ge L$，坐标和为 1。取 [positive_far §5](positive_far.md) 的 $M_4,M_5$，定义
$$
 \begin{aligned}
 M_{4,t}&=\frac{g^3}{96 L^4},\\
 M_{5,s}&=\frac{(4g/3)^4}{48(s-g)L^4},\qquad
 M_{5,p}=\frac{5g^4}{48L^5},\\
 M_{6,a}&=\frac{(6k-1)_+^5}{960L^6},\qquad
 M_{6,b}=\frac{(5g/3)^5}{160(1-5s/3)L^5},\\
 M_7&=\frac{11}{168}\frac{(2g)^6}{720L^7}.
 \end{aligned}
$$
则
$$
 \frac1W\sum_{m\in I} C(m)\log m\le M_4+4.13 M_{4,t}
     +5.616(M_5+M_{5,s}+M_{5,p})+8.80(M_{6,a}+M_{6,b})+20.3 M_7+o(1).       \tag{13}
$$
沿用第二稿的方法，四颗共同中心一项仍用最大素数上的短窗素数定理，因其指数 $\ge1-3s/2>.345$。其余都按最后一颗最大素数的初等上界，比例 $2/(1-.12875n)+o(1)$ 给出 (13) 的系数。可先把每个区域按最大素数所在位置分开，最后用全区域的对称性恢复无序数。以下的体积均略最后一个坐标，已计入 $C$ 及素数次序的除数。

* 四颗。长的三条边有共同中心时仍得 $M_4$。否则构成三角形，设剩下的最小坐标为 $t$，其他三颗各 $\le s-t$。故 $L\le t\le (3s-1)/2$，其余三颗各 $\ge L+t$。三颗缺量总和 $3s-1-2t$。固定 $t$ 的截面面积是这个总和的平方除以 2，积分为 $g^3/12$。数乘 $6/3!=1$，坐标乘积至少 $8L^4$，得 $M_{4,t}$。
* 五颗。所有二元组都短时仍得 $M_5$。若有长对 $a,b$，其余三个坐标和 $\le s$，各在 $[L,L+g]$。所以 $a,b$ 各自要么 $\le s-L$，要么 $\ge s-g$。因为只需看它与其余三颗中一颗的配对。若出现后者，则该颗与所有伙伴均长，因 $L>g$。这样的坐标唯一，余下四颗中每三颗坐标和 $\le s$，故四个超出 $L$ 的量之和 $\le4g/3$。$f=4$，数乘 $12/4!$，给 $M_{5,s}$。否则 $a,b$ 各在 $[2L,s-L]$，宽 $g$，因为两者和至少 $1-s$。与其余三颗的每个配对和都 $\le s+g<1-s$，不可为长，故 $f=1$。三颗超出 $L$ 的量之和 $\le g$，所以体积至多 $g^4/6$，数乘 $30/(2!3!)$，坐标乘积 $\ge4L^5$，给 $M_{5,p}$。
* 六颗。升序记为 $a_1,\ldots,a_6$。若 $a_1+a_2+a_6\le s$，则所有坐标都 $\le s-2L=k$，各自与 $k$ 的差之和为 $6k-1$。数乘 $90/6!$ 给 $M_{6,a}$。否则互补的 $a_3+a_4+a_5\le s$，前五颗超出 $L$ 的量之和 $\le5g/3$，最大颗至少 $1-5s/3$。数乘 $90/5!$ 给 $M_{6,b}$。
* 七颗。七个坐标超出 $L$ 的量之和为 $1-7L=2g$，数乘 $330/7!$ 即得 $M_7$。

将 (13) 代入 [第二稿 (7)–(8) 和第 6 节](positive_far.md) 的调和积分。同样用步长 $.00005$ 的 $d$ 网格逐格上包，直接在每个 $u$ 档排除旧范围。结果如下，末列以 $10^{-9}B$ 为单位向上取整。

|$p$ 半开区间|$d_u^+$ 最大值|该段新增费用|
|---|---:|---:|
|$[.290,.295)$|.387760|146466|
|$[.295,.2994)$|.388200|539433|
|$[.2994,.302)$|.388450|505385|
|$[.302,.304)$|.388330|312391|
|$[.304,.3075)$|.386663|180750|

全体先合后舍入为 $.001684423+o(1)$，得到 (2)。按 [复算脚本](positive_extension_check.py) 可验证有限比较与积分上界。最费预算的仍是四颗的共同中心项，六七颗主要影响精确恒等式。该结果是原始单标记和一部分的渐近费用，不是原题的逐点素数计数结论。
