# 两种双因子估计，消去卷积对数的一部分

2026 年 12 月 15 日。独立纸面推导，未形式化。[参数复算](double_check.py) 仅检查有限恒等式与指数。沿用 [spectral §§1–2](spectral.md) 的实际 Rosser 层、[identity §2](identity.md) 的硬截断和 [uniform §1](../barrier/uniform.md) 的逐窗口量词。本文用到两种不同的平均。近端在模数平方中同时保留步长的一部分。远端把两次 Poisson 的频率乘成一个整数，利用这个整数上的均方。

## 1　结论与适用范围

设 $N$ 为充分大的偶数，$I=(l,R]$，$R\le3N/4,\ l\asymp R,\ W=R-l\asymp H$，$Z=\log N$。记 $h=\log_N H,\ x=\log_N\max(H,R),\ \tau=x-h$。只取以下两个参数区，均包含各自最短窗口附近的一段。

|位置|$h$|$x$|$\ell_0,\delta$|$B_{\min}$|
|---|---|---|---|---|
|近端 $R\le H$|$[.817,.818]$|$h$|$.40849,.4945$|$N^{.338}$|
|远端 $R>H$|$[.87125,.8715]$|$[.9995,1]$|$.37124,.498$|$N^{.443}$|

取 $L=\lfloor N^{\ell_0}\rfloor,\ D=\lfloor N^\delta\rfloor$，
$$
 K_v(t)=\prod_{p\mid v,\ p\ {\rm prime}}(1_{p\mid t}-1/p),\qquad
 F(m)=\sum_{\substack{L<v\le D,\ v\ {\rm squarefree}\\(v,N)=1}} A_v K_v(N-m).
$$
实际系数是 $A_v=\sum_{v\mid n,\ n\le D} c_n v/n$。若未另作说明，任意数列系数都可依赖参数及所在的单个变量，且模长 $\le N^{o(1)}$。任意这样的 $A_v$ 均有 $|F(m)|\le N^{o(1)}$，由展开后先对 $s\mid N-m$ 再对 $v/s$ 求和可得。

取
$$
 X=\max(R^{.34},R/N^{h-.3475}),\qquad
 B=1_{[B_{\min},X)},\quad U=1_{[1,X)},\quad U_0=U-B.
$$
此处 $X$ 取第二项，近端 $\log_N X=.3475+O(1/Z)$，远端在 $[.4755,.47625]$。存在固定 $\nu>0$，有以下两项估计。

* **近端。** 对实际系数，在 [Spectrum (S7)](../pulse/Spectrum.md) 和 [Detuned (D3)](../pulse/Detuned.md) 下，
$$
 \sum_{aeb\in I}\alpha_a\beta_e B(b)(\log(aeb))F(aeb)
 \ll WN^{-\nu},\qquad
 \operatorname{supp}\beta\subset[N^{.115},N^{.156}].                 \tag{1}
$$
允许 $a,e$ 各自带任意权，$b$ 遍历完整区间。若想把 $ae$ 并成一个有任意权的步长，下面的证明就失去所需的分离性。

* **远端。** 对任意 $A_v$，无须上述谱矩与非共振输入，
$$
 \sum_{aeb\in I} B(a)\beta_e B(b)(\log(aeb))F(aeb)
 \ll WN^{-\nu},\qquad
 \operatorname{supp}\beta\subset[1,N^{.079}].                      \tag{2}
$$
此处 $a,b$ 都要自由。两式的 $\log(aeb)$ 均可去掉。

## 2　能从余项中完整去掉的分量

记 $*$ 为 Dirichlet 卷积，负幂按卷积求逆。在 $m\le R$ 上 $B^{*3}=0$。由 $U=U_0*(1_{n=1}+U_0^{*-1}*B)$ 逐系数有
$$
 \log_*U=\log_*U_0+U_0^{*-1}*B-\tfrac12 U_0^{*-2}*B*B .            \tag{3}
$$
若 $eab\in I,\ B(a)B(b)=1$，则 $e\le R/B_{\min}^2<B_{\min}$，故 $U_0^{*-2}(e)=(\mu*\mu)(e)$。近端 $\log_N e\in[.122,.142]+O(1/Z)$。令
$$
 Q(m)=-\tfrac12\!\!\sum_{\substack{eab=m\\ e\ {\rm selected}}}
   (\mu*\mu)(e) B(a)B(b),
$$
其中近端选全部 $e$，远端选 $e\le N^{.079}$。近端另定义
$$
 Q_1(m)=2\!\!\sum_{\substack{eab=m\\e,a\ {\rm prime}\\e\le N^{.156},\ a<B_{\min}}}
 B(b),
$$
远端令 $Q_1=0$。近端 $Q_1$ 中 $e\ge l/(B_{\min}X)>N^{.115}$。从 (1) 和 (2) 得 $\sum_{m\in I} (Q+Q_1)(m)(\log m)F(m)\ll W N^{-\nu}$。

将 [identity (4)–(5)](identity.md) 与 [spectral (1)](spectral.md) 的 Type I 估计合用，对实际 $F$ 可将素数和改写为
$$
 \sum_{\substack{p\in I\\p\ {\rm prime}}}(\log p)F(p)
  =\sum_{\substack{m\in I\\P^+(m)<X}}
       (\log_*U-Q-Q_1)(m)(\log m)F(m)+O_A(W/Z^A).                    \tag{4}
$$
此处两端的 (4) 都还依赖 Type I 的谱输入。所有新项的素因子仍小于 $X$。近端去掉了完整的二次层，远端去掉了其中一段。

具体检查相异三素数 $m=pqr$，$p<q<r<X$。因 $X^2<l$，任两颗的积均大于 $X$，故 $\log_*U$ 系数为 $6/3=2$。若 $q,r\ge B_{\min}$ 且 $p$ 在所选范围内，$Q$ 由 $a,b=q,r$ 的两种排列给出，$(\mu*\mu)(p)=-2$，故 $Q=2$。近端始终有 $q\ge\sqrt{l/X}>N^{.156}$，所以 $Q_1$ 在 $p\le N^{.156},\ q<B_{\min}\le r$ 时取值 $2$，其他时候为零。于是 (4) 的新系数在下列全部相异三素数上严格消失。

* 近端 $p\le N^{.156},\ B_{\min}\le r<X$。
* 远端 $p\le N^{.079},\ B_{\min}\le q<r<X$。

例如下表取前两颗素数指数，第三颗由 $l/(pq)<r\le R/(pq)$ 确定，末列容许 $O(1/Z)$。

|项|$\log_N p$|$\log_N q$|$\log_N r$|
|---|---|---|---|
|近端 $Q$|$(.128,.129)$|$(.343,.3435)$|$[.3445,.347]$|
|近端 $Q_1$|$(.145,.1455)$|$(.326,.3265)$|$[.345,.347]$|
|远端 $Q$|$(.073,.074)$|$(.461,.462)$|$[.4635,.466]$|

这些是固定开区，实际无符号 $\log m$ 总质量也为 $\gg W$。第三颗的区间长 $W/(pq)\gg (R/(pq))^{.65}$，故可用[短区间素数定理，参见 Koukoulopoulos (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 的模数 1 情形，再对 $p,q$ 用素数倒数和。较长区间可只取右侧一固定比例。本结论允许在四颗及更多素因子上改变余项权。**没有得到单独限制 $b$ 为素数时的消去，也没有估出 (4) 的全部余项。**

## 3　近端，把 $e$ 和模数的一部分一起平方

令 $\epsilon>0$ 为充分小的固定数。以下主项估计中 $\ll_*$ 允许 $N^{O(\epsilon)+o(1)}$，最终选择顺序见本节末。先按 [spectral §3](spectral.md) 光滑化窗口及 $b$ 的硬截点，宽度分别为 $WN^{-\epsilon}$ 和相对 $N^{-\epsilon}$，费用 $\ll WN^{-\epsilon+o(1)}$。这是在原始 $F$ 上按每个 $m$ 的分解数及每个边界 $b$ 的 $O(W/b+1)$ 个倍数计算的。二进分 $a,e,b$，自由的 $b$ 用光滑分割。

把 $e$ 唯一写成 $e_0 e'$，$e_0\mid N^\infty,\ (e',N)=1$。$e_0>N^{.0001}$ 全部可舍，因为
$$
 \sum_{e_0\mid N^\infty,\ e_0>N^{.0001}}\frac1{e_0}
 \le N^{-.00005}\prod_{p\mid N}(1-p^{-1/2})^{-1}=N^{-.00005+o(1)}
$$
且 $e_0\ll W$。其余 $e_0$ 各自固定，数目 $N^{o(1)}$，由对每个固定 $\rho>0$ 的 $N^{.0001\rho}\prod_{p\mid N}(1-p^{-\rho})^{-1}$ 界可知。把 $e_0$ 移入 $u=ae_0$，以下 $e$ 表示 $e'$，二者仍各带单变量权。取
$$
 u\asymp U_* =N^\alpha,\quad e\asymp E=N^\theta,\quad b\asymp B_*=N^\beta,\quad
 \alpha+\theta+\beta=h+O(1/Z).
$$
有 $.1149\le\theta\le.156,\ \beta\ge.338$，允许 $O(1/Z)$。

### 3.1　贪心分割与平方前的依赖关系

展开 $F$，每个 $s\mid v\mid n,\ v>L$ 的系数为 $c_n\mu(v/s)s/n$，条件 $s\mid N-ueb$。先在 $b$ 上 Poisson。零频按 $n,v,u,e$ 合并，利用
$$
 \sum_{s\mid v,\ (s,ue)=1}\mu(v/s)=\mu(v)1_{v\mid ue}
$$
及 $ue$ 的约数界得 $\ll_* W\sum_{v>L}v^{-2}\ll_* W/L$。非零频才使用下面的模数分离。

固定 $r_0=n/s$，外付 $1/r_0$。按 [spectral §2 (3)](spectral.md) 的实际支撑，仍在 $s$ 中的首标记 $P_{\rm mark}\le N^{.346+o(1)}$ 先放进 $d$。依次试放剩余的降序素因子，使乘入后始终 $d\le N^{\beta+\theta-.0005}$，拒绝者放进 $c$，于是 $s=cd$。首标记可放入是这里需要 $\theta$ 的原因。写
$$
 c\asymp C=N^\gamma,\qquad d\asymp P,\qquad V=CP=N^\sigma,\qquad
 J=\frac{U_* EV}{W}=N^\eta .
$$
最后一个被拒绝的素数 $p_i$ 满足旧 $d$ 乘 $p_i$ 大于阈值，旧 $c$ 乘旧 $d$ 乘 $p_i^2$ 至多 $N^{\delta+o(1)}$。若没有拒绝，$c=1$。故
$$
 \sigma-\beta-\theta+.0005\le\gamma\le\max(0,\delta-\beta-\theta+.0005)+o(1).
$$
在二进常数误差内有
$$
 z=\gamma+\theta\le\max(\theta,\delta-\beta+.0005)\le.157,\qquad
 \eta=\sigma-\beta+O(1/Z),\qquad z-\eta\ge.0005+O(1/Z).              \tag{5}
$$

沿用 [spectral §2](spectral.md) 的分离，先以原式绝对值舍去 $\omega(n)>\xi Z/\log Z$，费用 $W N^{-\xi/2+o(1)}$，零频同样可舍。其余按位置标明 $r_0,c,d$ 和是否在 $v$ 内。跨侧的 $O(1+\omega(n))$ 次大小比较用联合取值秩的有限 Fourier 展开，各付 $O(\log N)$，总付 $N^{C_0\xi+o(1)}$。新贪心阈值在本盒已固定，比较次数不变。得到 $c,d$ 的单变量权，单项允许 $(c,d)>1$。必须保留 $c$ 与 $N$ 互素。

另对所有可能素数独立公平染红或蓝，限制 $e$ 只含红素数、$c,d$ 只含蓝素数，乘 $2^{\omega(e)+\omega(c)+\omega(d)}$ 后平均。这在**分离前**恰好给出 $(e,s)=1$ 的指示，因原来 $(c,d)=1$，代价 $N^{o(1)}$。可对每个固定染色分别估计。扩充 $d$ 之时会丢掉蓝色限制，故还要在内层显式保留 $(e,d)=1$。

固定积分变量 $t\in I$，非零频的单项为
$$
 \frac1{uecd}\,\psi(t)\,w(t/(ueB_*))
 \,\mathrm e\left(\frac{jN\overline{ue}}{cd}-\frac{jt}{uecd}\right),
 \qquad 1\le |j|\ll JN^{2\epsilon}.                                  \tag{6}
$$
这里 $\mathrm e(y)=\exp(2\pi i y)$，$\psi$ 含窗口和对数，$w$ 是有界变差的 $b$ 截断。积分尾在分离前由分部积分舍去，频率截点只依赖本盒尺度。固定 $t$ 后用 Stieltjes 积分把 $w$ 写为 $ue\le y$ 一类比较，再对 $u,y/e$ 做秩分离，代价 $O(\log N)$。这样 $u,e$ 的权分离，不必对 $t$ 再作离散近似。

吸收有界的比例因子 $U_*/u,E/e,C/c,P/d$。在 $u,d$ 上用 Cauchy，取二进非负光滑上包 $f,g$。固定分离项后原和除以 $W$ 再平方，至多以下量乘 $N^{o(1)}$，对 $t$ 取上确界，
$$
 \frac1{U_* P E^2 C^2}\sum_{u,d} f(u/U_*)g(d/P)
 \left|\sum_{\substack{c,e,j\\(u,cd)=(e,d)=1}} w_c w'_e
  \mathrm e\left(\frac{jN\overline{ue}}{cd}-\frac{jt}{uecd}\right)
 \right|^2 .                                                       \tag{7}
$$
这里扩大了非负平方的范围。$c,e$ 仍受原来的单侧限制，$u,d$ 已无外层算术权。

### 3.2　双公因子，先平均零频

平方后对两份 $c,e$ 设
$$
 (c_1,c_2)\asymp G,\quad (e_1,e_2)\asymp H_*,\qquad
 q=[c_1,c_2]\asymp C^2/G,\qquad D_*=[e_1,e_2]\asymp E^2/H_*.
$$
同层至多 $O(C^2 E^2/(G H_*))$ 对。染色给出 $(q,D_*)=1$，且 $(N,qD_*)=1$，内层还给出 $(d,D_*)=1$。频率合并为
$$
 k=j_1\frac{q}{c_1}\frac{D_*}{e_1}-j_2\frac{q}{c_2}\frac{D_*}{e_2},
 \qquad |k|\ll_* K=\frac{JCE}{G H_*}.
$$
两乘数互素，各自 $\asymp CE/(G H_*)$。每个 $k$ 的重数 $B_0\ll_* 1+JG H_* /(CE)\ll_* G H_*$。$k=0$ 时没有常数项，因 $j_i$ 均非零。于是 (7) 的零差费用 $\ll_* J/(CE)$，用 (5)。

$k\ne0$ 时相位合成
$\mathrm e((Nk\overline{D_*}\bar u-tk/(D_*u))/(dq))$，保留 $(u,dq)=1$。定义 $S(m,n;b)=\sum_{w\bmod b}^*\mathrm e((m\bar w+n w)/b)$。对 $u$ 作 Poisson 并除以 $U_*$ 得
$$
 \sum_{j'\in\mathbb Z}\frac{S(Nk\overline{D_*},j';dq)}{dq}
 \int f(y)\mathrm e\left(-\frac{tk/(D_* U_* y)+j'U_*y}{dq}\right)dy.  \tag{8}
$$
$j'=0$ 时用 Ramanujan 界 $(d,Nk)(q,k)$。先用 $\sum_{d\asymp P}(d,Nk)\ll_*P$，再用 $\sum_{0<|k|\ll_*K}(q,k)\ll_*K$，二者皆由按约数计非零倍数。乘回对数和 (7) 除数的合计为
$$
 \ll_* \frac{B_0 K}{G H_* P q}
 \ll_* \frac{J E}{V H_*}.
$$
指数 $\le\theta-\beta\le-.182$。这里若逐个用 $(q,k)\le |k|$ 将不足以闭合。

### 3.3　异尖点与平方归一

固定 $c_i,e_i$，取 $|k|\asymp K',\ |j'|\asymp L''$ 的非零频段。由
$$
 K\asymp \frac{U_*D_*Pq}{W},\qquad
 K'\ll_* K,\qquad L''\ll_* Pq/U_*,
$$
(8) 两个实相位的尺度都 $\ll_*1$，因为 $t\asymp W$，第二个截点由分部积分得到。取层 $\mathfrak q=D_*q$ 和
$$
 Y_*=\frac{\sqrt{N K' L''}}{P q\sqrt{D_*}},\qquad
 T^2=\max(1,Y_*^2)\ll_* N^{1-h}.
$$
采用 [Pascadi 引理 3.2、命题 3.5](https://doi.org/10.1017/fmp.2026.10025)，亦见 [ReflectionKuz (K8)](../pulse/ReflectionKuz.md)。恰好遍历 $(d,D_*)=1$ 的全部 $d$，不要求 $(d,q)=1$，且
$$
 \frac{S(Nk\overline{D_*},j';dq)}{dq}
 =\sqrt{D_*}\,
  \frac{S_{\infty,1/q}(Nk,j';dq\sqrt{D_*})}{dq\sqrt{D_*}}.
$$
负 $k$ 先同时反转两指标。将 $d/P$ 用 $4\pi\sqrt{N|kj'|}/(dq\sqrt{D_*}Y_*)$ 和两侧尺度化变量表示。包含 $g$ 在内的积分权对这三个变量的各固定阶导数均为 $N^{O(\epsilon)+o(1)}$。在紧盒上加光滑截断后 Fourier 分离，绝对系数和仍为这一量，容许为 Bessel 变换多取固定阶导数。$d$ 只通过 Kuznetsov 变量出现。$k$ 侧的频率重数并入数列，二范数 $\ll_*B_0\sqrt{K'}$。

[Detuned (D3)](../pulse/Detuned.md) 的缓变情形给 $1/Y_*$ 及谱长 $T$，小 $Y_*$ 含例外谱也可用此粗界。用 [Spectrum (S7)](../pulse/Spectrum.md)，层 $\mathfrak q$ 与 $N$ 互素，$1/q$ 是允许的 Atkin–Lehner 尖点。此时 (8) 对 $d,k,j'$ 的总和在乘回除数前至多
$$
 \ll_* \sqrt{D_*}\,\frac{B_0\sqrt{K'L''}}{Y_*}
  \left(T^2+\frac{\sqrt N}{\mathfrak q}\right)^{1/2}
  \left(T^2+\frac{K'L''}{\mathfrak q}\right)^{1/2}.                  \tag{9}
$$
由于 $K'L''/\mathfrak q=Y_*^2 P^2 q/N\ll Y_*^2 N^{2\delta-1}$，末因子 $\ll T$。用 $\sqrt{K'L''}/Y_*=Pq\sqrt{D_*}/\sqrt N$，再乘 $1/(P G H_*)$，由 $B_0\ll_* G H_*$ 得
$$
 \ll_* \frac{\mathfrak q}{\sqrt N}
   \left(T^2+\frac{\sqrt N}{\mathfrak q}\right)^{1/2}T.
$$
此式随层递增，$\mathfrak q\ll N^{2z}$，故相对 $W^2$ 的指数至多
$$
 \max(2z+.5-h,\ z+.25-.5h)\le -.0015 .
$$
平方根前还要与 (5) 的 $-.0005$ 及零频比较。先取 $\epsilon$ 充分小，再取 $\xi$ 充分小，使各种 $O(\epsilon)$ 和分离代价小于开方后的固定余量。光滑化、舍去大 $\omega$ 与大 $e_0$ 都在此代价外单计。得到 (1)。

## 4　远端，两次 Poisson 后合并乘积频率

本节不要求 Rosser 模数能分离。硬边界 $a,b$ 的相对过渡宽均取 $N^{-\epsilon}$，按 $a$ 或 $b$ 的边界倍数计，代价 $W N^{-\epsilon+o(1)}$，因两者均远小于 $W$。窗口用支撑在 $I$ 内的光滑 $\psi$，含对数，过渡宽 $W N^{-\epsilon}$，费用同阶。再按 $a\asymp A,b\asymp B_*,e\asymp E=N^\theta$ 二进分割，$AB_*E\asymp R$。下文 $T_0=R/W\asymp N^\tau$。

### 4.1　包括非单位频率的完整变换

固定 $v\asymp V,\ f=(e,v),\ q=v/f$，于是 $(q,efN)=1$。局部有 $K_v(N-eab)=\mu(f)K_q(N-eab)/f$。对任意整数 $j,k$ 成立
$$
 \sum_{a,b\bmod q} K_q(N-eab)\mathrm e((ja+kb)/q)
 = S(N,jk\bar e;q).                                                 \tag{10}
$$
直接用 $K_q(y)=q^{-1}\sum_{u\bmod q}^*\mathrm e(uy/q)$，先对 $a$ 求和锁定 $b\equiv j\overline{ue}\pmod q$。这也包括两个频率同时被某个 $p\mid q$ 整除的情形，不能换成未扣均值的同余指示。

令 $w_1,w_2$ 表示两个光滑二进截断，各固定阶导数 $\ll_i N^{i\epsilon}$。对 $a,b$ 双 Poisson，再以 $a=Ay,\ t=eab$ 代换，得到固定 $v,e$ 时的和，略去外权 $A_v\beta_e$，
$$
 \frac{\mu(f)}{f q^2 e}\sum_{j,k\in\mathbb Z} S(N,jk\bar e;q)
 \int_I\psi(t)\int_0^\infty w_1(y)w_2\!\left(\frac{t}{eAB_*y}\right)
 \mathrm e\!\left(-\frac{jAy+k t/(eAy)}q\right)\frac{dy}{y}\,dt.     \tag{11}
$$
在换元前按 $a/A,b/B_*$ 任一坐标分部积分，导数每阶至多损失 $O(T_0 N^\epsilon)$，支撑面积 $O(1/T_0)$。故可限
$$
 |j|A/q,\ |k|B_*/q\ll T_0 N^{2\epsilon}.
$$
尾部取足够高固定阶即任意幂小。(11) 在 $jk=0$ 时 $S(N,0;q)=\mu(q)$。每个 $f$ 下 $q\asymp V/f$ 至多 $O(V/f)$ 种，$e$ 至多 $O(E/f)$ 种。除以 $W$ 后轴项总费
$$
 \ll_*\sum_{f\le 2E}\frac{1}{f V}
 \left(1+\frac{V T_0}{f\min(A,B_*)}\right)
 \ll_* \frac1L+\frac{T_0}{\min(A,B_*)}.
$$

### 4.2　驻相与一个长的整数变量

以下固定 $t\in I$。两实频率都 $\ll N^{O(\epsilon)}$ 的段由 [Weil 界，参见 Pascadi 引理 2.4](https://arxiv.org/pdf/2611.34917#page=7) $|S(N,jk\bar e;q)|\ll_*\sqrt q$ 即可。非零整数对至多 $\ll_*q^2/(AB_*)$，所以对 $v,e$ 求和并除以 $W$ 的总费为
$$
 \ll_*\sum_f \frac{V^{3/2}E}{f^{7/2}R}\ll_* N^{1.5\delta+\theta-x}.
$$
若较大的实频率超过 $N^{C\epsilon}$，其中 $C$ 取充分大的固定常数，只有同号且两者尺度可比时需要保留，否则 $y$ 上反复分部积分即可。分段取
$$
 |j|A/q\asymp |k|B_*/q\asymp Z_*,\qquad
 n=|jk|\asymp M=\frac{Z_*^2 q^2 E}{R}.
$$
只有 $M\gg1$ 的段有贡献，且
$$
 M/q \ll_* N^{2\tau+\delta+\theta-x}\le N^{-.165+O(\epsilon)+o(1)}.
$$
尺度化时令 $y_0=\sqrt{t|k|/(e A^2|j|)}\asymp1$，写 $y=y_0 u$。取出
$$
 \mathrm e\left(-\operatorname{sgn}(j)\frac{2\sqrt{nt/e}}q\right)
$$
后，余下实相位等于常数乘 $(\sqrt u-1/\sqrt u)^2$，常数绝对值 $\asymp Z_*$。与 [spectral §5](spectral.md) 的实相位计算相同，余下振幅及其关于 $e/E,jA/(qZ_*),k B_* /(qZ_*)$ 的各固定阶导数均 $\ll_*Z_*^{-1/2}$。具体地，用 $w=\sqrt u-1/\sqrt u$，在 $|w|\le Z_*^{-1/2}$ 直接估计，每次参数微分产生的 $O(Z_*w^2)$ 有界。其余按 $|w|$ 二进分段，分部积分次数取大于参数微分次数，支付光滑权的 $N^{O(\epsilon)}$ 损失。

固定 $q,t$ 后在紧盒上 Fourier 分离，取出 $Z_*^{-1/2}$。$j,k$ 的单变量权按乘积合并为 $y_n$，模长 $\ll_*1$，因为每个 $n$ 只有约数次表示。$e$ 侧权不依赖 $n$。用 $\mathrm{Kl}_q(a)=S(1,a;q)/\sqrt q$，(11) 剩下的双线性和是
$$
 \mathcal B=\sum_{n\asymp M}y_n
 \sum_{\substack{e\asymp E\\ f\mid e,\ (e,q)=1}}
 z_e\,\mathrm{Kl}_q(Nn\bar e)
   \mathrm e\left(\pm\frac{2\sqrt{nt/e}}q\right).                    \tag{12}
$$
这里 $S(N,n\bar e;q)=\sqrt q\,\mathrm{Kl}_q(N n\bar e)$，$E/e$ 已并入 $z_e$。固定 $q$ 先估计，不要求 Fourier 系数对不同的 $q$ 相同。

### 4.3　带实相位的完整相关

对单位 $a,a'$ 与任意 $r$ 有
$$
 \left|\sum_{n\bmod q}
 \mathrm{Kl}_q(an)\overline{\mathrm{Kl}_q(a'n)}
 \mathrm e(rn/q)\right|\ll_* \sqrt{q(q,a-a')}.                      \tag{13}
$$
证明时先展开 Kloosterman 和并对 $n$ 正交，得到
$\sum_{u,v\bmod q}^*\mathrm e((\bar u-\bar v)/q)1_{au-a'v+r\equiv0}$。
因 $q$ 平方自由，逐素数 $p\mid q$ 作 CRT。每个局部加法特征有一个非零乘数。$p\mid r$ 时是 Ramanujan 和，模长至多 $(p,a-a')$。否则令 $w=au/(au+r)$，则 $w\notin\{0,1\}$ 且
$$
 \bar u-\bar v=(a/w+a'w-a-a')/r\pmod p.
$$
所求为 Kloosterman 和少一项，Weil 界给 $2\sqrt p+1$。相乘得 (13)。

将 $[E,2E)$ 等分为 $J_0=\lceil N^\lambda\rceil$ 箱，$\lambda=.040$，对箱和 $n$ 作 Cauchy。$e=e'$ 的对角用逐项 Weil 界。同箱 $e\ne e'$ 的实相位差写作 $\vartheta\sqrt{n/M}$，$|\vartheta|\ll Z_*/J_0$。记 $\Theta=1+|\vartheta|$，对任一子段 $\mathcal I\subset\{n\asymp M\}$，有
$$
 \frac1q\sum_{r\bmod q}
 \left|\sum_{n\in\mathcal I}
 \mathrm e\left(\vartheta\sqrt{n/M}+rn/q\right)\right|
 \ll_* \sqrt\Theta .                                                \tag{14}
$$
理由是 $M=o(q)$。当 $\Theta\gg M$ 时 Parseval 和 Cauchy 给 $O(\sqrt M)$。否则取代表元 $|r|\le q/2$，大于 $C_1 q\Theta/M$ 的频率用单调一阶导数检验给 $O(q/|r|)$，因为相位导数与最近整数的距离 $\gg |r|/q$。余下 $O(q\Theta/M)$ 个频率用 Parseval 和 Cauchy 即为 $O(\sqrt\Theta)$，包括 $r=0$。常数 $C_1$ 可取充分大。

用 (13) 与 (14) 完成 $n$，每个非对角至多
$\ll_* \sqrt{q(q,e-e')}(1+Z_*/J_0)^{1/2}$。固定 $e$ 后写 $e-e'=f b$，$0<|b|\ll E/(fJ_0)$，$(q,f)=1$。按约数计非零倍数，
$$
 \sum_{0<|b|\ll E/(fJ_0)}(q,b)^{1/2}\ll_* E/(fJ_0).
$$
没有端点加一项。令 $E_f=E/f$。由 Cauchy 及以上两类费用，
$$
 |\mathcal B|^2\ll_* J_0 M
  \left(M E_f+\frac{E_f^2}{J_0}\sqrt q(1+Z_*/J_0)^{1/2}\right).
$$
故
$$
 \frac{|\mathcal B|}{M E_f}\ll_*
 \sqrt{\frac{J_0 f}E}
  +\frac{q^{1/4}}{\sqrt M}(1+Z_*/J_0)^{1/4}.                        \tag{15}
$$

### 4.4　代回

固定 $f$ 后把 (15) 乘回 (11) 与驻相因子，除以 $W$ 后的尺度为
$$
 \frac{V}{f}\frac{\sqrt q}{f q^2 E}\frac{M E_f}{\sqrt{Z_*}}
 \asymp \frac{Z_*^{3/2} V^{3/2}E}{f^{7/2}R}.
$$
在 (15) 中第一项再付 $f^{1/2}$，第二项按 $q\asymp V/f$ 再付 $f^{3/4}$，均可绝对求和。各项随 $V,Z_*$ 递增，故用 $V\le N^\delta,\ Z_*\ll_* N^\tau$。定义
$$
 b_0=1.5h-.5x-1.5\delta\ge .059875.
$$
在 $\tau\ge.128>\lambda$ 下，最后两项的指数分别为
$$
 \tfrac12(\theta+\lambda)-b_0\le-.000375,\qquad
 \tfrac12(\theta-b_0)-\tfrac14\lambda\le-.0004375.
$$
取充分小的固定 $\epsilon$ 即得 (2)。若不合并乘积频率做 (12)，取逐项 Weil 界只会给 $\theta-b_0$，在表内的远端例子上为正。(15) 的参数要求为 $\theta+\lambda<2b_0$ 与 $\theta<b_0+\lambda/2$，本法在最短远端只到 $\theta<4b_0/3=.079833\ldots$。这只是这对估计的限制。

## 5　远端真实支撑再作一次模数平移

对实际 $F$，(2) 中 $N^{.079}$ 可换成 **$N^{.096}$**，同时可把 $B_{\min}$ 换为 **$N^{.427}$**。仍允许 $A_v$ 在[原始模数支撑](https://github.com/joodty/short-interval-chen/blob/main/PROGRESS-2026-12-14.zh.md#L1478)上任意取值。这里只用到每个 $v$ 除至多一个 $\le N^{.346+o(1)}$ 的素因子外，其余素因子全部 $\le N^{.095+o(1)}$。本节另用 [Fouvry、Kowalski、Michel，《A study in sums of products》推论 3.3](https://arxiv.org/pdf/1405.2293#page=18)。

**对 (4) 的改动。** 远端同时用上述新 $B_{\min}$ 与新截点定义 $B,U_0,Q$，仍令 $Q_1=0$。$B^{*3}=0$ 及 $R/B_{\min}^2<B_{\min}$ 不变。对 $p<q_1<r<X,\ p q_1 r\in I,\ p\le N^{.096}$，自动 $q_1>l/(N^{.096}X)\gg N^{.87125-.3475-.096}=N^{.42775}$，所以这些三素数在新式 (4) 中全部消失。新增区域例如
$$
 .091<\log_N p<.092,\qquad .451<\log_N q_1<.452,\qquad
 .4555+O(1/Z)<\log_N r<.458+O(1/Z).
$$
按第 2 节同样计数，固定前两颗并让第三颗落在整个窗口，仍有 $\gg W$ 的无符号对数质量。

### 5.1　取平移量

沿用 §4.1–4.2，包括 (12)，其中 $M/q\ll_* N^{-.148}$，轴项和小频段仍有充分余量。改取 $\lambda=.022,\ J_0=\lceil N^\lambda\rceil$，仍按 $e$ 分箱。记
$$
 u=\log_N q,\quad d_0=\log_N f,\quad \zeta=\log_N Z_*,\quad
 m_0=\log_N M=2\zeta+2u+\theta-x+O(1/Z).
$$
固定 $f$ 后，(12) 用平凡界 $M E_f$ 加回 §4.4 的因子，总费用相对 $W$ 的量级为
$$
 N^{P_0+o(1)} f^{-2},\qquad
 P_0=\tfrac32(\zeta+u)+\theta-x.                                    \tag{16}
$$
这里 $q\asymp V/f$，同一个二进段内的 $u$ 允许 $O(1/Z)$ 变化。以下仅须讨论 $P_0\ge-.0005$ 的段，忽略二进常数误差。由 $\theta\le.096,\ \zeta\le x-h+O(\epsilon)+o(1)$ 得
$$
 u\ge\tfrac23(x-\theta-.0005)-(x-h)-O(\epsilon)-o(1)>.473,\quad
 .30<m_0<.351.
$$
$u$ 的上限仍为 $.498+o(1)$。因此 $q=v/f$ 去掉可能的唯一大素因子后仍有指数大于 $.126$ 的乘积。依次乘小素因子直到达到 $N^{.101}$，得到
$$
 q=c Q_*,\qquad (c,Q_*)=1,\qquad .101\le \rho=\log_N c\le.197 .
$$
取 $H_0=\lfloor M/N^{.202}\rfloor$，则 $1\ll H_0,\ c H_0/M\le N^{-.005}$。这一步没有使用 $c$ 上的系数分离。

### 5.2　四个平移的 Kloosterman 和

在 (12) 的 Cauchy 后固定同箱 $e\ne e'$，令
$$
 T(n)=\mathrm{Kl}_q(Nn\bar e)\overline{\mathrm{Kl}_q(Nn\bar e')},
 \qquad S_0=\sum_{n\in\mathcal I}T(n)\mathrm e(F_0(n)),\qquad
 F_0(n)=\vartheta\sqrt{n/M},\quad |\vartheta|\ll Z_*/J_0 .
$$
$\mathcal I$ 是 $n\asymp M$ 的一个区间。按 CRT，$T(n)=T_c(n)T_{Q_*}(n)$，每个因子为对应模数的两个归一化 Kloosterman 和的乘积，自变量分别乘同一个单位。具体地，
$\mathrm{Kl}_{cQ_*}(a)=\mathrm{Kl}_c(a\overline{Q_*}^{\,2})\mathrm{Kl}_{Q_*}(a\bar c^{\,2})$。

把 $n$ 平移 $cj,\ 1\le j\le H_0$ 后连同区间指示一起平均，$T_c$ 不变。对外层 $n$ 用 Cauchy，支撑并长 $O(M)$，$T_c$ 用 Weil 界。展开平方后对角和非对角给
$$
 \frac{|S_0|^2}{M^2}\ll_*
 \frac1{H_0}+\frac1{M H_0}\sum_{1\le j\le H_0}
 \left|\sum_{n\in\mathcal I\cap(\mathcal I-cj)}
 T_{Q_*}(n+cj)\overline{T_{Q_*}(n)}
 \mathrm e(F_0(n+cj)-F_0(n))\right|.                                \tag{17}
$$
对 $p\mid Q_*$，若 $p\nmid j(e-e')$，局部四个自变量是
$$
 a n,\quad a'n,\quad a(n+cj),\quad a'(n+cj)
 \qquad(a,a'\ne0,\ a\ne a'\bmod p).
$$
这是四个两两不同的仿射变换。归一化二阶 Kloosterman 和为实数，所引推论 3.3 对任意线性加法扭曲给 $O(\sqrt p)$。其归一化的整体符号无碍，若零点定义不同，至多改动四项。$p\mid j(e-e')$ 时用平凡界 $O(p)$。CRT 后完整相关一致至多
$$
 \ll_*\sqrt{Q_*(Q_*,j(e-e'))}.
$$

令 $\Theta_*=1+Z_* cH_0/(J_0 M)$。差相位导数单调且 $\ll\Theta_*/M$，因为 $n\asymp M$。此处 $M$ 可能大于 $Q_*$，故 (14) 的右侧要改为
$$
 \ll_*\sqrt{\Theta_*}+ M/Q_* .                                     \tag{18}
$$
证明如下。零加法频率直接计 $M/Q_*$。远离零的频率 $|r|>C_1 Q_*\Theta_*/M$ 同 (14) 用一阶导数。余下非零频率的个数 $\ll Q_*\Theta_*/M$，没有加一项。若 $M\le Q_*$，同 (14) 用 Parseval。若 $M> Q_*$，普通 Parseval 可能损失，改用二阶导数。对每个 $j$ 令 $A_j=|\vartheta|cj/M$，则差相位二阶导数绝对值 $\asymp A_j/M^2$。在这一处把频率分界中的 $\Theta_*$ 细化为 $1+A_j$。若 $A_j\le1$，逐项用 $O(M)$。若 $A_j>1$，一阶导数绝对值小于 $\sqrt{A_j}/M$ 的部分长 $O(M/\sqrt{A_j})$，余下至多两段应用一阶导数检验同样给 $O(M/\sqrt{A_j})$，因为所有保留的频率的总相位导数都是 $o(1)$。这里 $\Theta_*\ll_*1+N^{.12875-.022-.005}\ll M$。合计得到 (18)。

将上述完整相关及 (18) 代入 (17)，再用
$\sum_{1\le j\le H_0}(Q_*,j)^{1/2}\ll_* H_0$，得
$$
 \frac{|S_0|^2}{M^2}\ll_*
 \frac1{H_0}+(Q_*,e-e')^{1/2}
 \left(\frac1{\sqrt{Q_*}}+\frac{\sqrt{Q_*}}M
 \sqrt{1+\frac{Z_*c}{J_0N^{.202}}}\right).
$$
按 §4.3 的非零差平均，$(Q_*,e-e')^{1/4}$ 不损幂，因 $(f,Q_*)=1$。故先开上式的平方根，再开 (12) 中 Cauchy 的平方根，得到
$$
 \frac{|\mathcal B|}{M E_f}\ll_*
 \sqrt{\frac{J_0 f}E}+
 \left(\frac1{H_0}+\frac1{\sqrt{Q_*}}+
       \frac{\sqrt{Q_*}}M\sqrt{1+\frac{Z_*c}{J_0N^{.202}}}\right)^{1/4}.
                                                                        \tag{19}
$$

### 5.3　有理端点

用 (16)，对角仍可按 $f^{-3/2}$ 求和，余项按 $f^{-2}$ 求和。下表列各项的总指数，不含 $O(\epsilon)+o(1)$。

|项|指数|上限|
|---|---|---:|
|同一 $e$|$P_0+(\lambda-\theta)/2$|$-.000875$|
|同一平移|$P_0-(m_0-.202)/4$|$-.000750$|
|整周期|$P_0-(u-\rho)/8$|$-.001500$|
|完成的常数项|$P_0+(u-\rho)/8-m_0/4$|$-.001625$|
|完成的相位项|$P_0+(u+\zeta-\lambda-.202)/8-m_0/4$|$-.00090625$|

每一项代入 $m_0$ 后随 $\zeta,u,\theta$ 递增，故取 $\zeta=x-h,\ u=.498,\ \theta=.096$，再取 $x=1,\ h=.87125$。$\rho$ 在线性项按相应端点取值。各严格余量足以吸收光滑化与 Fourier 分离损失。由此得到本节加强，仍不限制自由变量本身的素性。
