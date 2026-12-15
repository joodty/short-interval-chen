# 保留余积的三列估计及原始素数和的一个应用

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待独立审核

[四次曲线和格点引理](transfer.md) · [原三列变换](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) · [局部层论输入](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) · [原始素数和分解](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) · [数值和离散复算](transfer_moving_check.py)

## 1. 这一次结论用在哪里

近端 $R_{\rm win}\le H,\ H\ge N^{.817}$。用 [direct §1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的符号，$I$ 是给定的原始窗口，$W=|I|\asymp H$。对第 5 节的十九素因子盒 $\mathcal V$ 有以下**条件性纸面估计**，对每个充分大的偶数 $N$ 成立，某个 $\nu>0$ 固定。
$$
 \boxed{\quad
 \left|\sum_{p\in I,\ p\ {\rm prime}}(\log p)
             \sum_{v\in\mathcal V} A_v K_v(N-p)\right|
                \ll W N^{-\nu}.
 \quad}                                                            \tag{M1}
$$
$K_v(t)=\prod_{\ell\mid v,\ \ell\ {\rm prime}}(1_{\ell\mid t}-1/\ell)$，
$A_v=\sum_{v\mid n} c_n v/n$，$c_n$ 为原筛系数。$v$ 的指数在 $[.440981,.441019]$，$A_v$ 非零且 $\liminf\sum_{\mathcal V}1/v>0$。允许保留这族的所有**真素数**项，模数和在绝对值内。它超出 [direct §7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 指出的原 $(\mathrm{T3})$ 与双线性组合的 $.4403125$ 门槛。第 6 节还给出一个连续可分解族。**未覆盖全部分母，也未控制剩余分母的总常数，无法由此消除例外。**

前提包括 [原实际窗双线性估计 W2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/ReflectionWindow.md)、[Triple 的 T7–T9](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md)、[cross §3.1–3.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 的局部变换和相关估计。新部分用 [transfer §2](transfer.md) 的二阶 Kloosterman 四次相关，再将**余积的模 $b$ 剩余类**与首轮分组一起保留。首次非对角两模数的公共部分无须有任何最小素因子下界。末节另给远端移动窗的三自由因子实例，那个实例没有接到真素数。

## 2. 保留一个带任意权的余积

取三自由因子、一个余积 $e\asymp E=N^\sigma$ 的 [Triple (T1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md)。总乘积 $en_1n_2n_3\asymp X=N^x$，$U_1U_2U_3\asymp X/E$，窗长 $H=N^{h_*}$。单位群核 $M_q$ 如 [transfer (1)](transfer.md)，模数 $q=b c u y$ 奇且平方自由，与 $N$ 互素。$q,e$ 的权可联合任取，模长 $N^{o(1)}$。只须处理 $(q,e)=1$。每个模数在每个 Mellin 包内选一次分解，尺度
$$
 b\asymp B,\quad c\asymp C,\quad u\asymp U,\quad y\asymp Y,\qquad
 V=UY,\quad Q=BCV=N^d,\qquad N^s=V/B.
$$
允许 $u$ 合成。所有小写指数均以 $N$ 为底。对固定 Mellin 包设
$$
 \mathcal T=N^\lambda,\quad 0\le\lambda\le x-h_*+O(\epsilon),\qquad
 z=x-\sigma,\quad \rho=2(d+\lambda)-z,\quad M=Q^3\mathcal T^3/N^z,
$$
$$
 R=CV^2\mathcal T/M=N^{z-2(d+\lambda)+s},\qquad
 2D_1=3(d+\lambda)+s-2z.
$$
$R$ 在解析部分是频长，与窗口上端 $R_{\rm win}$ 无关。假定 $V\ge B,\ E\le Q$，记
$$
 \begin{aligned}
 \mathscr D&=\frac{N^{2\rho}\min(B,E)}{N^s E},\\
 P&=1+\frac{C U\mathcal T}{Y}\sqrt{\frac{BR}{U}}
                            +\sqrt{\frac{B C U\mathcal T}{Y}},\\
 \mathscr A&=\frac{BU}{R}
  +\frac{(1+B/U)(1+C^{1/4}\sqrt{B/R})P}{C^{1/4}U^{1/2}} .
 \end{aligned}
$$
按 [transfer](transfer.md) 用 $\ll_*$ 吸收 $N^{O(\epsilon)+o(1)}$。若 $Y/(B R/U)$ 有固定正幂余量，本包原和除以 $H$ 后记为 $\mathcal S$，则
$$
     \boxed{\quad |\mathcal S|^2
        \ll_* \mathscr D + N^{D_1}\min(1,\sqrt{\mathscr A}) .\quad}  \tag{M2}
$$
若无 $Y$ 的余量，第二项仍可用 $N^{D_1}$。这已足以支付 $D_1$ 严格为负的包，需同时有 $\mathscr D$ 省幂。忽略任意省幂的尾项。特别地，在 $E\ge B$ 时 $\mathscr D$ 省幂只要
$$
        4(d+\lambda)-2x+\sigma+\log_N B < s,
$$
逐个固定 $e$ 所需的下端则是 $4(d+\lambda)-2x+2\sigma$。

## 3. 首次平方及三个可分离因子

### 3.1 余积的分组

令 $w=u y$。如 [cross §2、§9](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md)，用 (T7) 写成
$$
  \frac{N^\rho}{B C V E M}
  \sum_{b,c,w,e} a_{b,c,w,e}\sum_n \beta_n
     \mathcal K_{bcw}(\pm n/e)\,
     {\rm e}\left(\mp\frac{3(Xn/e)^{1/3}}{bcw}\right).
$$
小包用相位 1，$n$ 支撑长 $\ll_* M$，其系数与模数、余积无关。先以
$$
            b,\ c,\ n,\ w\bmod b,\ e\bmod b
$$
为标签用 Cauchy。$b$ 上的核已固定且有约数型点值界。末两项标签数共 $O(B\min(B,E))$。$n$ 支撑补光滑上包，展开两份 $(w,e),(v,e')$，有 $w\equiv v,\ e\equiv e'\bmod b$。平方的外部归一化为
$$
        \frac{N^{2\rho} B\min(B,E)}{B C V^2 E^2},
$$
另对 $n$ 作 $1/M$ 的光滑平均。固定 $b$ 时满足后一同余的余积对数为 $O(E^2/\min(B,E))$，故估计非零频时可先固定每一对 $e,e'$，不再损失 $\min(B,E)$。

对 $n$ 作 Poisson。由 (T8)，零频必须 $w=v$，归一局部积至多
$O_*((cw,e-e')/(cw))$。固定 $e$ 后，相等项计 1；其余写 $e-e'=b l$，$0<|l|\ll E/B$。按 $d_0\mid cw,\ d_0\mid l$ 分组，总代价
$\ll_* E/(B C V)\ll1$，因为 $(b,cw)=1$。所以零频至多 $\ll_*\mathscr D$。

### 3.2 首次公共部分与非单位频率

记
$$
 g_0=(w,v),\quad g_u=(g_0,u),\quad g_y=g_0/g_u,\quad
 \widetilde w=\widetilde u\widetilde y=w/g_0,\quad
 \widetilde u=u/g_u,\quad \widetilde y=y/g_y,\quad
 \widetilde v=v/g_0,\quad c_1=c g_0.
$$
把 $g_0$ **并到公共模数**，即 $bcw=b c_1\widetilde w$，第二份同理。此时
$(\widetilde w,\widetilde v)=1$，且二者在模 $b$ 下仍同余。Poisson 周期为 $J_0=c_1\widetilde w\widetilde v$，尺度 $CV^2/g_0$。若非零频 $i$ 与 $\widetilde w\widetilde v$ 不互素，则局部均值为零。令
$$
       \eta=(i,c_1),\qquad i=\eta r,\qquad
       \widetilde c=c_1/\eta .
$$
在 $\ell\mid\eta$ 处，归一完整和由 (T8) 前的乘法正交精确给为
$$
 \sqrt\ell\left(1_{e\widetilde w^3=e'\widetilde v^3\bmod\ell}
                  -\frac1{\ell-1}\right).
$$
把指标在单位群上展开成乘法特征，绝对系数和为 1，第一份与第二份完全分离。连同常数修正，总共提出 $\ll_*\sqrt\eta$，其余并入两份模数权。这里的特征分离避免了在一侧对另一侧进行依赖于列的筛选。

令 $P_0=\pm N$。其余局部核正为 [transfer §3](transfer.md) 的式子，把 $c,u,y,v,i$ 换成 $\widetilde c,\widetilde u,\widetilde y,\widetilde v,r$，第一份的 $P_0$ 换为 $P_0/(\eta^3 e)$，第二份换为 $P_0/(\eta^3 e')$。例如在 $\ell\mid\widetilde w$ 上出现
$$
 L_{\widetilde w}\!\left(
  -\frac{P_0\widetilde v}{b^3 \widetilde c^2\eta^3 e r}\right).
$$
在 $\ell\mid\widetilde c$ 上的 $F_\ell$ 两个输入分别用第一份与第二份常数。这里 $\eta^3$ 来自 $c_1^2 i=\widetilde c^2\eta^3 r$。只在相应局部求逆。第一份无需假设 $e'$ 与 $\widetilde w$ 互素，第二份同理。

### 3.3 非零频的归一

新尺度为
$$
 \widetilde C=Cg_0/\eta,\quad
 \widetilde U=U/g_u,\quad \widetilde Y=Y/g_y,\quad
 \widetilde V=V/g_0,\quad \widetilde R=R/(g_0\eta).
$$
相位在 $n/M=t$ 上为 $\vartheta t^{1/3}$，其中
$$
 \vartheta=\pm\frac{3(XM)^{1/3}}{bc}
             \left(\frac1{e^{1/3}w}-\frac1{{e'}^{1/3}v}\right).
$$
它和归一变量的任意固定阶导数为 $O(\mathcal T)$。按 [cross §9.1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 的实驻相，频率集中于 $0<|r|\ll_*\widetilde R$，在 $|r|\asymp\widetilde R/L$ 处，Fourier 权为 $O_*(\sqrt{L/\mathcal T})$，对 $\widetilde w/\widetilde V,\widetilde v/\widetilde V$ 每求一次导数再花至多 $\mathcal T$。这是因为 Fourier 自变量 $rM/(\widetilde c\widetilde w\widetilde v)$ 的量级为 $\mathcal T/L$。若 $|\vartheta|$ 不小于该量的小常数倍，用二阶导数检验，其余情形可分部积分。小包同样适用。

固定 $b,c,e,e',g_0,g_u,\eta$。以
$$
 \frac{B}{\widetilde Y\widetilde V\widetilde R}
   \sum_{\widetilde v,\widetilde y,r}
$$
为新平均，把 Fourier 权乘 $\sqrt{\mathcal T}$ 后包含在内，另对 $\widetilde u$ 作 $1/\widetilde U$ 的平均。$g_u$、$\eta$ 的选择只损约数函数。相对于 $g_0=\eta=1$ 时的 $N^{D_1}$，固定标签的外因子为
$$
 \frac{\widetilde U\widetilde Y\widetilde V}{U Y V}
 \frac{\widetilde R}{R}\sqrt{g_0\eta}
          =g_0^{-5/2}\eta^{-1/2}.                                  \tag{M3}
$$
其中 $\sqrt{g_0}$ 来自 $J_0^{-1/2}$，$\sqrt\eta$ 来自零扭曲。尺度无变动时 $N^{D_1}=N^{2\rho}\sqrt{CV^2\mathcal T}/M$。新平均直接按点值界与 $\widetilde v\equiv\widetilde u\widetilde y\bmod b$ 计数至多 $\ll_*1+B/\widetilde V$，因为一层频长缩短 $L$，而归一 Fourier 权至多花 $\sqrt L$。由 $B\le V$，用 (M3) 可对全部 $g_0$ 求和，证明了 (M2) 第二项中较粗的 $N^{D_1}$ 界。

## 4. 第二次平方如何承受尺度变动

本节暂时去掉波浪号，把 (M3) 后的新平均记作 $\mathcal B$。以下允许 $V<B$、$U<B$，只用 $Y/(BR/U)$ 留正幂余量。这一条件经缩放只会变宽，因为 $\widetilde Y\widetilde U/(B\widetilde R)=\eta YU/(BR)$。则
$$
 |\mathcal B|^2\ll_*
 \frac{BU}{R}(1+B/V)
     +\frac{(1+B/U)(1+C^{1/4}\sqrt{B/R})P}{C^{1/4}U^{1/2}} .       \tag{M4}
$$

### 4.1 两处局部输入的伸缩

固定 $e,e'$ 后分别在每个频率层上平方。如 [transfer §3](transfer.md) 先固定 $v,r/y\bmod v$，单位标签以外把 $L_v$ 取零，外层对这两个参数用 Cauchy。$v$ 及其上的全部一变量权均可按点值界移出，原先特征对 $v$ 的限制也由此外移。正的平方中再补齐标签，把 $v$ 支撑扩大到所有与 $bcu$ 互素、处在光滑上包内的整数。第二份的列记为 $z_1,j$，第一份的频率改记为 $i$。仍有
$$
        v\mid y j-z_1 i,\qquad v\equiv u y\equiv u z_1\bmod b .
$$
保留 $(i,cuy)=(j,cuz_1)=1$ 及 $(v,yz_1)=1$，不再限制 $(v,ij)$。若 $y j=z_1 i$，分数已约分，所以 $y=z_1,i=j$。用 $O(1+V/B)$ 个 $v$，连同归一 Fourier 权平方的 $L$ 和列长 $R/L$，给出 (M4) 第一项。

对非对角继续用 [transfer (5)–(10)](transfer.md) 的 $g,a,a',h,A,f_c,f_u$ 等。简单素数 $\ell\mid u/f_u$ 处，两个二阶 Kloosterman 核只用第一份的相同单位倍数，故 [transfer (2)](transfer.md) 原样适用。在 $\ell\mid c/f_c$ 处，$F_\ell$ 第一输入倍数为 $\alpha=P_0/(\eta^3 e)$，第二输入倍数为 $\alpha'=P_0/(\eta^3 e')$。因此 [cross (9)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 中两处 $E_{\rm loc}^3$ 均换成 $(u g)^3 e/e'$；公共尺度用 $\alpha$。该稿 §3.2 只用三次根的几何集合，允许在 $\overline{\mathbb F}_\ell$ 内取任一非零三次根。特别是两个平方类根式的候选根集合和重根时的 $i'=\pm i$ 判别都不变。有限多个小素数可用点值界改动绝对常数。整个推导不要求 $e/e'$ 在基域为立方。

### 4.2 计数修正

按原记号 $T=R/L,\ g\asymp G,\ Y_0=Y/G,\ |h|\asymp T/(UGJ)$。非对角有 $G\ll_*R/U$，从而 $Y_0\gg B$ 有正幂余量。

1. 将行盒的边长改为 $Y_0/(J\mathcal T)$，仍使用宽 $O(T/J)$ 的短条。$v/V=(a j-a'i)/(h V)$ 对两个小盒归一坐标的导数为 $O(1/\mathcal T)$，足以支付 §3.3 的幅度导数。归一 Fourier 权除以 $\sqrt L$ 后可按行变量分离，绝对系数和 $\ll_*1$。行投影 [transfer (7)](transfer.md) 变为
$$
 \frac{\sqrt{\mathbb E_\theta\Delta_\theta}}J
 \ll_* 1+\frac{\sqrt{B R/U}\ C U\mathcal T\sqrt G}{Y}
                         +\sqrt{\frac{B C U\mathcal T G}{Y}}
 \ll \sqrt G\,P .
$$
2. $M_*=T(1+T/(AJ))\asymp T(1+UG/B)$。只需保留完整的 $1+$，在 [transfer (9)](transfer.md) 中 $n_0\le u$ 足够，末项 $u'\sqrt{c'}/M_*$ 也仍然可用 $M_*\gg TUG/B$。于是 $f_c^{1/4}\sqrt{P_{\rm col}}\ll 1+C^{1/4}\sqrt{B/T}$，其中 $P_{\rm col}$ 为 [transfer (10)](transfer.md) 的因子。此前的 $k=0$ 部分用约数界，每频层连同 $L$ 后耗费至多 $O_*(B/(G R))$。
3. 如 [transfer §5.3](transfer.md) 汇总，因 $M_*$ 加入常数项、平方中额外有 $L$，各档非对角绝对贡献至多
$$
 \ll_* \frac{1+B/(UG)}{\sqrt G\,L}\,
           \frac{(1+C^{1/4}\sqrt{BL/R})\sqrt G\,P}{C^{1/4}U^{1/2}} .
$$
用 $L\ge1$ 得到 (M4)。小幂伸缩由 $\ll_*$ 吸收。

### 4.3 换回原尺度

恢复波浪号，$V\ge B$ 指原尺度。比较 (M4) 和 (M2) 的 $\mathscr A$。第一项的倍率至多 $O(g_y\eta g_0)\le O(g_0^2\eta)$。第二项的各倍率分别至多
$$
 \begin{array}{c|c}
  C^{-1/4}U^{-1/2} & g_u^{1/4}g_y^{-1/4}\eta^{1/4}\\
  1+B/U & g_u\\
  1+C^{1/4}\sqrt{B/R} & g_0^{3/4}\eta^{1/4}\\
  P & g_y^{3/2}
 \end{array}
$$
其中 $P$ 的两个非常数项实际倍率分别为 $g_y^{3/2}\eta^{-3/2}$ 和 $g_y\eta^{-1/2}$。总倍率至多 $g_0^2\eta^{1/2}$。故新平均绝对值至多 $\ll_*g_0\sqrt\eta\sqrt{\mathscr A}$。代入 (M3) 后只须累加 $\sum_{g_0\ge1}g_0^{-3/2}$，得到 (M2)。这一步允许模数含任意小素因子。

## 5. 一个由真素数构成的完整应用

### 5.1 指数盒与原权

以下表列数字均以 $10^{-6}$ 为单位。$v$ 由十九颗不同素数构成，从大到小的指数中心为
$$
\begin{gathered}
 26200,\ 26175,\ 25946,\ 25568,\ 25316,\ 24411,\ 24373,\
 24000,\ 23983,\ 23798,\\
 23531,\ 22844,\ 21847,\ 21501,\ 21479,\ 21002,\ 20218,\ 19837,\ 18971 .
\end{gathered}
$$
每个坐标独立允许误差 $\pm1$，要求 $(v,N)=1$。均为普通筛素数。总和 $441000\pm19$。每个偶前缀加两倍当位指数都小于 $494500$，最小余量 $32777$。总和加三倍最小指数超过 $494500$ 至少 $3391$。所以 [direct §1.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的上筛均值论证适用，$-A_v\gg\mathfrak S(N)/\log N$。各小段的素数倒数和趋于正数，删去整除 $N$ 的素数不改变极限。

沿用 [direct §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的完整步骤。先在真素数上用
$K_v(N-p)=\sum_{qw=v}M_q(p)/(w\varphi(w))$，丢掉 $w>N^\xi$ 的点值尾。本节例子可取 $\xi<.018$，所以只保留 $w=1$。再把素数对数权换成 $\Lambda$，以 $k=12$ 作 Heath–Brown 有限卷积。令
$$
  x=h_*=\log_N H,\qquad T_0=.315270,\qquad
  T_{\rm cut}=T_0 x/.817,\qquad \sigma_{\max}(x)=(3T_{\rm cut}-x)/2 .
$$
有 $x/3<T_{\rm cut}<2x/5$，$T_{\rm cut}+d<h_*$ 有固定余量。一个自由变量长达 $N^{x-T_{\rm cut}}$ 的情形按完整均值消去。存在乘积子集指数在 $[T_{\rm cut},x-T_{\rm cut}]$ 时用 §5.2。其余情形恰好有三个自由变量超过 $N^{x-2T_{\rm cut}}$，余积指数 $\sigma\le \sigma_{\max}(x)+o(1)$，用 §5.3。该划分按原卷积变量的层选取，独立于模数和频率。

### 5.2 双线性区间的覆盖

按 [direct (3)、(6)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的 $X_0,Y_0$ 和两份释放因子，短边截在 $a_c\in[315270,408500]$ 即可。此处的 $X_0,Y_0$ 与三列变换的 $b,c,u,y$ 无关。下表数字为素因子的位置，$X_0$ 是 $Y_0$ 的补集，空列用单位因子。所有端点按 direct (6) 的保守取整，但安全余量取 $15$。

|短边闭区间|$Y_0$|第一份|第二份|
|:--|:--|:--|:--|
|315224–315412|10,14,15,17,18,19|10,15,17|1（单位）|
|315394–315933|12,14,15,16,18,19|12,14,15|1（单位）|
|315701–316931|10,14,16,17,18,19|10,14,16|1（单位）|
|316922–317665|1,2,3,4,17|3,4,17|1（单位）|
|317639–321967|1,2,7,10,12|7,10,12|1（单位）|
|321890–335140|1,2,3,13,19|1,2,3|1（单位）|
|334210–356986|3,13,17,18,19|3,13,17,18|1（单位）|
|356945–389816|10,15,18,19|10,15,18,19|19|
|388657–428335|1,2|1,2|1,2|

选择包含当前短边的第一行即可。原筛阈值、排序和跨因子互素分离按 [direct §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的有限比较与染色步骤。W2 的使用仍以上游谱估计成立为条件。

### 5.3 三自由因子及余积

$b$ 取第 1 位，$u$ 取第 2 位，$c$ 取第 $4,6,7,13,17,18,19$ 位，$y$ 取余下十位。各尺度的指数为
$$
 \log_N(B,C,U,Y)=10^{-6}
      (26200\pm1,\ 155225\pm7,\ 26175\pm1,\ 233400\pm10).
$$
$\lambda=0$，$x$ 在 $[.817,1]$ 内，$0\le\sigma\le\sigma_{\max}(x)$。在最短端点 $\sigma_{\max}=.064405$，有
$7d-4x+3\sigma_{\max}\ge .012082$。因而原 (T3) 即使允许任意实数分解也不提供这个盒的上界。

用 (M2)，首对角中 $\min(B,E)$ 可直接上包为 $B$。在参数域的 $64$ 个顶点逐个验算得
$$
 \mathscr D\le N^{-.012703},\qquad
 N^{2D_1}BU/R\le N^{-.000313},\qquad
 N^{2D_1}\frac{(1+B/U)(1+C^{1/4}\sqrt{B/R})P}{C^{1/4}U^{1/2}}
           \ll N^{-.000619}.
$$
这些费用取指数后均为有限个仿射函数的最大值，因而顶点检验足够。这里只给理论指数，不含二进和光滑尾的任意小幂。还有一个分支条件须核实。$2D_1<-.000020$ 时直接用较粗的 (M2)。否则
$$
 \log_N R\le (3s-d-\lambda+.000020)/2.
$$
故 $Y/(B R/U)$ 至少有 $.103798$ 的指数余量。现在先选择所有几何余量，再选光滑宽度、有限比较开销及 $N^{O(\epsilon)}$ 中的 $\epsilon$ 充分小，得到 (M1)。

## 6. 四堆可分解族

设 $L<v\le N^{.441}$，允许一颗原筛标记，若有则指数 $p_0\le .23339$。其余素因子降序指数为 $p_1,\dots,p_k$，满足
$$
             3p_i\le \sum_{j>i} p_j+4\cdot10^{-6}.                  \tag{M5}
$$
这组模数同样可用 (M1)。它与旧三堆族在支撑上不同，保留旧族须分开处理。

三自由因子用四堆目标
$$
        (.026200,\ d-.285775,\ .026175,\ .233400),\qquad
        d=\log_N v.
$$
先把标记放入末堆，其他素数每次放入剩余容量最大的堆。放入前最大余量至少 $(p_i+\sum_{j>i}p_j)/4$，故各堆完毕后的误差在 $[-3,1]\cdot10^{-6}$ 内。把误差对称扩大至 $\pm 3\cdot10^{-6}$，并取 $d$ 两端 $.40849,.441$，如 §5.3 复算，三个余量至少 $.012722,.000344,.000647$，分支条件余量至少 $.087543$。

双线性部分用 [direct §4.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 的三堆目标，(M5) 蕴含该文较弱的后缀条件。事实上 $2p_i\le(2/3)\sum_{j>i}p_j+(8/3)\cdot10^{-6}$。仍取 $T_0=.315270$，则 $Q$ 的上包为 $.316571$，$Q-(b_{\rm bil}-a_{\rm bil})$ 上包为 $.130111$，(3) 末式上包为 $-.000429$。其余条件由相同的三堆误差得到。对两种分解都在 $v$ 上预先分堆，换核后删除 $w\mid v,\ w\le N^\xi$ 的因子时，各堆指数下降不超过 $\xi$。按余量选取足够小的 $\xi$。大 $w$ 用点值尾部。分离时的后缀比较仅增加线性阈值测试，四堆分配仅用于允许任意模数权的三列输入。由 [direct §3、§6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 即得结论。

## 7. 远端可用的一个移动窗实例

$\sigma=0,\ .87125\le h_*\le x\le1$。取五颗不同素数，指数中心按降序为
$$
    10^{-6}(299200,\ 60000,\ 52000,\ 18600,\ 18200)
$$
每颗允许误差 $\pm10^{-6}$。依次分给 $y,u,b,c,c$。第一颗是原筛标记。对 $\delta=.498$，偶前缀的最小余量 $.018796$，总和加三倍最小指数超过 $\delta$ 至少 $.004592$，故原投影权非零。这里的 $d=.448000\pm.000005$。在 $x=1,\lambda=.12875$ 处有 $7(d+\lambda)-4x\ge .037215$，原 (T3) 的开口为空。

取 (M2) 中 $\min(B,E)=1$。验算 $16$ 个尺度顶点与 $(x,\lambda)$ 的三个顶点 $(.87125,0),(1,0),(1,.12875)$，得到 (M2) 首对角、第二对角、混合项在 §5.3 相同归一化下的指数余量分别为 $.000181,.004223,.001735$，分支条件余量至少 $.070388$。于是对该族在全部远端窗口得到 [transfer (1)](transfer.md) 的三自由因子估计。这里没有对三个变量施加素性，也没有为该族验证远端 W2。这个结论不能当成 (M1) 的远端版本。

运行 `python -I -B -X utf8 transfer_moving_check.py` 可复核表内端点和全部指数盒。程序检查的是上述有限不等式，不核验原谱输入、层论和无穷渐近。
