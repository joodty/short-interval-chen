# 逐目标双线性估计中的单变量完成

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026-12-14。本文只处理大模数逐目标分布的一部分区间。命题、常数和例子都是本地研究记录。该方法仍有一段高导子区间未覆盖，尚未得到原题的逐目标下界。

## 1　适用条件

沿用 [Aster 0.9145 稿 §3](../9145.md) 及 [SoloArithmetic §4](SoloArithmetic.md) 的记号。关键变动在第二次 Cauchy 之后。保留算术变量 $n$ 的完整长度，同时利用来自变动模数因子的逆元相位。即使共同素数对应的相位退化，也可通过周期缩短或约数平均支付。可让两份模数中的因子同时变动。此处无需假定上筛系数分离，也无需跨不同偶数作平均。

固定偶整数 $N$。$m\asymp M,\ n\asymp U,\ U\le M$，算术尺度 $MU\asymp N^\mu$，$U=N^\alpha$。实中心 $X\asymp MU$，乘积窗宽 $W\ll H$，$H\ll MU$。反射时 $\mu=1,\ X=N-L$。直筛时 $X=R$。设
$$
 N^{-\zeta}=\min(1,H/(MU)),\quad J=UN^{-\zeta}=N^a,\quad
 M'=MN^{-\zeta}=N^b,\quad r=a+b,\quad a\le b.
$$
尺度中常数倍因子视作 $O(1/\log N)$ 的指数误差。$H\asymp MJ\asymp M'U$。定义
$$
 M_q(w)=\prod_{p\mid q} 1_{p\nmid w}\left(1_{w\equiv N\bmod p}-\frac1{p-1}\right)
$$
并对奇平方自由 $q\le N,\ (q,N)=1$ 求和。对每个模数预选一次分解 $q=X_0Y_0$，$X_0\asymp N^x,\ Y_0\asymp Y=N^y,\ d=x+y$。允许仅对某个模数子集求和。对第一、第二份 $Y_0$ 可分别指定一个因子 $z_i\mid Y_0$，$z_i\asymp T_i=N^{t_i},\ i=1,2$。在第一次平方展开后，分开处理两种因子尺度的二进层。置 $T=T_1T_2=N^\tau$。应用中只需 $T_1=1,T_2=Y$ 或 $T_1=T_2=Y$，即取因子 1 或全体。

**主引理。** 假设 $x<a,\ y>0$，且置 $E_0=d+y-b$ 后有
$$
 E_0<\tau,\qquad 4E_0<d+y+\tau,\qquad
 4E_0+d+y+\tau+\zeta<2\alpha. \tag{P1}
$$
所有严格不等式留固定正余量。令 $F((mn-X)/H)$ 选出实际乘积窗 $X-W\le mn<X$（可调整端点），窗内均有 $1\le mn<N$。则存在 $\rho>0$，对任意 $|\alpha_m|,|\beta_n|,|\lambda_q|\le N^{o(1)}$，
$$
 S=\sum_{m,n}\alpha_m\beta_n F((mn-X)/H)\sum_q\lambda_q M_q(mn)
 \ll H N^{-\rho}. \tag{P2}
$$
取模数相位即给出逐目标的模数绝对和。算术权不得同时依赖模数。允许先对额外排序截断作有限 Fourier 分离，每个截断只损对数，具体表示见上述 Aster 稿式 (6) 后。

## 2　第一次平方及局部变换

可先把系数归一化到模不超过 1。对 $1\le w<N$，
$$
 \sum_{q\le N}|M_q(w)|\le\sum_{q\le N}\frac{(q,N-w)}{\varphi(q)}
 \le N^{o(1)},
$$
末步按公因子整除 $N-w$ 展开。每个 $w$ 有 $N^{o(1)}$ 种表示，故可向内用厚 $HN^{-\epsilon}$ 的过渡层平滑 $F$，总损失 $O((1+HN^{-\epsilon})N^{o(1)})$。若 $W$ 小于两倍厚度可直接结束。下文 $F$ 紧支撑，导数满足 $F^{(i)}\ll_i N^{i\epsilon}$。

展开
$$
 M_{X_0}(mn)=\sum_{t_0c=X_0}\frac{\mu_{\rm Mob}(t_0)}{\varphi(t_0)}
 1_{(mn,t_0)=1}1_{mn\equiv N\bmod c}.
$$
固定 $t_0$，写 $e=\log_N t_0,\ P=N^{x-e}$，将单位条件并入算术权。最后对 $1/\varphi(t_0)$ 求和只损对数。对 $(c,m)$ 用 Cauchy，外层 $O(PM)$，内平方和须相对于 $MJ^2/P$ 省幂。以固定光滑上包 $\psi(m/M)$ 延长非负平方和。展开得到 $n'=n+ck,\ |k|\ll J/P$，两份 $Y_0$ 记 $y_1,y_2$。取 $G=N^\eta,\ 0<\epsilon\ll\eta\ll y$。对角 $k=0$ 与 $g=(y_1,y_2)\ge G$ 的相对损失合计
$$
N^{o(1)}(P/J+G^{-1}).
$$
事实上固定 $c,m$ 后至多 $O(J/P)$ 个 $n$。对角两次模数求和均用点值界。大公因子时，固定 $n,y_1$，枚举 $g\mid y_1$，在原支撑上第二份的绝对和至多 $N^{o(1)}(g,N-mn-mck)/g$。非零项必有 $(mc,g)=1$，故 $k$ 和至多 $N^{o(1)}(1+J/(Pg))$，再对 $y_1$ 用点值界即可。

对 $g<G$ 的项，以 $q'=cy_1y_2/g$ 为周期沿 $m$ 作 Poisson。令
$$
 E=d+y-b-e,\quad H_0=PY^2/M'=N^E,\quad e_{\mathbb R}(v)=\exp(2\pi i v).
$$
频率 $j$ 的连续权为
$$
 \frac{M'}{q'}e_{\mathbb R}(-jX/(q'n))B_j(n/U),
\quad
 B_j(n/U)=\frac{H}{nM'}\int
 \psi\left(\frac{X+Hu}{Mn}\right)
 F(u)\overline{F\left(u+\frac{ck(X+Hu)}{Hn}\right)}
 e_{\mathbb R}\left(-\frac{jHu}{q'n}\right)\,du.
$$
由于 $|ck|\ll J$，对 $u$ 分部积分可将频率限制到 $|j|\ll GH_0$，余项任意省幂。在此范围内 $|j|M'/q'\ll G^2$，对 $n/U$ 求 $i$ 次导数至多花 $N^{O_i(\eta+\epsilon)}$。

完整离散变换按正号 $e_{\mathbb R}(jm/q')$ 取。记 $e_p(v)=e_{\mathbb R}(v/p)$，模逆元仅在单位上使用。

* $p\mid c$ 给出 $1_{p\nmid n}e_p(jN\overline{q'/p}\bar n)$。
* $p\mid y_1/g$ 在 $p\nmid j$ 时给出 $1_{p\nmid n}(e_p(jN\overline{q'/p}\bar n)+1/(p-1))$，在 $p\mid j$ 时为零。$p\mid y_2/g$ 同理，改用 $n'$。
* $p\mid g$ 时是两份中心化因子的乘积作完整变换，其模有绝对常数上界，可由每份的局部平方和至多 1 得到。

由于 $y\gg\eta$，得 $j\ne0$ 且 $(j,y_1y_2/g^2)=1$。若截频后无非零整数，仅有可忽略的尾部。

## 3　第二次平方和重合周期

写 $y_1=f_1z_1,\ y_2=f_2z_2$。把 $\beta_n\overline{\beta_{n'}}$ 留在外层。相对 $MJ^2/P$，$M'/q'$ 给出 $(UJY^2)^{-1}$ 再乘 $PY^2/q'\ll G$。以 $(c,k,n,g,f_1,f_2)$ 用 Cauchy，外层计数 $O(UJGY^2/T)$，故相对量的平方前因子为 $O(G/(UJY^2T))$。此时非负平方和可乘以 $n/U,n'/U$ 的光滑上包延至整段，去掉两份算术权。将内平方展开，得到 $y_3=f_1z_3,\ y_4=f_2z_4$，其中 $z_3\asymp T_1,\ z_4\asymp T_2$，且 $(y_3,y_4)=g$。两个频率分别记 $j_1,j_2$。置
$$
 v=z_1z_2,\quad w=z_3z_4,\quad B=f_1f_2,\quad Z=j_1w-j_2v,\quad
 \Delta=(v,w).
$$
两原周期 $q'_1=cBv/g,\ q'_2=cBw/g$ 均平方自由。共同完成周期取最小公倍数
$$
 D_*=\operatorname{lcm}(q'_1,q'_2)=\frac{cBvw}{g\Delta}
 \asymp\frac{P Y^2 T}{g\Delta}. \tag{P3}
$$
即使 $g$ 未整除 $B$，等式仍由 $g(q'_1,q'_2)=cB\Delta$ 成立。

若 $Z=0$，给定 $j_1,v$ 后，$j_2/w$ 的既约分数已定。因 $(j_2,w)\mid g^2$，剩余的 $j_2,w$ 至多 $G^2$ 种，每个 $w$ 的分解至多 $N^{o(1)}$ 种。对全部余项取平凡界，所得相对平方费用为 $N^{O(\eta)+o(1)}H_0/T$。

## 4　完整一维和及坏素数

若 $Z\ne0$，固定除 $n$ 之外的全部标签，剩下
$$
 \sum_n b(n/U)K(n)e_{\mathbb R}(\xi/n),\qquad
 \xi=X(j_2/q'_2-j_1/q'_1),\qquad |\xi|/U\ll G^2N^\zeta. \tag{P4}
$$
$b$ 为前面两个 $B_j$、光滑上包的积（第二份取共轭），$K$ 是周期 $D_*$ 的离散因子积。$PY^2/q'_i$ 可在固定标签后单独估计。

考察 $p\mid D_*,\ p\nmid g\Delta$。

1. 当 $p\mid cB$ 时，$p$ 不整除 $vw$。两份相位都在同一个极点，$p\mid cf_1$ 时是 $n$，$p\mid f_2$ 时是 $n+ck$。合并主相位的系数为
$$
 C_p=NgZ\,\overline{(cB/p)vw}\pmod p .
$$
$p\nmid Z$ 时非零。两份局部中心化常数造成的点值误差至多 $O(1/p)$。
2. 当 $p\mid vw$ 时，$p$ 只出现在一个变动因子上。该处的频率与 $p$ 互素，故相位是以 $n$ 或 $n+ck$ 为极点的逆元相位，系数非零，误差仍至多 $O(1/p)$。

因而除 $p\mid g\Delta$ 或 $p\mid(cB,Z)$ 外，每个局部完整线性扭曲和为 $O(\sqrt p)$。平移极点后这正是 [Weil 的 Kloosterman 和界，Harcos 讲义定理 1](https://users.renyi.hu/~gharcos/weil.pdf#page=1)。线性系数为零时，单位上的主和精确等于 $-1$。$O(1/p)$ 误差求和只花常数。其余素数平凡估计。由中国剩余定理，
$$
 \sup_{\ell\in\mathbb Z}\frac1{D_*}
 \left|\sum_{n\bmod D_*} K(n)e_{\mathbb R}(\ell n/D_*)\right|
 \ll N^{o(1)}D_*^{-1/2}\sqrt{g\Delta(cB,Z)}. \tag{P5}
$$
这里保留了 $\Delta$，没有默认两次展开产生的模数互素。

置 $\Lambda=1+|\xi|/U$，$b_*(u)=b(u)e_{\mathbb R}(\xi/(Uu))$。对 $|\ell|U/D_*\le C\Lambda$，若 $\Lambda\ge2$，相位二阶导数绝对值在固定紧正支撑上与 $\Lambda$ 同阶。删去一阶导数绝对值小于 $\sqrt\Lambda$ 的一段，其长 $O(\Lambda^{-1/2})$。其余部分分部积分一次，同得每个 Fourier 值至多 $N^{O(\eta+\epsilon)}\Lambda^{-1/2}$。若 $\Lambda<2$ 直接估计。外部取 $C$ 足够大，分部积分两次，得到 $N^{O(\eta+\epsilon)}(|\ell|U/D_*)^{-2}$。故
$$
 \sum_\ell|\widehat b_*(\ell U/D_*)|
 \ll N^{O(\eta+\epsilon)}(1+(D_*/U)N^{\zeta/2}).
$$
由 Poisson、(P3)、(P5)，(P4) 除以 $U$ 后至多
$$
 N^{O(\eta+\epsilon)+o(1)}\sqrt{(cf_1f_2,Z)}
 \left(\frac{\Delta}{\sqrt{P Y^2 T}}+
       \frac{\sqrt{P Y^2 T}N^{\zeta/2}}U\right). \tag{P6}
$$
第二项中的 $\Delta$ 完全抵消。第一项中的 $\Delta$ 可平均。

## 5　平均及费用

先取得 (P6) 的非负上界，才放宽标签范围。固定非零 $Z$ 后，$Z$ 不含 $c,f_1,f_2$。由
$$
 \sqrt{(cf_1f_2,Z)}\le\sqrt{(c,Z)}\sqrt{(f_1,Z)}\sqrt{(f_2,Z)},\qquad
 \sum_{l\asymp V}\sqrt{(l,Z)}\ll V\sum_{d\mid |Z|}d^{-1/2}\ll VN^{o(1)}
$$
可平均掉公因子，长度 $V=1$ 也有效。至于 $\Delta$，每个 $v,w$ 仅有约数个表示，且
$$
 \sum_{v,w\ll T}(v,w)\ll\sum_{d\ll T}d(T/d)^2\ll T^2\log(2T).
$$
全部计数与归一化（暂不计 (P6) 的括号）合为
$$
 \frac{G}{UJY^2T}\cdot G^2\cdot U\cdot\frac JP\cdot P\cdot G\cdot
 \frac{Y^2}T\cdot(TGH_0)^2=G^6H_0^2.
$$
故第二次平方后的总费用至多
$$
 N^{O(\eta+\epsilon)+o(1)}
 \left(\frac{H_0}T+
 \frac{H_0^2}{\sqrt{PY^2T}}+
 \frac{H_0^2\sqrt{PY^2T}N^{\zeta/2}}U\right). \tag{P7}
$$
三项分别要求 $E<\tau,\ 4E<d-e+y+\tau,\ 4E+d-e+y+\tau+\zeta<2\alpha$。各项以 $e=0$ 最严，正是 (P1)。先取足够小的 $\eta$，再取 $0<\epsilon\ll\eta$。开方，加入之前独立估计的对角和大公因子费用，再开方即得 (P2)。

## 6　筛层参数

假定已从具体筛权的分解得到
$$
 d\le D,\qquad x=d-y\le a-\delta,\qquad
 0<c_0\le y\le D-a+\delta
$$
且 $\delta,c_0$ 固定为正。分解能否做到需要另行核验，见 [SoloArithmetic §2.2 及 §4.3](SoloArithmetic.md)。以下给出只依赖上界的充分条件。

**一侧全取**，即 $\tau=y$。此时 $E_0<\tau$ 等价于 $d<b$。余下两式分别为 $3d+2y<4b,\ 5d+6y+\zeta<4b+2\alpha$。足够有
$$
 D<b,\qquad 5D+2\delta<4b+2a,\qquad
 11D+6\delta<4r+4a+\zeta . \tag{P8}
$$

**两侧全取**，即 $\tau=2y$。此时 $2y-E_0=b-x\ge b-a+\delta\ge\delta$。余下两式分别为 $3d+y<4b,\ 5d+7y+\zeta<4b+2\alpha$。足够有
$$
 4D+\delta<4b+a,\qquad 12D+7\delta<4r+5a+\zeta . \tag{P9}
$$
特别是 $d$ 接近 $a$ 或 $h$ 接近 1 时，第一项的余量仍至少为 $\delta$。另须保留 $y\ge c_0$。若 $d<a$ 留固定余量可另用低模数估计，不能只由 (P9) 推断 $y>0$。

例如取 $\mu=1,\ h=.817,\ \alpha=.5$，则 $\zeta=.183,\ a=b=.317,\ r=.634$，(P9) 中末式给出 $12D+7\delta<4.304$。取 $\delta=.00004,\ D=.3586$ 时两式有余量。同理 $h=.898,\ \alpha=.5$ 时 $D=.4396$ 可行。表中仅为均衡双线性盒的分布深度。它们不能直接替换全筛所需的统一深度。特别是 $h=.817,\ D=.3757$ 时即使 $\delta\to0$，末式仍差 $0.2044$。按 (P7) 最后一项，尚须在第二次平方的费用上再省 $N^{.1022+o(1)}$，或另行降低所需筛深。

## 7　边界与参考

本稿引理与 [Aquila 的 0.915 预印本](https://hexagonmath.org/pdf/2612.01170v1#page=2) 所涉及方向相近，采用本地旧稿中的第一次平方结构。这里重新写出所用的完整周期、局部逆元和与费用，便于逐项审读。没有将预印本整体当成已验证定理。解析部分是纸面证明，单独的有限检查和标量证明不能替代它。

## 8　有限核对

[局部脚本](../../certificates/pulse/Chen-20261214-PulseReflection.py)按 16 种素数归属与固定随机种子检查小素数的局部展开、重合、退化与周期。运行时覆盖 1181 个固定极点和 1825 个变动极点，另计公共素数和退化情形。[Lean 标量核对](../../lean/ShortIntervalChenPulseReflectionScale.lean)证明 (P7) 的三项指数归约、(P8)、(P9) 与均衡盒示例。后续更强的带符号估计见[共振稿](ReflectionKuz.md)。
