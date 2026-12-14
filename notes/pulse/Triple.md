# 三个平滑因子同时变换后，在模数因子和余积上求相关

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026-12-14，研究稿。这里的逐目标估计适用于直筛或反射中的三平滑变量项。仍需上游证明实际分解满足各项条件。本文不单独推出原题的逐目标下界。

## 1　尺度与结论

令 $X\asymp N^\mu,\ H\asymp X N^{-\zeta},\ \zeta\ge0$。用 $e(v)=\exp(2\pi i v)$，$e_p(v)=e(v/p)$。对奇平方自由 $q>1,\ (q,N)=1$，取
$$
 M_q(w)=\prod_{p\mid q}1_{p\nmid w}\left(1_{w\equiv N\bmod p}-\frac1{p-1}\right).
$$
考虑
$$
 \sum_{q,c} a_{q,c}\sum_{n_1,n_2,n_3}
 M_q(c n_1 n_2 n_3)\,
 \Phi(c n_1 n_2 n_3/X)
 \prod_{i=1}^3 W_i(n_i/U_i). \tag{T1}
$$
其中 $c\asymp C=N^\sigma$，$U_i=N^{u_i}$，$CU_1U_2U_3\asymp X$。$a_{q,c}$ 为任意模至多 $N^{o(1)}$ 的权。$W_i$ 为支于固定紧正区间的光滑权，导数有界或至多损固定对数幂，允许包含 $\log n_i$。实际乘积窗的光滑权 $\Phi$ 支于固定紧正区间内 $|\log x|\ll N^{-\zeta}$ 的部分，满足 $\Phi^{(j)}\ll_j N^{j(\zeta+\epsilon)}$。硬端点向内平滑的费用可先用[单变量稿 §2](Reflection.md)的点值界、表示数界与 $1\le c n_1 n_2 n_3<N$ 支付。更一般地，以下光滑结论只依赖所述的支撑和导数。

对某个模数层 $q\asymp N^d$，按下文把窗口的 Mellin 积分分成 $|t|\asymp T=N^\lambda$ 的光滑包，中央包 $|t|\ll1$ 取 $T=1$。截断后 $0\le\lambda\le\zeta+2\epsilon$。每个包可针对每个 $q$ 选一次分解
$$
q=q_0y,\qquad y\asymp Y=N^s,\qquad q_0\asymp N^{d-s} .
$$
按尺度分层，允许任意稀疏选择和筛系数。分解不能依赖变换后的频率。记
$$
 B=\frac{N^{3d}T^3}{U_1U_2U_3},\qquad
 \rho=2(d+\lambda)-\mu+\sigma .
$$

**主估计。** 对每个包，(T1) 除以 $H$ 的绝对值至多任意省幂的尾项加
$$
 N^{\rho+O(\epsilon)+o(1)}
 \left(
 \frac1{Y C}+\frac1{Y N^d}
 +\frac{\sqrt{N^d Y T}}B
 \right)^{1/2}. \tag{T2}
$$
特别地，以下条件留有固定正余量便可省固定幂，
$$
 4(d+\lambda)-2\mu+2\sigma-\min(d,\sigma)
 <s<
 2\mu-2\sigma-3(d+\lambda). \tag{T3}
$$
也可采用直接条件 $\rho<0$，不要求分解。若 $\sigma\le d$，(T3) 左端为 $4(d+\lambda)-2\mu+\sigma$。只有在能实际选取对应因子的情况下，区间的非空性才可用于估计。此时若只考虑宽度，需
$$
7(d+\lambda)+3\sigma<4\mu . \tag{T4}
$$
若上游三平滑分解保证 $\max_i u_i+\sigma\le\tau$，则 $2\sigma\le3\tau-\mu$，可用 $14(d+\lambda)+9\tau<11\mu$ 确保 (T4)。

## 2　Mellin 分包和三次 Poisson

用 $\widehat\Phi(t)=\int_0^\infty\Phi(x)x^{-it}\,dx/x$ 作反演。$j$ 阶导数至多 $O_j(N^{-(j+1)\zeta})$。由 $\Phi$ 的光滑性，截去 $|t|>N^{\zeta+2\epsilon}$ 的代价任意省幂。除去 $N^{-\zeta}$ 这一公共因子后，每个包的权关于 $t/T$ 的 $j$ 阶导数至多 $O_j(N^{2j\epsilon})$。

若 $(c,q)>1$ 则无贡献。对三个 $n_i$ 同时 Poisson，提出 $U_1U_2U_3/q^2$ 后，变换为
$$
 (c/X)^{it}
 \sum_{h_1h_2h_3\ne0}
 K_q(h_1 h_2 h_3/c)
 \prod_{i=1}^3 I_i(t,h_i;q),
$$
$$
 I_i(t,h_i;q)=\int W_i(z)(U_i z)^{it}e(-h_i U_i z/q)\,dz .
$$
$K_q$ 是按原模数确定的局部积，输入在模数处不为单位时按零。具体地，
$$
 K_q(v/c)=\prod_{p\mid q}K_p(N\bar c\,\overline{q/p}^{\,3}v),\quad
 K_p(x)=1_{x\ne0}\left(\mathrm{Kl}_{3,p}(x)+\frac1{p(p-1)}\right),
$$
$$
 \mathrm{Kl}_{3,p}(x)=p^{-1}\sum_{r,s'\in\mathbb F_p^\times}
             e_p(r+s'+x/(rs')). \tag{T5}
$$
这是因为一维频率模 $p$ 为零时沿该变量求和先消失。三频皆非零时，用中心化因子中的同余条件确定第三变量，按前两频伸缩，得到 $p\,\mathrm{Kl}_{3,p}$。三份单位和均为 $-1$，所以另一项为 $1/(p-1)$。完整离散和是 $q K_q$，已计入上面的前因子。参见[原点稿 §4](../prime-slice.md)及其中的有限域核验。后续拆开 $q=q_0y$ 时，$p\mid q_0$ 仍用 $\overline{q/p}^{\,3}$，不能丢掉 $y$ 的影响。

## 3　提取完整实驻相

令 $H_i=N^d T/U_i$，则 $B=H_1H_2H_3$。先取 $T>N^{10\epsilon}$，且把正负 Mellin 频率分开。除可任意省幂的尾项外，$h_i$ 与 $t$ 同号且 $|h_i|\asymp H_i$。在其余区域，支撑上相位一阶导数绝对值 $\gg T+|h_i|U_i/q$，多次分部积分可在求和后控制尾项。若某方向留不下非零整数，仅有尾项。

以 $z_i^*=q|t|/(2\pi |h_i| U_i)$ 作变换 $z=z_i^*v$，得到精确表示
$$
 I_i=T^{-1/2}
 \exp\left(it\log\frac{q|t|}{2\pi\exp(1)|h_i|}\right)
 A_i(t/T,|h_i|/H_i,q/N^d).
$$
$A_i$ 的各固定阶导数至多损固定对数幂。确实，提出显示的相位后仅有 $\exp(it(\log v-v+1))$。在 $v=1$ 附近用 $u=\operatorname{sgn}(v-1)\sqrt{2(v-1-\log v)}$ 作光滑换元。对 $t/T$ 的导数只带出 $O(Tu^2)$ 的因子。在 $|u|\le T^{-1/2}$ 上直接估计，在 $|u|\asymp 2^jT^{-1/2}$ 上反复分部积分超过所取导数次数至少两次，得总界 $O(T^{-1/2})$，恰被 $A_i$ 中提出的 $T^{1/2}$ 抵消。其余归一化变量只作用于幅度。远离 1 的部分由相同的非驻相估计处理。

现在令 $v=|h_1 h_2 h_3|$，$t_*=2\pi(Xv/c)^{1/3}/q\asymp T$。算入 $(c/X)^{it}$，合并实相位为
$$
 \exp\left(3it\left(\log\frac{|t|}{t_*}-1\right)\right).
$$
写 $t=\pm t_*z$，提出 $\exp(\mp 3i t_*)$，余下相位含 $z\log z-z+1$，在 1 处具有二阶零点。与上段完全相同的二次化给出 $T^{-1/2}$ 的归一化积分节省。此时对 $|h_i|/H_i$ 求导会使 $t_*$ 变化，但只在剩余相位中带出 $O(T(z\log z-z+1))$，可由同一分段估计。窗口归一化权的每个导数至多多花 $N^{O(\epsilon)}$。因此连同 $dt$ 的长度与三个 $T^{-1/2}$，总连续权精确写为
$$
 N^{-\zeta}T^{-1}
 e\!\left(\mp\frac{3(Xv/c)^{1/3}}q\right)
 A(|h_1|/H_1,|h_2|/H_2,|h_3|/H_3;q,c),
 \tag{T6}
$$
其中 $A$ 受固定紧正区间支撑，关于前三个变量的固定阶导数 $\ll_i N^{O_i(\epsilon)+o(1)}$。可以用固定光滑截止包含所有可能驻点，其余均计入上述尾项。无需相位的渐近展开。

在前三个归一化变量上作 Fourier 级数。每个模式的算术频率权独立于 $q,c$，对模式序号的绝对系数和在先取 $q,c$ 的上确界后仍为 $N^{O(\epsilon)+o(1)}$，这由固定阶的分部积分保证。合并 $|h_1h_2h_3|=v$ 的所有表示，每个模式给出长度 $O(B)$、模 $N^{o(1)}$ 的数列 $b_v$。取固定模式，(T1) 除以 $H$ 后，在提出 $N^{O(\epsilon)+o(1)}$ 的损失后，只需估计
$$
 N^\rho\frac1{N^d C B}
 \sum_{q_0,y,c} a'_{q_0,y,c}\sum_{v\asymp B} b_v
 K_{q_0y}(\pm v/c)
 e\!\left(\mp\frac{3(Xv/c)^{1/3}}{q_0y}\right).
 \tag{T7}
$$
这里 $a'$ 仍可为任意有界权。归一化来自
$$
 \frac{U_1U_2U_3}{N^{2d}}
 \frac{N^{-\zeta}}T\frac{N^d C B}{H}
 \asymp \frac B{N^dT}=N^\rho
$$
（常数倍均可放入系数）。在每个 Mellin 包中分解 $q$ 只选一次。

若 $T\le N^{10\epsilon}$，可在各 $t$ 上直接取 $1\le |h_i|\ll N^{O(\epsilon)}H_i$，对额外尾部作分部积分。用同一 Fourier 分离，积分的归一化导数只损 $N^{O_i(\epsilon)}$，因为 $T$ 已小且不再提取依赖小 $h_i/H_i$ 的驻相。可把 $v$ 补到 $[1,N^{O(\epsilon)}B]$，$B$ 或某个 $H_i$ 过小时可直接没有频率。得到相同的 (T7)，其中实相位换为 1，因子 $N^{O(\epsilon)}$ 可略。这里及以下用 $B$ 书写小包长度时允许这一固定小幂。

## 4　模数对的局部相关

固定 $q_0$，取两份 $q=q_0y,\ q'=q_0y'$，余积为 $c,c'$，记
$$ J=[q,q']\le q_0yy'\ll N^dY,\quad
 \mathcal K(v)=K_q(\pm v/c)\overline{K_{q'}(\pm v/c')}.
$$
符号在同一包中一致。以 $\sum_{v\bmod J}\mathcal K(v)e_J(\ell v)$ 记完整加法扭曲和。所需的两个界是
$$
 \begin{aligned}
 &\frac1J\left|\sum_{v\bmod J}\mathcal K(v)\right|
   \ll N^{o(1)}1_{q=q'}\,\frac{(q,c-c')}{q},\\
 &\left|\sum_{v\bmod J}\mathcal K(v)e_J(\ell v)\right|
   \ll N^{o(1)}\sqrt{J(J,\ell)}. \tag{T8}
 \end{aligned}
$$
证明如下。

* 在 $\mathbb F_p^\times$ 上，$K_p$ 的主乘法特征变换为零。由定义，$\mathrm{Kl}_{3,p}$ 的总和为 $-1/p$，而常数修正恰好抵消。非主乘法特征变换是三个高斯和之积除以 $p$，模为 $\sqrt p$。乘法正交给
$$
 \sum_{v\bmod p} K_p(av)\overline{K_p(bv)}
 =p1_{a=b\bmod p}-p/(p-1) \qquad (p\nmid ab).
$$
故只出现一次的素数在零扭曲处使局部和为零。因 $q,q'$ 都平方自由，零扭曲只可能在 $q=q'$ 时留下。此时两份的缩放相等恰当 $p\mid c-c'$，归一化后给第一式。
* 在 $p\nmid\ell$ 处，单个或两个局部因子的完整线性扭曲和都是 $O(\sqrt p)$。用 [Fouvry–Kowalski–Michel，推论 3.4](https://arxiv.org/pdf/1405.2293#page=18)，取秩 3、项数一或二、伸缩 $x\mapsto ax$，第二份取共轭。该推论在非零扭曲时允许两伸缩相同。删点和常数修正只花 $O(1)$，由定义的平凡界 $|\mathrm{Kl}_{3,p}|\le p$ 已足够支付修正。
* 在 $p\mid\ell$ 处用上面的精确零扭曲公式或 $O(p)$。中国剩余定理给第二式。即使 $\ell\ne0$ 仍须保留 $(J,\ell)$。两份模数可有任意额外公因子，不需把 $J$ 替换成素数或互素乘积。

也可在任何步骤使用 $|\mathrm{Kl}_{3,p}|\le3$ 的 Deligne 界得到 $K_q\ll N^{o(1)}$。在 (T2) 本身的证明中，完整相关已经足够。

## 5　先去掉聚合系数，再完成整个频率段

在 (T7) 中对 $(q_0,v)$ 作 Cauchy。$q_0$ 至多 $O(N^d/Y)$ 个，$b_v$ 由平方外层支付。内平方和可用 $v/B$ 的光滑上包 $\psi$。展开后归一化平方至多 $N^{o(1)}$ 乘
$$
 \frac1{(N^d/Y)(YC)^2}
 \sum_{q_0,y,c,y',c'}
 \left|\frac1B\sum_v \psi(v/B)\mathcal K(v)e(\theta(v/B)^{1/3})\right|,
$$
$$
 \theta=\mp3(X B)^{1/3}
 \left(\frac1{q c^{1/3}}-\frac1{q' (c')^{1/3}}\right),\qquad |\theta|\ll T .
$$
大型 Mellin 包上 $\psi$ 可取固定紧正支撑。小包上 $\theta=0$，允许光滑上包包含零。

沿 $v$ 完成到周期 $J$。零频用 (T8) 第一式。固定 $q_0,y,c$ 后 $q=q'$ 强制 $y=y'$，而
$$
 \sum_{c'\asymp C}\frac{(q,c-c')}{q}
 \ll N^{o(1)}(1+C/q)
$$
由约数计数成立。因此零频在归一化平方上的费用为 $N^{o(1)}(1/(YC)+1/(Y N^d))$。

对非零频，写 $b_*(s)=\psi(s)e(\theta s^{1/3})$，$\Lambda=1+|\theta|$。有
$$
 \sum_{\ell\ne0}\sqrt{(J,\ell)}\,
   |\widehat b_*(\ell B/J)|
 \ll N^{o(1)}\frac JB\sqrt{\Lambda}. \tag{T9}
$$
确实，在 $|\ell|B/J\le C_0\Lambda$ 内，相位二阶导数绝对值与 $\Lambda$ 同阶（$\Lambda<2$ 直接估计），每项 Fourier 值 $\ll\Lambda^{-1/2}$。对任意 $V>0$，
$$ \sum_{0<|\ell|\le V}\sqrt{(J,\ell)}
       \le 2V\sum_{r\mid J}r^{-1/2}\ll VN^{o(1)} . $$
外段分部积分两次，得到 $O((|\ell|B/J)^{-2})$，按二进求和可用同一公因子平均。这里没有把 $\ell=0$ 放进 (T9)，因此即使 $J/B<1$ 也不额外产生常数项。

由 Poisson 和 (T8) 第二式，非零频对每个标签的费用至多
$$ N^{O(\epsilon)+o(1)}\frac{\sqrt{JT}}B
 \ll N^{O(\epsilon)+o(1)}\frac{\sqrt{N^d Y T}}B . $$
合并零频、开方即得 (T2)。两项对角和非零频的三个指数分别是
$$
 \rho-\frac{s+\sigma}2,\quad
 \rho-\frac{s+d}2,\quad
 \rho+\frac{d+s+\lambda}4-\frac{3(d+\lambda)-\mu+\sigma}2 .
$$
同时为负即 (T3)。本推导使用既有的三维 Poisson 与局部相关，但完整实驻相、三频之积、可变模因子以及余积在同一次平方中的位置均已重列，便于分别检查。

## 6　标签和数值的限制

1. $Y$ 为真实模数因子层。若上游可以无条件选到宽度 $D-d$ 内的因子，仍须把该宽度计入 (T3) 或另给出选取方式。
2. 当 $d+\lambda=.5587,\ \mu=1,\ \sigma=0$ 时，理想可取 $.2348<s<.3239$。此处只是三平滑项的算例。某个固定的筛权能否满足全部层、以及其余非平滑项能否做到相同深度，仍须另证。
3. 式 (T7) 中的 $v$ 系数须在 Cauchy 前独立于 $q,c$。若只把每个 $I_i$ 取绝对值而不保留 (T6) 的相位与分离，不可用 (T9) 声称节省。

[标量 Lean 文件](../../lean/ShortIntervalChenPulseReflectionTriple.lean)核对 (T2) 的三个费用指数、(T3)–(T4) 及含 $D-d$ 宽度的充分条件。[有限模数脚本](../../certificates/pulse/Chen-20261214-PulseReflectionAudit.py)给出 495 组 (T5) 与 2116 组 (T8) 零扭曲数值核对。它们没有验证驻相或有限域层的深层输入。
