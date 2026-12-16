# 长区间 Type II 的逐步复核

这份笔记重做[原稿第二至第四步](../../PROGRESS-2026-12-14.zh.md)在 $H=X$ 时的估计。下文直接证明任意两列系数所需的界，不使用项目的 Hecke 谱矩假设。三自由变量、Heath–Brown 分组与低模数拼接需另外处理。文末的有理数复算只检查参数和若干恒等式。这里的解析推导未经过 Lean 或同行评审。

## 要证的双线性估计

设 $X$ 足够大，$a_\ast\in\mathbb Z$ 是所有分母共同的整数，大小不限，可随 $X$ 改变。记
$$
 G_r(w)=\prod_{p\mid r}\left({\bf1}_{w\equiv a_\ast\bmod p}-1/p\right).
$$
限于奇平方自由 $r$，$(a_\ast,r)=1$，$P^+(r)\le X^\eta$，$\eta=10^{-12}$。令 $\theta=1/2+\delta$，基线取 $\delta=.02514$。本节的目标是某个 $\kappa>0$ 下的
$$
 \sum_{X^{.49}\le r\le X^\theta}
 \left|\sum_{m\asymp U_0,n\asymp V}\alpha_m\beta_n
       \Phi(mn/X)G_r(mn)\right|\ll X^{1-\kappa}.                 \tag{D1}
$$
这里 $U_0V\asymp X$，$V=X^t,\ t=1/2-y,\ 0\le y\le.1$。两列系数均可为任意 $X^{o(1)}$ 大小的复数，$\Phi$ 支在正实轴固定紧区间内，第 $j$ 阶导数为 $O_j(X^{j\xi})$。固定 $\eta$ 和下述选参余量之后才选充分小的 $\xi>0$。记 $\ll_\star$ 允许 $X^{O(\xi)+o(1)}$ 损失。截取积分和的尾部时把截频放大 $X^{C\xi}$，取固定 $C>1$，分部积分阶数按 $\xi$ 选大。尺度、频率和行列式全是 $X^{O(1)}$，因而任意固定负幂的尾误差均可吸收。下文公共尺度的平均以整个盒长相除，缺项补零。

### 1. 首次平方与同列项

把绝对值换成每个 $r$ 的任意单位系数。由光滑性选择终端因子 $s_{\rm old}\mid r$，首次累乘至 $X^{y+\delta+\tau}$，$\tau=10^{-8}$，故
$$
 \sigma=y+\delta+\tau+d_s,\quad 0\le d_s\le\eta,\qquad S=X^\sigma.
$$
分倍长盒，常数倍和 $O(1/\log X)$ 尺度偏移略去。令 $e=(n,s_{\rm old})$。共同剩余类可能非常大，故先用
$$
 \sum_{w\in I}\sum_{r\le X^\theta}|G_r(w)|
 \le \sum_r\sum_{d\mid r}\frac d r (|I|/d+1)
 \ll X^{o(1)}(|I|+X^\theta).
$$
这里 $I$ 是区间，第一项的 $r$ 仍须平方自由。$G_e(mn)=\mu(e)/e$，对 $e>X^\xi$ 先提出 $X^{-\xi}$，固定 $w=mn$ 的表示数和 $e\mid n$ 的个数共为 $X^{o(1)}$，对剩余核用此式即可。此处理也包含 $w=a_\ast$。

以后先固定 $e\le X^\xi$，留 $e\mid n$ 在列权里，将 $s=s_{\rm old}/e$ 称为终端，保留 $(n,s)=1$。其尺度改动至多 $X^\xi$。将 $G_{r/s_{\rm old}}$ 展成 $d\mid r/s_{\rm old}$ 的同余指示，互补因子 $b_1=(r/s_{\rm old})/d$ 给系数 $\mu(b_1)/b_1$。聚合成 $\lambda_{d,s}$，绝对值至多调和和。预选因子采用确定性规则，只依赖被分解的整数。固定 $d\asymp C$ 后，$\lambda_{d,s}$ 与两列、全部 Fourier 频率无关。置
$$
 K=V/C,\qquad Z=CS^2V/X,\qquad C_\ast=X^{\theta-\sigma},\qquad C\ll C_\ast.
$$
对 $(d,m)$ 用 Cauchy，消去 $\alpha_m$，再以光滑非负上界覆盖行区间，得到外因子 $CU_0$ 乘
$$
 \sum_{d,m}\Omega(m/U_0)
 \left|\sum_{n,s}\beta_n\lambda_{d,s}\Phi(mn/X)
 {\bf1}_{mn\equiv a_\ast\bmod d}{\bf1}_{(n,s)=1}G_s(mn)\right|^2.
$$
同列 $n=n'$ 对每个 $d$ 至多花 $X^{1+o(1)}/d$。确实，合并 $w=mn$ 后展开两个核，在 $k\mid s_1,l\mid s_2$ 处用 $(s_1s_2,d)=1$，个数 $\ll X/(d[k,l])+1\ll X/(d[k,l])$，因为 $CS^2\ll X^{\theta+\sigma}<X$。两互补因子给调和和，$\sum_{k,l\le 2S}1/[k,l]\ll\log^3(2S)$ 由提公因子即得。同终端 $s_1=s_2=s$ 时，先固定 $m,n,d,s$，另一列沿 $n'\equiv n\bmod d$ 的绝对和至多
$$
 \sum_{l\mid s}\frac l s(1+O(K/l))\ll_\star 1+K/S
$$
（若 $(m,l)>1$ 则无解）。外层只需上述一次矩。除以 $X^2$ 后两项共 $\ll_\star K^{-1}+S^{-1}$。

其余写 $n'=n+d\ell$，$0<|\ell|\ll K$，$s_1=ca,\ s_2=cb$，$c=(s_1,s_2)$，$P=S/c$。$d,c,a,b$ 两两互素，$a\ne b$，字母 $a$ 与共同剩余类 $a_\ast$ 区分。对 $m$ 作模 $dcab$ 的 Poisson 求和，连续因子 $U_0/(dcab)\asymp_\star c/Z$。在 $p\mid ab$ 上，因已强制相应列为单位，中心化恰消去 $p\mid j$ 的频率，故零频消失。$p\mid c$ 时两个中心化指示的乘积在整周期的绝对和为 $O(1)$ 若 $p\mid\ell$，否则为 $O(1/p)$，因为两根不同。可先提取 $(c,\ell)/c$ 与约数损失，将余因子作有界周期权。截到 $0<|j|\le B=ZX^{O(\xi)}/c$。实权包括
$$
 \int \Omega(w)\Phi(U_0wn/X)\overline{\Phi(U_0wn'/X)}
       {\rm e}(-jU_0 w/(dcab))\,dw .
$$
它在 $n/V,d/C$ 的公共紧盒上有任意固定阶 $X^{O(\xi)}$ 导数界，因为 $d|\ell|/V\ll1$。也可先令 $w=(d/C)z_1$，振荡因子变为 $\mathrm e(-jU_0 z_1/(Ccab))$，从而对 $d/C$ 微分时不再触及 $j$。无保留频率时以下部分跳过。

具体地，令 $P_m=dcab$，$\lambda_p=j\overline{P_m/p}\bmod p$。记 $E_p(z)={\rm e}_p(\lambda_p a_\ast/z)$，只在 $p\nmid z$ 时使用。约定在所需分母非单位时整个局部项为零。未归一的局部 Fourier 表为

|素因子|单位要求|局部项|
|---|---|---|
|$p\mid d$|$p\nmid n$|$E_p(n)$|
|$p\mid a$|$p\nmid n$|$\mathbf{1}_{p\nmid j} E_p(n)$|
|$p\mid b$|$p\nmid n'$|$\mathbf{1}_{p\nmid j} E_p(n')$|
|$p\mid c$|$p\nmid nn'$|$\mathbf{1}_{p\mid\ell}E_p(n)-(E_p(n)+E_p(n'))/p+\mathbf{1}_{p\mid j}/p$|

首行因 $n'=n+d\ell$ 使两份模 $d$ 条件完全相同。最后一行由直接展开乘积得到，且 $(d,c)=1$ 使两根重合等价于 $p\mid\ell$。因此 $c$ 的完整乘积除以 $(c,\ell)/c$ 后至多 $2^{\omega(c)}$。列权中除 $\beta_n,\overline{\beta_{n'}}$ 及已吸收的 $e\mid n,n'$ 外，所有互素要求都已逐素数写入表内。

用 $CVBP^2$ 归一化余下 $d,n,j,a,b$ 和的绝对值，记为 $E_c$，以下界对固定 $\ell$ 一致。由 $\sum_{0<|\ell|\ll K}(c,\ell)\ll_\star K$，首次平方归一化总费用为
$$
 \ll_\star K^{-1}+S^{-1}+Z\sum_{c\ll S}c^{-3}E_c.               \tag{D2}
$$
此时 $E_c$ 内还保留模权和列权，不能逐频率取绝对值。实振幅包含 $(U_0/(dcab))/(c/Z)$，在公共尺度上有界，对 $d/C$ 取固定阶导数也有同一类界。可先提出 $2^{\omega(c)}$ 的约数损失，令模 $c$ 剩余权逐点不超过 1。

### 2. 小 $y$ 的直接完成

若 $y\le\delta+4\tau$，固定 $d,c,\ell$，对 $n$ 作 Cauchy 消掉列权，一并配对 $(j,a,b)$ 与 $(j',a',b')$。令 $\Delta=ja'b'-j'ab$，$g=(ab,a'b')$。因 $(j,ab)=(j',a'b')=1$，$\Delta=0$ 须 $ab=a'b',\ j=j'$，$E_c^2$ 的费用至多 $X^{o(1)}/(BP^2)$。$\Delta\ne0$ 时周期
$$
 R=dc[ab,a'b']\asymp_\star CS^4/(c^3g).
$$
把 $c,g,(d,\Delta)$ 上的素数全部按平凡界估。其余每个素数上，$n$ 的有理相位为非零常数除以 $n$ 或 $n+d\ell$，加任意线性扭曲。尤其 $p\mid d$ 时分子非零由 $p\nmid\Delta$ 和 $(a_\ast,d)=1$ 保证。有限极点为单极点，多项式部分至多一次，乘法因子取 1，满足 [Cochrane–Pinner 定理 1.1 及 (1.12)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3)。局部完整和 $O(\sqrt p)$，由 CRT、加法完成及分部求和，除以 $V$ 后至多
$$
 \ll_\star \sqrt{cg(d,\Delta)}\, (R^{-1/2}+\sqrt R/V).
$$
对 $d$ 用 $\sum_{d\asymp C}(d,\Delta)\ll_\star C$，对 $ab,a'b'$ 的倍数按公因子求和给 $\operatorname{avg}g\ll_\star1$。代回 (D2) 并求 $c$ 和，所得三项是
$$
 \sqrt Z/S+Z(CS^4)^{-1/4}+ Z(CS^4)^{1/4}/\sqrt V .
$$
它们都随 $C$ 增大，取 $C_\ast$ 最坏。令 $z=\delta+\sigma-y$，三个严格余量取 $\sigma-z/2,\ \theta+3\sigma-4z,\ 2t-\theta-3\sigma-4z$。第一项最小仍有 $5\cdot10^{-9}$，含 $y=0$。

### 3. 大 $y$ 的第二次平方与比率

以下 $y\ge\delta+4\tau$。在 $s_{\rm old}$ 内预选首个达到 $X^{2\delta+4\tau}$ 的因子，先除掉与 $e$ 再与 $c$ 的公因子，余下 $u\mid a$。令
$$
 L_\ast=X^\mu,\qquad \mu=2\delta+4\tau+d_l,\quad 0\le d_l\le\eta,\qquad
 a=a_0u,\quad u\asymp L,\quad L_\ast/c\ll_\star L\ll L_\ast.
$$
选择可行，因为 $\sigma-\mu\ge\tau-\eta$。固定 $d,c,\ell,b,a_0$，对 $n$ 用 Cauchy，消去 $\beta_n\overline{\beta_{n+d\ell}}$，在余下非负模方上用光滑权覆盖 $n$ 区间。外部平均的平方先压到平方的平均内。具体说，先把两份列权以外的内和记为 $F_d(n)$，对 $\sum_n \beta_n\overline{\beta_{n+d\ell}}F_d(n)$ 的模平方用 $V X^{o(1)}\sum_n\Omega_1(n/V)|F_d(n)|^2$ 控制。$\Omega_1$ 只需覆盖第一列的固定支集，与 $d$ 无关。扩大后第二列的原硬截断已消去，$\Phi$ 在正支集外光滑补零，模 $p$ 单位要求始终按上表保留。这样只配对 $(j,u),(j',u')$。写
$$
 g_1=(u,u'),\quad u=g_1m_1,\quad u'=g_1m_2,\quad
 w=jm_2-j'm_1,\quad Y=BL/g_1 .
$$
$w=0$ 由简分数唯一性强制 $(j,u)=(j',u')$，在 $E_c^2$ 中花 $\ll_\star1/(BL)$。固定 $0<|w|\ll Y$，两频率的解沿 $(m_1,m_2)$ 平移，表示数 $O(1+Bg_1/L)$。

选取 $s_{\rm old}$ 和预备子因子后，先按两者未经剥离的长度分倍长盒，若 $\rho$ 依赖 $\sigma,\mu$ 就用这两个共同尺度设定，不看内部变量。现在对**实际**的 $d$ 选择因子 $D$。若 $d<X^\rho$，就取 $D=d$，否则从 1 向上首次累乘至 $X^\rho$。达到时实际指数为 $\rho+d_D,\ 0\le d_D\le\eta$。下文用实际指数重命名 $\rho$，不足时保留目标指数 $\rho$。写
$$
 d=d_0D,\qquad D\asymp L_D,\qquad
 M=cM_0b,\qquad M_0=d_0a_0g_1m_1m_2,\qquad
 M\asymp_\star CS^2L/(L_D c g_1).
$$
$M$ 平方自由，$(M,D)=1$。固定 $d_0$ 以后，两个模系数的乘积、是否按此规则选出 $D$、$D$ 的支持条件均只乘在**整个** $(n,w,j,j')$ 和之外。对每个 $D$ 先保留该和，再取绝对值去掉这些系数。表示限制 $(j,ab)=(j',a_0u'b)=1$ 不含 $D$。公共截频 $B$ 不随 $D$ 变化。此处无需假设模权能在 $d,s$ 间分离。

两条记录通分至 $DM$。对 $p\mid DM_0b$，留下
$$
 {\bf1}_{p\nmid n+C_p}\,
 {\rm e}_p\!\left(\frac{a_\ast w}{(DM/p)(n+C_p)}\right),
 \quad C_p=0\ \ (p\mid DM_0),\qquad C_p=d_0D\ell\ \ (p\mid b).
$$
若 $p$ 只整除一条记录的模数，另一条记录的分子加上了 $p$ 因子，故同式成立。$c$ 上剩余权对 $(n,D)$ 的每个坐标模 $c$ 周期。所有实权可直接用第 1 节积分表达式，长区间无须另分实比率箱。

固定其余因子，对每个 $w$ 先将表示和除以 $1+Bg_1/L$。定义 $\mathcal U$ 为每个 $D$ 的上述 $n,w$ 和的绝对值对 $D$ 求和，再除以 $L_D VY$。恢复表示数给
$$
 E_c^2\ll_\star (BL)^{-1}
   +\left\langle (1+L/(Bg_1))\,\mathcal U\right\rangle .          \tag{D3}
$$
确实 $(1+Bg_1/L)Y/B^2=1+L/(Bg_1)$。尖括号包括 $u,u',b,a_0,d_0$ 各自的公共尺度平均。各盒对 $d_0D$、$a_0u$ 的覆盖至多损约数幂。

按符号和 $|w|\asymp Y_1$ 分块，再按 $\gamma=(D,w)$ 写
$$
 D=\gamma D',\quad w=\gamma z',\quad
 T=L_D/\gamma,\quad Z'=Y_1/\gamma.
$$
块内按 $TVZ'$ 归一，记 $\mathcal U_{\gamma,Y_1}$。还原 $\mathcal U$ 须在**开平方根后**乘 $Y_1/(Y\gamma^2)$ 再求和。先按 $n/z'\bmod D'$ 分组。$(z',D')=1$，故 $D'$ 上的逆元相位在每个单位类内恒定，$\gamma$ 上的相位消去，仅留 $(n,\gamma)=1$。对 $D'$ 和比率类用 Cauchy 后，外部个数 $O(T^2)$，平方分母成为 $(V Z')^2$。此时在非负模方层面有两项可扩大。

* 所有非单位类可一并加入，并删去 $(n,D')=1$，因为每类要么全为单位，要么全非单位。
* 用非负光滑函数覆盖 $D'\asymp T$，只保留 $(D',\gamma M)=1$ 和每份 $(D',z')=1$。$D'$ 上与 $a_\ast$ 有关的相位已移除，无须对扩大后的 $D'$ 假设 $(D',a_\ast)=1$。$M$ 的所有素数仍与 $a_\ast$ 互素。

记配对后的 $z'_1=h_0v,z'_2=h_0v'$，$h_0>0,\ (v,v')=1$。同一比率类等价于
$$
 v\widetilde n-v'n=kD',\qquad |k|\ll K_1=VZ'/(h_0T).
$$
令 $C'=\gamma d_0\ell$。两种整数对角 $k=0$ 或 $k+C'(v-v')=0$ 每种都只固定一个 $k$。给定 $D'$，$n$ 占模 $|v|$ 的一个类且 $\widetilde n$ 随之确定，故用 $\sum_{z'_1,z'_2}(z'_1,z'_2)\ll_\star (Z')^2$ 得总费用 $\ll_\star T/(VZ')$。两种对角重合时只算一次。

### 4. 双 Poisson 和恢复平均

非对角取 $vG-v'F=k,\ 0\le F<|v|$。参数化
$$
 n=vu+FD',\qquad\widetilde n=v'u+GD',\qquad U=V/|v|.
$$
这里的 $u$ 是新整数坐标，先前终端因子已固定。由 $L_DY\ll V$ 得 $|F|T,|G|T\ll V$，故 $u\ll U$。$p\mid M_0$ 取 $C_1=0$，$p\mid b$ 取 $C_1=C'$。记
$$
 X_1=vu+(F+C_1)D',\quad X_2=v'u+(G+C_1)D',\quad
 \kappa_{C_1}=k+C_1(v-v').
$$
两份相位之差使用 $vX_2-v'X_1=\kappa_{C_1}D'$，得到
$$
 {\bf1}_{p\nmid D'X_1X_2}\,
 {\rm e}_p\!\left(\frac{a_\ast h_0\kappa_{C_1}}{(M/p)X_1X_2}\right).
$$
其他互素条件恰为 $(D',\gamma z'_1 z'_2)=(n,\gamma)=(\widetilde n,\gamma)=1$。逐个用
$$
 {\bf1}_{(L,r)=1}=\sum_{d\mid r}\frac{\mu(d)}{d}
                  \sum_{b'\bmod d}{\rm e}_d(b'L)
$$
展开，绝对系数和至多 $\tau(r)$，不要求附加扭曲的分母与 $M$ 互素。

在 $p\nmid h_0\kappa_{C_1}$ 处，换元到 $(X_1,X_2)$，补入 $D'=0$ 直线，完整和绝对值为 $O(p)$。两线性扭曲非零时用 [Polymath8a §6.7 式 (6.10) 与 Remark 6.10](https://arxiv.org/pdf/1402.0811#page=69) 的 $|\mathrm{Kl}_{3,p}|\le3$，有零扭曲时直接对一维非零变量求和，补入线的平凡界为 $p$。退化处先用 $p^2$，模 $c$ 处用 $c^2$。CRT 给未归一完整和
$$
 \ll_\star Mc h_0 (M_0,k)(b,k+C'(v-v')).                         \tag{D4}
$$
按 $(u/U,D'/T)$ 作模 $M$ 的双 Poisson。每个模式带 $UT/M^2$，频率为整数 $(A,B')$，第一次截频后，$|j|U_0/(dcab)\ll X^{O(\xi)}$ 也进入导数界。第二次的截频放大常数选得严格大于前面每阶导数的损失常数。两个方向盒宽分别为 $A_\ast=M/U,\ B_\ast=M/T$，乘以 $X^{O(\xi)}$，中心由附加线性扭曲平移。为免混淆，这里的 $B'$ 对应原稿的 Fourier 标签 $B$。总实费用 $\ll_\star (1+U/M)(1+T/M)$，含盒宽小于 1 的情形。

用 (D4) 时先对 $b\asymp P$ 平均，因为 $k+C'(v-v')\ne0$ 与 $b$ 无关，$\sum_{b\asymp P}(b,k+C'(v-v'))\ll_\star P$。再对 $0<|k|\ll K_1$ 用 $\sum(M_0,k)\ll_\star K_1$。两步只对非负上界扩大到公共盒。固定 $h_0$ 的频率对数 $O((Z'/h_0)^2)$。代入 $\mathcal U_{\gamma,Y_1}^2$，$K_1$ 分母消去 (D4) 的 $h_0$，得到
$$
 \operatorname{avg}_b\mathcal U_{\gamma,Y_1}^2\ll_\star
 \frac{T}{VZ'}+\frac{cM Y_1}{V L_D}
 \sum_{h_0\ll Z'}h_0^{-2}
 \left(1+\frac{V h_0\gamma}{Y_1 M}\right)
 \left(1+\frac{L_D}{\gamma M}\right).
$$
$M$ 在右边按公共尺度取值。对块使用均方根的三角不等式。含 $h_0$ 的额外一阶项只花调和和，$\gamma$ 最多在根号外增 $\gamma^{1/2}$，与 $\gamma^{-2}$ 合并可求和。用 (D3) 及均方控制均值平方，得
$$
 \begin{split}
 E_c^4 &\ll_\star (BL)^{-2}+
     \left\langle (1+L/(Bg_1))^2\,\mathcal B\right\rangle,\\
 \mathcal B&=\frac{L_D}{VY}
 +\frac{cMY}{V L_D}\left(1+\frac V{YM}\right)
                     \left(1+\frac{L_D}M\right).
 \end{split}                                                     \tag{D5}
$$

### 5. 参考尺度、各项与例外切除

设 $Z_\ast=X^z,\ z=\delta+\sigma-y$，$Y_\ast=Z_\ast L_\ast=X^\beta$，$M_\ast=X^{m_\ast}$，其中
$$
 \beta=z+\mu=4\delta+5\tau+d_s+d_l,\qquad
 m_\ast=1/2+y+\beta-\rho .
$$
记 $\chi=C/C_\ast,\ l_D=L_D/X^\rho,\ f=L/L_\ast$。因为 $X^\rho\le C_\ast$，选择 $D$ 保证 $\chi\ll_\star l_D\ll_\star1$，另有 $1/c\ll_\star f\ll_\star1$。于是
$$
 Z/Z_\ast=\chi,\qquad
 Y/Y_\ast\asymp_\star\chi f/(cg_1),\qquad
 M/M_\ast\asymp_\star\chi f/(l_Dcg_1).
$$
(D5) 乘回 $Z^4$，简分数对角费用至多 $c^4(Z_\ast/L_\ast)^2$，由 $\mu-z\ge3\tau-\eta$ 可付。其余先用
$Z^4(1+L/(Bg_1))^2\ll_\star c^2\chi^2Y_\ast^2$。整数对角参考指数 $\rho+\beta-t$，相对倍率至多 $c^4 g_1$。严格条件 $\rho+\beta<t$ 还保证第 4 节所需 $L_DY\ll V$。四个非对角项为

|项|参考指数|相对倍率上界|
|---|---|---|
|甲|$3\beta+m_\ast-t-\rho$|$c\chi^4 f^2/(l_D^2g_1^2)$|
|乙|$2\beta-\rho$|$c^3\chi^2/l_D$|
|丙|$3\beta-t$|$c^2\chi^3 f/g_1$|
|丁|$2\beta-m_\ast$|$c^4\chi l_Dg_1/f$|

$g_1$ 的一次矩至多约数损失。最大 $c^5$ 在开四次根后可由 (D2) 的 $c^{-3}$ 支付。下表给出基线的目标指数，选择 $D$ 的向上误差至多 $\eta$。

|$y$|$\rho$|还需做的估计|
|---|---|---|
|$[0,\delta+4\tau]$|不使用|第 2 节|
|$[\delta+4\tau,.0977]$|$.3017$|上述各项均有严格余量|
|$[.0977,.1]$|$.299435$|只有甲须改进，最大超出 $.003370200008$|

最后一段取 $R_0=X^{.0035}$。下列部分仍用 (D4) 逐个 $k$ 估计，只须从甲再省 $R_0^{-1}$，乙丙丁照旧。

1. $c>R_0$ 时开四次根再求 $\sum_{c>R_0}c^{-3+1/4}$ 即可。$g_1>R_0$ 或 $\chi<R_0^{-1}$ 时甲的倍率直接有额外 $R_0^{-2}$。
2. $Y_1<Y/R_0$、$\gamma>R_0$ 或 $h_0>R_0$ 时用第 4 节的分块界。甲在 $Y_1$ 上含 $(Y_1/Y)^3$，在 $h_0$ 上求 $\sum h_0^{-2}$，在 $\gamma$ 上为 $(\sum\gamma^{-2})^2$。这里 $\gamma$ 必须在平方根外相加。
3. 若 $(M_0,vv')>R_0$，先按 (D4) 平均 $b,k$。固定 $M_0,h_0$ 后，按 $r_0\mid M_0,\ r_0\mid vv'$ 将 $r_0$ 分给 $v,v'$，倍数计数给相对比例 $\ll_\star1/r_0$，再对 $r_0>R_0$ 求和。若 $(b,vv')>R_0$ 且某 $p$ 同时整除 $b,vv',\kappa_{C'}$，则 $v,v'$ 恰一项模 $p$ 为零，由行列式为零可知对应 $X_i$ 恒零，原和消失。余下对 $b$ 平均时 $r_0=(b,vv')$ 与 $d_1=(b,\kappa_{C'})$ 互素，按 $r_0d_1\mid b$ 计数并乘回 $d_1$，仍省 $\gg R_0$ 的因子。

更细地，令 $c=X^{c_0},\ \chi=X^{-x},\ l_D=X^{-w_0},\ f=X^{-f_0},\ g_1=X^{g_0}$，$Y/Y_1=X^{d_y},\ \gamma=X^{z_\gamma},\ h_0=X^{z_h}$。这里 $0\le w_0\le x,\ 0\le f_0\le c_0$，略去 $\ll_\star$ 的尺度漂移。在这些参数的倍长盒内，甲折回四次方尺度后可计入的总节省为
$$
 S_{\rm gain}=7c_0+4x-2w_0+2f_0+2g_0+3d_y+2z_\gamma+z_h.      \tag{D6}
$$
其中 $7c_0$ 来自 $\sum_{c\asymp C'} c^{-3+1/4}\ll(C')^{-7/4}$。实际 $A_\ast,B_\ast$ 相对参考宽度的指数损失分别为
$$
 \begin{aligned}
 \ell_A&=2x-w_0+2f_0+2c_0+2g_0+d_y+z_\gamma+z_h,\\
 \ell_B&=x-2w_0+f_0+c_0+g_0-z_\gamma .
 \end{aligned}
$$
故 $\ell_A\le S_{\rm gain}$，$\ell_B\le S_{\rm gain}/2$。这些式子不要求两个频率盒的中心取整。

还有一个用于自适应 $\rho$ 的简化。若截频非空则 $B\ge1$，所以 $C\gg_\star X^{1-t-2\sigma}=X^{t-2\delta-2\tau-2d_s}$。当目标 $\rho=t-\beta-10^{-5}$ 时，后者的指数比 $\rho+\eta$ 大至少 $2\delta+3\tau+10^{-5}-2\eta$。于是 $d$ 一定足够选出指定因子，取实际 $\rho$ 后有 $w_0=0$（略去倍长盒常数）。

### 6. 在双完成之前决定如何保留 $k$

对剩下的块，不能先把 (D4) 用在每个 $k$ 上再声称有抵消。先固定 $v,v'$ 及两份频率表示，写
$$
 k=k_0+v(j_0+\gamma j_1),\qquad
 vG_0-v'F=k_0,\qquad G=G_0+j_0+\gamma j_1.
$$
$k_0$ 取模 $|v|$ 的代表，$j_0$ 取模 $\gamma$ 的代表。$j_1$ 落在长 $O(L_1)$ 的区间内，$L_1=V/L_D$，且 $|v|\gamma L_1\asymp K_1$。两个整数对角最多删去两点，可拆成至多三段。

* 第 4 节的三个互素条件中，$(D',\gamma z'_1z'_2)$ 不含 $j_1$，$n,\widetilde n\bmod\gamma$ 也不随 $j_1$ 变化。特别是附加扭曲只移动频率盒，不会在 $j_1$ 上留下任意权重。
* 直接在未经剪切的 $(u/U,D'/T)$ 坐标双 Poisson，频率盒的中心对整段 $j_1$ 相同。实权及其对 $j_1/L_1$ 的导数满足公共紧支撑下的 $X^{O(\xi)}$ 界，因 $\gamma L_1T/V=1$。分部积分后每个频率的总变差仍 $\ll_\star1$，允许用公共盒截频。
* 在 $c$ 上留下的是 $(u,D')\bmod c$ 的函数，参数只通过 $j_1\bmod c$ 进入。未归一完整和至多 $c^2$，除以局部基准 $c$ 后至多 $c$。把此周期并入第一个移位因子。

设 $R_0=X^r$，本节 $r=.0035$ 只表示截断指数。若 $m_{\min}$ 是该段 $m_\ast$ 的最小值，实际 $\log_X M$ 至少 $m_{\min}-4r$。由 $U\asymp Vh_0\gamma/Y_1$ 得
$$
 \log_X A_\ast\ge m_\ast+\beta-t-11r,\qquad
 \log_X B_\ast\ge m_\ast-\rho-4r.
$$
在基线中两者分别超过 $.055085,.08539$，远大于 $r$。频率个数与 $UT/M^2$ 相抵。对每个模式设 $E=(M,A,B')$，按下列互斥两类处理。

* 若 $E>R_0$，对每个固定 $k$ 先用 (D4)。任何平移盒上的相对个数至多
$$
 \ll_\star \sum_{\substack{d\mid M\\d>R_0}}
     (1/d+1/A_\ast)(1/d+1/B_\ast)\ll_\star R_0^{-2}.
$$
  再按第 4 节的次序平均 $b,k$。
* 若 $E\le R_0$，固定双频率，先沿**整个** $j_1$ 区间做下面的三次平移。完成后再用
$$
 \frac1{A_\ast B_\ast}\sum_{A,B'}E{\bf1}_{E\le R_0}
 \ll_\star\sum_{\substack{d\mid M\\d\le R_0}}
 d(1/d+1/A_\ast)(1/d+1/B_\ast)\ll_\star1 .
$$
  此处 $E$ 与 $j_1$ 无关。没有把那些 $\kappa_{C_1}$ 与 $M$ 不互素的 $j_1$ 从进程中逐点删去。

### 7. 三次平移及五项

对 $M$ 的每个局部完整和先除以 $p$。将 $6ch_0vv'E$ 在 $M$ 内的素因子全部放入 $P_1$，其积至多 $6R_0^6$。这些局部因子的乘积逐点 $\ll_\star cE$。理由是第 6 节已付 $c$，其余非退化项由第 4 节给出。若 $p\mid h_0\kappa_{C_1}$，相位只剩线性扭曲，支集为平面删去至多三条过原点的直线，或为空。非零扭曲的未归一和 $O(p)$，仅双零频才须 $p^2$。这解释了为何只支付 $E$ 的一次矩。

对余下素数用[局部计算](local.md)。所用外部输入是 [Fouvry–Kowalski–Michel 推论 3.4](https://arxiv.org/pdf/1405.2293#page=18)，取奇秩 3、八个顶点，含共轭。此时 $p>3,\ p\nmid h_0vv'\gamma$，且 $A,B'$ 不同时为零模 $p$。局部核逐点 $O(1)$，对三个非零局部步长，八项相关的所有加法扭曲完整和 $O(\sqrt p)$。这里需要含零扭曲、移位重合、分式扭曲常数项消失等情形，详见该局部复核。

按 $M=P_1P_2P_3Q$ 拆成两两互素周期。对任一长度 $O(L_1)$ 的区间及有界的 $P_i$ 周期因子 $D$，对余项 $f$ 补零，平均 $1\le u\le H_i=\lfloor L_1/P_i\rfloor$ 的平移 $P_i u$，再作 Cauchy。将因子界提出后，每次归一化的平方至多
$$
 \ll_\star H_i^{-1}+
 H_i^{-1}\sum_{1\le h<H_i}
 \left|L_1^{-1}\sum_j f(j+P_i h)\overline{f(j)}\right|.
$$
先用分部求和去掉实权，只需一致地估计任意子区间。这种平移逐次平方三次，先前对角项在八次方中依次为 $H_1^{-4},H_2^{-2},H_3^{-1}$。CRT 给 $Q$ 上的完整和
$\ll_\star\sqrt{Q(Q,h_1h_2h_3)}$。对每个非零 $h_i$ 按倍数计数，归一平均平方根公因子仅损约数幂。加法完成与几何和界给短区间的归一化费用 $\ll_\star \sqrt Q/L_1+Q^{-1/2}$，另乘上述平均公因子。取八次根后所得整体费用为
$$
 \ll_\star cE\left[
 (P_1/L_1)^{1/2}+(P_2/L_1)^{1/4}+(P_3/L_1)^{1/8}
 +(\sqrt Q/L_1)^{1/8}+Q^{-1/16}\right].                         \tag{D7}
$$
恢复 $|v|\gamma$ 个进程及频率均值，(D7) 取代 (D4) 原来的 $Mc h_0 K_1$ 预算时只须乘 $Mc K_1$ 和方括号。多出的 $h_0\ge1$ 可以放宽保留，以便沿用第 4 节求和。

### 8. 基线核账

取 $\log_X P_i$ 的目标依次为 $.09378,.087,.07345$，每次先放入指定素因子，再向上累乘，误差至多 $\eta$。第一个周期有空间容纳全部例外素因子，余模指数下界为 $.130595049996$。在 $\sigma,\mu,\rho$ 和三个移位周期取整后，(D7) 每项节省减去甲的超出量分别至少为

|第一移位|第二移位|第三移位|完成的短段项|完成的周期项|
|---:|---:|---:|---:|---:|
|$.0000222999915$|$.00002104999175$|$.000019174991875$|$.000019484366875$|$.0049357406169375$|

整数对角剩 $.000004949997$，例外切除剩 $.000129799992$。所有参数在各自区间内的检查都是仿射式的端点检查。见 [dispersion_check.py](dispersion_check.py)。辅助损失取小于这些余量和前面各步用到的更小正余量，最后按 Cauchy 的次数开根，得到 (D1)。这些数字不等于最终的 $\kappa$。

就这段推导而言，最危险的替换有三处。其一，若令任意模权进入频率表示集合，第 3 节的扩大就失去依据。其二，若不固定商模 $\gamma$，互素指示的附加扭曲会随 $j_1$ 改变。其三，若在 $E\le R_0$ 部分先对 $k$ 逐项取绝对值，(D7) 将不可用。上述次序避开了这些问题。这里只得到长区间的 Type II 估计，尚须与全素数分解及低模数处理配套。
