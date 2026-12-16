# 长区间全素数的分解与三自由变量估计

这份复核只处理高模数的分解、单自由变量和三自由变量。把[旧稿的第一步](../../PROGRESS-2026-12-14.zh.md#L727)与 [Triple.md 的 (T2)–(T3)](../pulse/Triple.md) 专门化到长区间，直接作三维 Poisson，去掉中间的 Mellin 分包。下文重证所需各步，唯一用到的深层输入为 §4 的 Fouvry–Kowalski–Michel 推论 3.4。**本文不证明任意系数的双线性估计，因而单凭本文不能宣布全素数分布指数。** [有理数及有限域复算](triple_check.py)可用 Python 3 直接运行。

## 1. 归约的口径

令 $X$ 充分大，$a\in\mathbb Z$ 可随 $X$ 任意选定，为所有模数的共同剩余类，无大小限制。取奇平方自由 $r$ 满足
$$
 X^{.49}\le r\le X^\Theta,\qquad (r,a)=1,\qquad P^+(r)\le X^\eta .
$$
本文验证 $\Theta\in\{.52514,.5258\},\ \eta=10^{-12}$，并给出三变量块在其他参数下的适用范围。定义
$$
 G_r(m)=\prod_{p\mid r}(1_{m\equiv a\bmod p}-1/p),\qquad
 M_r(m)=1_{(m,r)=1}\prod_{p\mid r}(1_{m\equiv a\bmod p}-1/(p-1)).
$$
取公共区间 $I\subseteq (X/2,X]$，考察
$$
 \sum_r \lambda_r\sum_{m\in I}\Lambda(m)G_r(m),\qquad |\lambda_r|\le1 . \tag{A}
$$
系数可任意选，所以控制 (A) 也就控制了逐模取绝对值后再求和。这里用完整 von Mangoldt 函数。需另证的双线性输入为某个与各层无关的 $\kappa>0$ 下，
$$
 \sum_r\lambda_r\sum_{m\asymp X^{1/2+\omega},\,n\asymp X^{1/2-\omega}}
   b_m d_n 1_{mn\in I}G_r(mn)\ll X^{1-\kappa},
 \quad 0\le\omega\le .1,\quad |b_m|,|d_n|\le X^{o(1)} . \tag{B}
$$
只需对下述分解生成的系数成立。变量和模数可切成二进块。满足 (B) 则 (A) 省固定幂，允许幂次略减。

证明完 (A) 后，去除平方素数幂的费用为 $X^{o(1)}(\sqrt X+X^\Theta)$，因展开 $G_r$ 后，单位剩余类模 $d\mid r$ 的平方根至多 $2^{\omega(d)}$ 个，此处 $\omega(d)$ 表示不同素因子的个数。更高次幂的费用为 $X^{1/3+\Theta+o(1)}$。对任意长 $L$ 的区间 $J$，逐模有
$$
 \sum_{m\in J}(|G_r(m)|+|M_r(m)|)\ll X^{o(1)}(1+L/r). \tag{C}
$$
确实，展成模 $d\mid r$ 的同余条件后，各项的绝对系数至多 $d/r+1/\varphi(r/d)$，每个类至多有 $1+L/d$ 个整数。这个界也包含 $m=a$。将前缀端点放在步长 $X^{1-\nu}$ 的公共网格上，$\nu$ 小于已有幂节省，网格内的余段先用 (C) 逐模控制。这样可允许各模各自选区间。分部求和去掉 $\log p$，保留所有素数，低段和从 $G$ 到普通偏差的转换另算。

本文所有 $X^{o(1)}$ 都只涉及固定对数幂、固定阶约数函数或 $O(1)^{\omega(n)}$，其自变量 $n\ll X^{O(1)}$。例如对固定 $k$，$\tau_k(p^b)\le k^b$，大素数处可用任意 $p^{b\epsilon}$ 支付，有限个小素数处用其关于 $b$ 的多项式增长即可。没有使用 $\tau(a-m)$ 的界。

## 2. 从全部素数到三个自由变量

写 $D=\mu\,1_{n\le X^{1/6}}$，$\delta_1$ 为卷积单位。$\delta_1-D*\mathbf 1$ 在 $n\le X^{1/6}$ 上为零，故其六重卷积在 $n\le X$ 上为零。与 $\Lambda$ 卷积，展开并使用 $\Lambda*\mathbf 1=\log$，得到逐点等式
$$
 \Lambda=\sum_{j=1}^6(-1)^{j-1}\binom6j
 D^{*j}*\mathbf 1^{*(j-1)}*\log\qquad(n\le X).
$$
分割各因子，$\mathbf 1$ 与 $\log$ 槽采用光滑二进分割，称为自由槽，可用相邻尺度光滑截止函数之差望远镜求和实现。无须再加硬上截点。各长度至少为 1，非空块的长度积 $\asymp X$，因子个数至多 12。将长度对数除以实际对数总和，所得数非负且和为 1。恢复到 $X$ 幂次只差 $O(1/\log X)$，保留在常数倍内。

选使两侧总和最接近的分割，记为 $1/2\pm\omega$。零指数槽随意并入余积。若 $\omega\le .1$，两侧分别卷积，直接交给 (B)。以下设 $\omega>.1$。重侧每一正项至少 $2\omega$，否则移到轻侧便能改善。重侧只能有一项或两项。

* 只有一项时其指数大于 $.6$，必为自由槽。固定余积 $c\ll X^{.4}<r$。在 $p\mid (c,r)$ 上 $G_p(cn)$ 恒为 $-1/p$。余模 $r/(c,r)>1$，其每一局部因子在完整周期上的均值为零。展开为同余类计数，各主项相消，故任意区间求和的误差至多 $O(\tau(r))$。对光滑权及可能的对数分部求和，总费用至多 $X^{.4+\Theta+o(1)}$。这里必须排除 $r\mid c$，否则均值未必为零。
* 两项记为 $u\ge v\ge2\omega$。交换重侧某一项和轻侧任意子集可知，轻侧没有子集和位于 $(v-2\omega,v)$ 或 $(u-2\omega,u)$。因 $u-v\le.5-3\omega<2\omega$，两区间的并为 $(v-2\omega,u)$。轻侧和 $u+v-2\omega\ge u$。若没有单项达到 $u$，则各项至多 $v-2\omega$，累加到首次超过 $v-2\omega$ 时，所得和至多 $2(v-2\omega)<v$，矛盾。最后一处用到 $v\le.25+\omega/2<4\omega$。

后一种情形有三个至少 $.2$ 的自由槽，因 $D$ 槽指数至多 $1/6+o(1)$。剩余变量并为 $c$，其长度指数
$$
 \beta\le v-2\omega\le .25-1.5\omega\le .1 .
$$
边界 $\omega=.1$ 确实不能按上述论证直接划归三槽，见 §7。

## 3. 小因子剥离与支撑

逐素数有
$$
 G_p(m)=M_p(m)-\frac{1_{p\mid m}-1/p}{p-1}.
$$
记 $G^0$ 为把 $a$ 改成 0 的 $G$，连乘得到
$$
 G_r(m)=\sum_{e\mid r}\frac{\mu(e)}{\varphi(e)}G_e^0(m)M_{r/e}(m).
$$
取 $\alpha=10^{-4}$。大 $e>X^\alpha$ 先提出 $X^{-\alpha+o(1)}$，余下放宽 $e$ 与 $q=r/e$ 的相互限制，两者仍分别平方自由，$q$ 仍与 $a$ 互素。对 $X/2<m\le X$，
$$
 \sum_{\substack{e\le X^\Theta\\\mu^2(e)=1}}|G_e^0(m)|
 \le \sum_{f\mid m}\sum_{k\le X^\Theta/f}1/k\ll X^{o(1)} .
$$
每个 $m$ 的表示数至多 $X^{o(1)}$，故余下对 $m,q$ 用 (C) 即可，总费 $X^{1-\alpha+o(1)}$。不能先假设固定 $m$ 时任意共同 $a$ 的 $M_q(m)$ 均有约数型总界。

对 $e\le X^\alpha$ 展开
$$
 G_e^0(m)=\sum_{f\mid e}\mu(e/f)\frac f e\,1_{f\mid m}.
$$
在 $m=c n_1 n_2 n_3$ 上，每个 $p\mid f$ 以四槽中非空子集作容斥，得到 $f_0\mid c,\ f_i\mid n_i,\ f_i\mid f$，至多 $15^{\omega(f)}$ 项。不同 $f_i$ 允许有公因子。固定这组约数，将 $n_i=f_i n_i'$ 代入，$c'=cf_1f_2f_3$，$f_0$ 的限制保留在 $c'$ 系数中。$c\mapsto c'$ 单射，余积权仍为 $X^{o(1)}$，自由权改尺度，$\log(f_i n_i')$ 仍光滑。$\sum_{e\le X^\alpha}\tau(e)15^{\omega(e)}/\varphi(e)\ll X^{o(1)}$。

令原模指数为 $t$，$u=\log_X e$。新模 $q\asymp Q=X^d$，新余积 $c'\asymp C=X^\sigma$ 满足
$$
 d=t-u,\quad .49\le t\le\Theta,\quad 0\le u\le\alpha,\quad
 0\le\sigma\le .1+3u<d, \tag{D}
$$
均忽略固定倍数引起的 $O(1/\log X)$。以下把 $c',n_i'$ 重命名为 $c,n_i$。若 $(c,q)>1$，则 $M_q$ 恒为零。将 $I$ 的端点向内光滑化，过渡宽度 $X^{1-\xi}$，其中 $0<\xi\le10^{-6}$。长度过短的区间可整体舍掉。用 (C) 和表示数界，总代价 $\ll X^{o(1)}(X^{1-\xi}+X^\Theta)$。也可先对原核光滑化再拆出 $e$。

## 4. 三维 Poisson 及有限域输入

记 $U=U_1U_2U_3$，$CU\asymp X$。对固定 $q,c$ 令
$$
 F_c(z)=\Phi(cU z_1 z_2 z_3/X)\prod_{i=1}^3 W_i(z_i),
$$
其中 $\Phi$ 为上一节的光滑区间权。各 $W_i$ 支撑在固定紧正区间，任意固定总阶 $j$ 的 $F_c$ 偏导数为 $O_j(X^{j\xi+o(1)})$。在三坐标的模 $q$ 剩余类上展开周期化光滑函数的 Fourier 级数，得
$$
 \sum_{\mathbf n\in\mathbb Z^3}M_q(cn_1n_2n_3)F_c(n_i/U_i)
 =\frac U{q^2}\sum_{\mathbf h\in\mathbb Z^3}
 K_q(h_1 h_2 h_3/c)\,\widehat F_c(h_i U_i/q), \tag{E}
$$
用 $e(x)=\exp(2\pi i x)$，$\widehat F(\lambda)=\int F(z)e(-\lambda\cdot z)\,dz$。具体地，
$$
 K_q(v/c)=\prod_{p\mid q} K_p(a\bar c\,\overline{q/p}^{\,3}v),\qquad
 K_p(x)=1_{x\ne0}\left(\mathrm{Kl}_{3,p}(x)+\frac1{p(p-1)}\right),
$$
$$
 \mathrm{Kl}_{3,p}(x)=\frac1p\sum_{b,d\in\mathbb F_p^\times}e_p(b+d+x/(bd)),\qquad e_p(x)=e(x/p).
$$
若某个 $h_i\equiv0\bmod p$，先沿该变量求和，单位中心化使局部和为零。否则用同余条件确定第三变量，前两个变量分别按对应的非零局部频率伸缩，得 $p\,\mathrm{Kl}_{3,p}$。减去三份单位和的乘积除以 $p-1$，即补 $1/(p-1)$。完整离散和为 $qK_q$，说明 (E) 的归一化。中国剩余定理产生的 $\overline{q/p}^{\,3}$ 必须保留到求相关时。

**局部相关。** 对 $A,B\in\mathbb F_p^\times$，
$$
 \sum_{v\bmod p}K_p(Av)=0,\qquad
 \sum_{v\bmod p}K_p(Av)\overline{K_p(Bv)}
       =p1_{A=B}-p/(p-1). \tag{F}
$$
主乘法特征对应的 $\mathrm{Kl}_{3,p}$ 总和为 $-1/p$，由修正项消去。非主特征 $\chi$ 的变换为 $\tau(\chi)^3/p$，其中 $\tau(\chi)=\sum_{t\ne0}\chi(t)e_p(t)$。展开平方并按两变量之比求和给 $|\tau(\chi)|^2=p$，再按乘法特征正交便得 (F)。

若 $h\not\equiv0\bmod p$，对一份或两份局部因子的乘积作完整加法扭曲 $e_p(hv)$，均有 $O(\sqrt p)$ 界。此处用的是 Fouvry、Kowalski、Michel，[A study in sums of products，§3.3，推论 3.4，第 18 页](https://arxiv.org/pdf/1405.2293#page=18)。取奇秩 3、项数 1 或 2、映射为 $\mathrm{PGL}_2(\mathbb F_p)$ 中的非零伸缩，每项取恒等或复共轭。推论的 $h\ne0$ 分支允许伸缩相同或相差负号，无须另证 3-normal。这里的两伸缩在有限仿射线上均无极点，唯一可能要删去的零输入在显式和下值为 $1/p$，按零延拓也无代价。常数修正总共 $O(1)$，从 $|\mathrm{Kl}_{3,p}|\le p$ 已可见。$p\mid h$ 则只用 (F)，不把非零扭曲推论外推。此项直接套用已发表推论所给的 Kloosterman 和族，无额外的单值群或分歧假设。

对两个模数 $q,q'$ 取 $R=[q,q']$，$\mathcal K(v)=K_q(v/c)\overline{K_{q'}(v/c')}$。若 $q\ne q'$，至少有一个素数只出现一次。若 $q=q'$，两处伸缩在 $p\mid q$ 上相同当且仅当 $p\mid c-c'$，此处用到 $a$ 为共同单位。故
$$
 \frac1R\left|\sum_{v\bmod R}\mathcal K(v)\right|
 \ll X^{o(1)}1_{q=q'}\frac{(q,c-c')}{q},\qquad
 \left|\sum_{v\bmod R}\mathcal K(v)e_R(\ell v)\right|
 \ll X^{o(1)}\sqrt{R(R,\ell)}. \tag{G}
$$
后一式保留了所有局部零扭曲，无须 $q,q'$ 在预选公因子之外互素。

## 5. 实权分离、平方和完成

以 $|h_i|\le H_i=X^{2\xi}Q/U_i$ 作公共截断。截断外取 $|h_i|U_i/q$ 最大的一维反复分部积分。该量至少为常数乘 $X^{2\xi}$，每次微分仅付 $X^\xi$，额外留四次衰减使整个频率和收敛。由局部定义得 $|K_q|\le q^{1+o(1)}$，故截尾可省任意固定幂。任一 $H_i<1$ 时无非零项。否则记
$$
 B=Q^3/U,\qquad B'=H_1H_2H_3=X^{6\xi} B\ge1.
$$
直接在 (E) 右侧的积分中换元 $z_i=(q/Q)w_i$，得到
$$
 \widehat F_c(h_i U_i/q)
   =(q/Q)^3\int F_c((q/Q)w)\ e\left(-\sum_i h_i U_i w_i/Q\right)\,dw .
$$
积分区间放在固定紧盒内，振幅取决于 $q,c,w$，相位与 $q,c$ 无关。固定 $w$，把三个频率乘积合并为**带符号整数** $v$，得到独立于 $q,c$ 的系数 $b_v(w)$，模至多 $4\tau_3(|v|)$，$0<|v|\le B'$。因此长区间情形完全不需要对实驻相作渐近展开，也没有窄 Mellin 包遗漏频率符号的问题。此处真实成本已计入 $X^{6\xi}$，不能据此将论证照搬到短区间。

对每个 $q$ 在截频前选一次分解 $q=q_0y$，$y\asymp Y=X^s$，按 $y$ 的大小分层。除去可忽略的幂损失，(E) 按 $q,c$ 加权求和后除以 $X$，只需界
$$
 \frac{B'}{Q}\frac1{QCB'}
  \sum_{q_0,v} b_v(w)
      \sum_{y,c} a_{q_0,y,c}(w)K_{q_0y}(v/c),\qquad |a_{q_0,y,c}(w)|\ll X^{o(1)} .
$$
系数吸收了 $U/q^2$ 的有界尺度比、积分振幅、限制条件及所有原权。对 $(q_0,v)$ 作 Cauchy，外层项数 $\ll(Q/Y)B'$，把非负内平方和用固定的光滑上包 $\psi(v/B')$ 支配，$\psi\ge1$ 于 $[-1,1]$。展开后的归一化平方除去 $(B'/Q)^2 X^{o(1)}$，至多
$$
 \frac1{(Q/Y)(YC)^2}
 \sum_{q_0,y,c,y',c'}
 \left|\frac1{B'}\sum_{v\in\mathbb Z}\psi(v/B')\mathcal K(v)\right|. \tag{H}
$$
在括号中按周期 $R$ 展开，得 $R^{-1}\sum_\ell\widehat\psi(\ell B'/R)\sum_{v\bmod R}\mathcal K(v)e_R(\ell v)$。零频由 (G) 强制 $y=y'$，且
$$
 \sum_{c'\asymp C}(q,c-c')/q
 \le \sum_{f\mid q}(f/q)O(1+C/f)
 \ll X^{o(1)}(1+C/Q).
$$
故 (H) 的零频贡献至多 $X^{o(1)}(1/(YC)+1/(YQ))$。这两项都包括真实对角 $c=c'$，无需把 $c$ 当作遍历完整剩余系。

非零频用
$$
 \sum_{\ell\ne0}\sqrt{(R,\ell)}|\widehat\psi(\ell B'/R)|
 \ll\sum_{f\mid R}\sqrt f\sum_{n\ge1}(1+nfB'/R)^{-2}
 \ll X^{o(1)}R/B' .
$$
这里第二个和从 1 开始，故 $R<B'$ 时也无额外常数。由 (G) 和 $R\le q_0yy'\ll QY$，非零频费用为 $X^{o(1)}\sqrt{QY}/B'$。合并后得到长区间版 (T2)，其中将括号内 $B'$ 放宽为 $B$，
$$
 X^{2d-1+\sigma+6\xi+o(1)}
 \left(\frac1{YC}+\frac1{YQ}+\frac{\sqrt{QY}}B\right)^{1/2}. \tag{I}
$$

## 6. 余量与参数范围

(I) 中的三个费用指数，除去 $6\xi+o(1)$，依次为
$$
 \frac{4d-2+\sigma-s}2,\qquad
 \frac{3d-2+2\sigma-s}2,\qquad
 \frac{3d+2\sigma+s-2}4 .
$$
因而 (T3) 在长区间的充分条件为
$$
 4d-2+2\sigma-\min(d,\sigma)+12\xi<s<
 2-2\sigma-3d-24\xi . \tag{J}
$$
要求有固定正余量并实际选得约数。按 (D)，若旧余积上界用 $\beta_0$ 代替 $.1$ 且 $\beta_0+3\alpha<.49-\alpha$，则左端至多 $4\Theta-2+\beta_0+12\xi$，右端至少 $2-2\beta_0-3\Theta-3\alpha-24\xi$。在 $q$ 的素因子中按固定次序累乘，首次达到 $X^{s_0}$ 时，得到 $s\in[s_0,s_0+\eta]$，二进分层误差为 $O(1/\log X)$。只须 $0<s_0<.49-\alpha$，且
$$
 4\Theta-2+\beta_0+12\xi<s_0,\qquad
 s_0+\eta< 2-2\beta_0-3\Theta-3\alpha-24\xi .
$$
原稿 $.20056$ 和 $.22458$ 是 $\Theta=.52514$ 时尚未扣除辅助损耗的两端，不能把它们直接当作可选约数。取 $\eta=10^{-12},\alpha=10^{-4},\xi=10^{-6},\beta_0=.1$，计算如下。

| 模数上界 $\Theta$ | $s_0$ | 左端上界 | 右端下界 | (I) 省幂下界，扣除 $o(1)$ 前 |
|---|---|---|---|---|
| .52514 | .210 | .200572 | .224256 | .00356399999975 |
| .5254 | .210 | .201612 | .223476 | .00336899999975 |
| .5255 | .210 | .202012 | .223176 | .00329399999975 |
| .5258 | .210 | .203212 | .222276 | .00306899999975 |
| .526 | .210 | .204012 | .221676 | .00291899999975 |
| .528 | .214 | .212012 | .215676 | .00041899999975 |

最后一行覆盖到 $.528$ 的**三自由变量块**，不说明 (B) 能达到该数值。若只看约数窗口的宽度，条件是 $7\Theta+3\beta_0+3\alpha+36\xi+\eta<4$。令辅助损失趋零，$\beta_0=.1$ 给 $\Theta<37/70$。基线的瓶颈不在 (J)。

## 7. 缩短双线性范围时，究竟剩下哪些组合

这里给出一个额外的分解结论。若希望把 (B) 的上限从 $.1$ 降至 $.09$ 与 $.1$ 之间，考察 $.09<\omega\le .1$，令 $\Delta=.1-\omega$。除了 §2 的一长槽、三自由槽两类（后三槽的余积上界要改为 $.1+1.5\Delta$），还只需防守两种形状。

* 五个自由槽，每个在 $[.2-2\Delta,.2+3\Delta]$。
* 四个自由槽，其中一个在 $[.4-4\Delta,.4+\Delta]$，另外三个在 $[.2-2\Delta,.2+3\Delta]$。

两种形状的余积指数都至多 $2.5\Delta$。这里列的是覆盖，分支可以按以下判定顺序唯一选定。

**证明。** 重侧每项至少 $2\omega$，故至多三项，且都超过 $1/6$。一项时按 §2 计数，余积指数小于 $.41<.49$。其余情形令重侧最小项为 $v$，轻侧不能有子集和位于 $(v-2\omega,v)$。因为 $v\le.25+\omega/2<4\omega$，所有小于 $v$ 的轻侧项总和至多 $v-2\omega$，否则累加到首次越界就矛盾。轻侧至多有两项达到 $v$，因为 $3v\ge6\omega>.5-\omega$。

若重侧三项，每项至多 $.5-3\omega$，且 $v-2\omega\le(.5-5\omega)/3$。轻侧至少有一项达到 $v$。有两项时也都至多 $.5-3\omega$，给出五槽型。有一项时该项至少 $.5-\omega-(.5-5\omega)/3\ge4\omega$，给出四槽型。

若重侧两项 $u\ge v$，先看轻侧是否有一项达到 $u$。若有，取这三槽，余积至多 $v-2\omega\le .1+1.5\Delta$。若无，轻侧达到 $v$ 的项必须落在 $[v,u-2\omega]$。只取一项时，轻侧和至多 $u-2\omega+v-2\omega=.5-3\omega$，矛盾。故恰有两项，$u\ge v+2\omega\ge4\omega$，$v\le.25-\omega/2$。两项上界为 $u-2\omega\le.5-3\omega$，余积至多 $v-2\omega\le .25-2.5\omega$，仍给出四槽型。证毕。

**为什么 (J) 的富余不能直接解决这两种形状。** 在 $\omega=.1$，$(.2,.2,.2,.2,.2)$ 与 $(.4,.2,.2,.2)$ 都没有落入 $(.4,.6)$ 的子集和，取最大的三个自由槽后，余积仍分别为 $.4,.2$。在 $\Theta=.52514$，即使忽略所有辅助损失，$4-7\Theta-3\sigma$ 已分别是 $-.87598,-.27598$。若机械地改作 $k$ 自由槽 Poisson，局部归一化的因子改为 $q^{-(k+1)/2}$，频率积长约 $Q^k/U$，因而 (H) 外的平方前因子为 $X^{(k+1)d-2+2\sigma}$。即使假定局部相关同样有利，沿用 $1/(YC)$ 的对角估计也要 $s>(k+1)d-2+\sigma$。$k=4$、$d=.52514$、$\sigma=0$ 时要求 $s>.6257>d$，$k=5$ 更差。这里仅排除照搬本篇的这套上界，不能据此断言更精细的多变量方法不可能。
