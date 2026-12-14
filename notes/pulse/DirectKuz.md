# 谱矩、双平方与直接窗的独立核对

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文是纸面审查记录，依赖所列谱公式和估计。没有声称获得 $0.817$ 的逐目标素数下界。原始记号沿用[谱矩稿](Spectrum.md)、[反射稿](ReflectionKuz.md)和[直接窗稿](Detuned.md)。[0.895 的独立复核稿](Direct895.md)另有参数与双平方的细节。

## 1　规范化与单指标二矩

[Blomer、Harcos、Michel 第 702–706 页](https://www.numdam.org/item/10.1016/j.ansens.2007.05.003.pdf#page=6) 的 §2.1 允许整数层、层外同时本征正交基和旧型。(2.14) 对平凡特征的谱大筛可对任意复系数使用，指标不必与层互素。其长度项 $M^{1+\varepsilon}/q$ 的微小幂可吸收。(2.15) 中全纯单项已是 $O_*(T^2)$，Maass 单项有额外的 $m^{2\theta}$，后者不能直接当作 (S3)。

[Young 第 29–30 页 (10.1)](https://arxiv.org/pdf/1710.03624#page=29) 以 $\nu_j(m)=\sqrt{4\pi m/\cosh(\pi t_j)}\,\rho_j(m)$ 作归一化，对应 (S3) 中的 $r_j(m)=\sqrt m\,\rho_j(m)$ 与正谱测度，相差绝对常数。固定 $V$ 的 $h_V$ 在实谱与 $|\Im t|\le7/64$ 的离散例外谱均非负，$V=1$ 覆盖紧段。常数谱不用。对角 $\int t\tanh(\pi t)h_V(t)\,dt\ll V^2$。

同号核可直接核对常数。由 [DLMF 10.27](https://dlmf.nist.gov/10.27) 与 [10.32.9](https://dlmf.nist.gov/10.32#E9)，
$$
 \frac{\pi i}{\sinh\pi t}(J_{2it}(x)-J_{-2it}(x))
 =2(K_{2it}(ix)+K_{2it}(-ix))
 =4\int_0^\infty\cos(x\cosh u)\cos(2tu)\,du .
$$
各式可以按原稿先作光滑配对或正实部正则化。将谱矩稿 (S4) 前的积分在 $\pm t$ 配对，得到
$G_V(x)=(4/\pi)\int_0^\infty F(u)\cos(x\cosh u)\,du$。
函数 $g=t(t^2+1/4)\tanh\pi t$ 在 $|\Im t|\le1$ 的两个近极点确已消除。按 Leibniz 公式，$V^{-2}g(t)e^{-t^2/V^2}$ 的四阶导数在两条所需水平线的 $L^1$ 范数 $O(V^{-2})$。其中 $g^{(4)}$ 自身可积，低阶项由次数 $3-j$ 的多项式和高斯导数给出。额外乘 $t$ 后，相应范数 $O(V^{-1})$。因此
$$
 |F(u)|\ll\min(V^2,V^{-2}|u|^{-4}e^{-2|u|}),\qquad
 \|F\|_\infty+\|F'\|_1\ll V^2.
$$
第一式给 $\int |F(u)|(\cosh u-1)\,du\ll V^{-1}$，由 $f(0)=0$ 可减 $\cos x$。第二式配相位的二阶导数下界 $x$。由此得到 (S4) 的两项。

将 $c=qk\asymp C$ 代入 Weil 界，局部公因子满足
$$
 \sum_{k\le2C/q}\sqrt{(m,qk)}
 \le \sqrt{(m,q)}\sum_{d\mid m}\sqrt d\,\lfloor 2C/(qd)\rfloor
 \ll_* (C/q)\sqrt{(m,q)} .
$$
不存在迫使另加 $+1$ 的短剩余类，因为这里是整倍数计数。故该段代价
$$ \ll_*\frac{\sqrt{(m,q)}}q
    \min\{m/(V\sqrt C),\,V^2 C/\sqrt m\}. $$
在 $C=m/V^2$ 两项同为 $\sqrt m$。交点在允许区间左边时直接对右尾求和。无穷尾上的约数损失可取 $\varepsilon<1/4$，整个结果 $\ll_* \sqrt{m(m,q)}/q$。同号二矩的谱项全非负，故可分别取出 Maass 和 Eisenstein 部分，证得 (S3)。

## 2　稀疏端的 Hecke 合并

把 $z=\sigma du,\ \ell=\tau v$，其中 $\sigma,\tau$ 仅有层内素因子，$d\mid N$ 取自对 $\lambda_f(Nz/\sigma)$ 的 Möbius 反演，$u,v$ 皆为层外指标。对允许的 Atkin–Lehner 尖点，层外 Hecke 作用对易，其平移相位预先放入数列。负号指标也满足同一层外关系。任一端带共轭时先在绝对值内整体取共轭，改为共轭原数列。于是大指标 $N/d$ 的本征值能合到第二端的 $r_{\mathfrak b,f}(\tau)$。余下两个 Hecke 和的乘积在第一端用
$$
 \gamma_k=\sum_{ij=k}\sum_s u_{si}v_{sj},\qquad
 \sum_k|\gamma_k|^2
 \le\max_{k\le MR}\tau(k)
    \left(\sum_m\tau(m)|u_m|^2\right)
    \left(\sum_n\tau(n)|v_n|^2\right)
$$
控制。内和沿 $s$ 分别用 Cauchy，再分别数约数，无额外区间长度。其谱大筛最大指标 $\sigma MR\le ZL/(d\tau)$。另一端用
$$
 (N\tau/d,q)\le\tau,\qquad
 \big(\int_T |r_{\mathfrak b,f}(N\tau/d)|^2 d\mu\big)^{1/2}
 \ll_* \sqrt{\tau}(T^2+\sqrt N/q)^{1/2}.
$$
$\sqrt\tau$ 恰好被第二数列的长度平方根支付。$q$ 的素因子支撑下、限制在固定多项式范围内的 $\sigma,\tau$ 数目各为 $N^{o(1)}$，可由 $\sum_{\sigma\mid q^\infty}\sigma^{-\varepsilon}$ 的 Euler 积推出。故 (S7) 保留 $\|a\|_2$，不用第一数列的最大值或稠密界。

## 3　局部常数、延拓和尖点

在 $p\mid g$ 时，局部变量 $m$ 只在单位群上取值。两处命中类分别为 $N\bar n,N\overline{n'}$，同类恰当 $p\mid k$。将两个中心化因子相乘，两个交叉项各减去 $1/(p-1)$ 倍的单独相位，常数项为 $C_p(j)/(p-1)^2$。这得到 (K3)。被选为极点处的单位掩码要内留，额外一份掩码才可在第二次 Cauchy 后去掉。$D$ 虽移除了这些常数点的逆元相位，仍出现在每个余下的逆元系数中。

消去模数长边系数后，只有在对 $c$ 的非负平方和上才可光滑扩展 $c$。在非平方自由或 $(c,N)>1$ 处使用原稿指定的单个模 $c$ 逆元相位定义，内平方仍保留 $(c,DB)=1$。扩展后第一、三份模数同色，第二、四份为另一色，异色互素。$A_0\equiv0\bmod B_1,\ A_0\equiv1\bmod B_2$ 时，$n''=n+ck A_0$ 同时实现两极点，且 $n''\equiv n\bmod c$。合并的相位是 $e_{cB}(N\bar D Z\overline{n''})$，这里 $Z=(j_1w-j_2v)/\Delta$。Poisson 频率 $\ell$ 从 $n=n''-ck A_0$ 得 $e_B(-\ell k A_0)$，与 $c$ 无关。剩余的连续实相位用原始 $n$，仍有 $D$ 在分母中。

[Pascadi 第 13 页式 (3.12)](https://arxiv.org/pdf/2404.04239#page=13) 的逆元方向可以独立核对。写 $r=D,\ s=B s_1,\ (r,s)=1$，取 $rl-sh=1$。从 $\infty$ 到 $1/s$ 的缩放取
$$
 \sigma=\begin{pmatrix}\sqrt r&h/\sqrt r\\s\sqrt r&l\sqrt r\end{pmatrix}.
$$
$\Gamma_0(rs)\sigma$ 中左下角为 $sc_1\sqrt r$ 的矩阵恰为
$$
 \begin{pmatrix}A\sqrt r&B'/\sqrt r\\sc_1\sqrt r&D'\sqrt r\end{pmatrix},
 \qquad rAD'-sc_1B'=1.
$$
反向验证只需右乘 $\sigma^{-1}$，所得左下角为 $rs(c_1 l-D')$。因此 $(r,c_1)=1$，$D'$ 遍历模 $sc_1$ 单位类，$A\equiv\overline{rD'}\bmod sc_1$。广义和等于 $S(m\bar r,n;sc_1)$，换回归一化时须乘 $\sqrt r=\sqrt D$。这证明 (K8)，即使 $s_1\mid B$ 导致层含平方因子也适用。

## 4　共振、非共振与小参数

[Pascadi 第 15–16 页 (3.18)–(3.27)](https://arxiv.org/pdf/2404.04239#page=15) 给出相关变换及谱权。对同号大实相位，在归一化积分中置 $s=s'_0 e^v$。相位变为 $\pm\beta z\cosh v$，$z$ 为 Kuznetsov 变量。提出 $\exp(\pm i\beta z)$ 后，$u'=2\sinh(v/2)$ 使余相位二次化，振幅导数的费用为 $(\beta R_*)^{-1/2}$ 乘小幂。$c/P$ 与 $|\ell|/L_*$ 的依赖被光滑分离后，各 $Z,j_1,j_2$ 标签可以各自带权。小参数或异号不能直接使用这个驻相表达式。若 $\max(A_*,C_*)$ 大而没有驻相，归一化的积分先反复分部积分。若两个参数均小，只需光滑权。

反射处 $\beta=\sqrt{X/N}$ 为常数量级且至多 1。全纯角积分的近零集合宽 $O(R_*^{-1/2})$，每次分部积分代价 $O(\sqrt{R_*}+R_*\sqrt{1-\beta})$。同号 Maass 的 $\cosh u-\beta\ge u^2/2$ 给出同样或更强的衰减。外部驻相的 $R_*^{-1/2}$ 与此处的 $R_*^{-1/2}$ 合并。谱长度平方受 $R_*+R_*^2(1-\beta)$ 控制，故反射上界为 $N^{.183+o(1)}$，此处另允许原稿的 $O(\eta)$ 指数损失。

直接窗 $\beta\le\sqrt3/2$。由 [DLMF 10.9.2](https://dlmf.nist.gov/10.9#E2) 的全纯角表示，$\cos u\pm\beta$ 的根均为一致简单根，$j$ 阶幅度导数的 $L^1$ 范数 $\ll_j R_*^{j-1}$。同号 Maass 的 $\cosh u-\beta$ 一致远离零。异号核由
$$
 K_{2it}(z)=\tfrac12\int_\mathbb R e^{-z\cosh u+2itu}\,du
$$
沿两个方向分别移至 $\pm i(\pi/2-\delta)$，乘回相应的 $e^{\pm\pi t}$ 后平均，令 $\delta\downarrow0$，得
$$
 \cosh(\pi t)K_{2it}(z)
 =\tfrac12\int_\mathbb R \cos(z\sinh u)e^{2itu}\,du.
$$
极限按光滑测试函数配对，在 $z$ 上反复分部即可控制 $u$ 的两尾。$\sinh u$ 在零点处导数非零，于是同样有 $R_*^{-1}(1+|t|/R_*)^{-j}$。离散例外谱额外的 $e^{|u|}$ 由尾衰减吸收。$R_*<1$ 时用上述文献 (3.19)–(3.21) 即可付 $R_*^{-1}$ 与小幂。高实谱 dyadic 尾以衰减次数大于 2 足够。由
$R_*\ll N^{(1-a-b)/2+O(\eta)}$
可取统一平方谱长 $N^{1-\rho+O(\eta)+o(1)}$。其中不能省去 $1/\beta$ 对直接窗 $R_*$ 的影响。

## 5　差频率稀疏性与最后的指数

固定 $\Delta\asymp N^u$，$v'=v/\Delta,\ w'=w/\Delta$。按两个乘积 $j_1w'$ 与 $j_2v'$ 计，每个仅有约数个拆法。在 $|Z|\asymp Z_*$ 层，第一乘积至多 $O_*(H_0 V/\Delta)$ 个选择，另一个至多 $O(Z_*)$ 个。若无非零整数频率则无需此估计。按 $(V/\Delta)^2$ 归一化后，频率对平均个数 $\ll_* Z_* H_0\Delta/V$，另允许 $N^{O(\eta)}$。由每个 $Z$ 上重数 $N^{\omega+O(\eta)}$ 和 Cauchy，平均稀疏端范数至多
$$
 \ll_* N^{\omega/2+O(\eta+\epsilon)}H_0\sqrt{Z_*/Z_{\max}} .
$$
因此在很小的 $Z_*$ 上仍保留 (K14) 所需平方根。这一步须跨 $v',w'$ 平均。

在直接窗令 $\xi=(1-a-b)/2$，反射中等于 $\zeta$。把频率范数代入 (S7)，(K7) 前因子、(K8) 的 $\sqrt D$、$R_*^{-1}$ 以及频率规模合成
$$
 -p_0-2\gamma-u+\gamma/2-\xi+\omega/2+E+(Q+p_0-a-\gamma)/2
 =Q-\tfrac12-2\gamma-u+(\omega+E-t'+u)/2 .
$$
第一谱项的指数随 $Q_0-Q=t-t'+u$ 至多增加其一半，第二谱项不增加。由 $E\le E_0$、$\omega\le\gamma+u+O(\eta)$，余下差额至多 $-2\gamma-u+\omega/2\le O(\eta)$。所以 (K13) 与 (D1) 均闭合各自声明的参数区间。此结论要求原始模数权可分离、两份因子选择不依赖释放的 $c$ 或算术变量。

## 6　与 0.895 全局检查的关系

[0.895 复核稿](Direct895.md)独立使用原先的一维完成和额外移位，未调用这里的 Kuznetsov 节省。其 334 档中，单、双侧全取分别有 46、59 档，原始 (P1) 最后一式最小余量为 $.00152,.00164$。其余 229 档用旧移位。直筛在 $a=.403$ 两路均有余量，最紧的三平滑变量净节省为 $7/60000$。这里的新估计可以另作改进输入，仍须逐一核对模数分解、非均衡盒、三变量支路与最终积分。
