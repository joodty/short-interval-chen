# 直筛各尺度的实相位余量与四分之三分组

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026-12-14，补充[非共振稿](Detuned.md)、[第二频率变换稿](ReflectionDual.md)与[三平滑变量稿](Triple.md)。本文不报告完整筛常数。

## 1　只在直筛使用的较短谱长度

记基准为 $\rho$，实际乘积尺度 $N^\mu$，满足
$$
 \rho\le\mu\le1,\qquad 0\le2\zeta\le\mu-\rho,\qquad
 K=1-\rho,\quad k=1-\mu,\quad \xi=(k+2\zeta)/2 .
$$
令
$$
K_2=k+(\mu-\rho)/2=K-(\mu-\rho)/2 .
$$
保持 [V1–V2](ReflectionDual.md) 的全部直筛前提及 $B_*=y+t_2$。可采用
$$
 Q_2=\min\{Q_0,\ B_*+K_2+\tfrac7{64}\max(0,Q_0-B_*-2K_2)\}, \tag{W1}
$$
$$
 Q_0-\frac12-\frac{t-E_0}2+
 \frac12\max(K,\tfrac12-Q_0)+
 \frac12\max(K_2,Q_2-(b-a))<0 . \tag{W2}
$$
第一处最大值仍用 $K$。以下核对代价，特别是实相位节省只用一次。

写 $u_Z,u_L$ 如 [V8](ReflectionDual.md)，实相位两尺度为 $N^{\zeta-u_Z},N^{\zeta-u_L}$，几何测试变量
$$
R=N^{\xi-(u_Z+u_L)/2},\quad \beta=\sqrt{X/N}\asymp N^{-k/2}.
$$
省略 $N^{O(\eta+\epsilon)+o(1)}$。谱的平方尺度记 $T^2=N^\kappa$。以下始终有 $\kappa\le K$，只对第二个最大值改进。

### 1.1　驻相存在

当两实尺度的较大者超过预留小幂时，非驻相部分可略。于是 $u_Z=u_L=v$（允许小幂尺度误差），$\lambda=\zeta-v\ge0$。由[非共振稿 §2](Detuned.md)，(D3) 的 $R^{-1}$ 来自**单独的 Bessel 变换**。在其前面，连续积分二次化产生了 $(\beta R)^{-1/2}$，原稿将此因子上界取为 1。这里保留
$$
(\beta R)^{-1/2}=N^{-\lambda/2}.
$$
共振稿中另一个 $R^{-1/2}$ 变换的写法只适用于反射，不能混用。本节继续按 (D3) 付 $R^{-1}$，与 (D2) 中的 $\sqrt{Z_* L_*}$ 合并。谱段取 $\kappa=2\xi-2v=k+2\lambda$。

把额外的 $-\lambda/2$ 只移入第二个最大值，$T^2$ 项成为 $\kappa-\lambda=k+\lambda\le K_2$。以 $\delta=b-a$，(V8) 原长度项至多 $Q_0-\delta$，对偶长度项至多
$$ \kappa+B_*-\delta+\gamma+u_L-u_Z-\lambda
    \le K_2+B_*-\delta+\gamma . $$
$\gamma/2$ 仍可由 (V8) 后的余量吸收。连续谱的 $T$ 费用由两处最大值支付，且它与尖点谱共享同一实相位因子。因而可用 (W1)–(W2)。

### 1.2　两实相位均小

现在 $u_Z,u_L\ge\zeta$。令 $z'=u_Z-\zeta,\ l'=u_L-\zeta$。若 $R\ge1$，则 $\kappa=2\xi-u_Z-u_L=k-z'-l'$。第二个最大值的谱长项至多 $k$，对偶长度项中 $\kappa+u_L-u_Z=k-2z'\le k$，故仍可用 (W1)。

若 $R\le1$，则 $v=z'+l'-k\ge0$。按 (V9) 吸收小测试变量的 $R^{-7/32}$ 后，去掉 $-\delta$ 及可付的 $\gamma$，原式与对偶式分别至多
$$
 Q_0-k-2\zeta-(2-2\theta)v,\qquad
 B_*+k-2z'+2\theta v,\qquad \theta=7/64 .
$$
取较小者，在交点或 $v=0$ 处至多
$$
 B_*+k+\theta\max(0,Q_0-B_*-2k-2\zeta)
 \le B_*+K_2+\theta\max(0,Q_0-B_*-2K_2).
$$
最后一步先去掉 $-2\zeta$，再由 $1-2\theta>0$ 得到单调性。仍可取原式给出的上界 $Q_0$。这里未再使用任何驻相节省。

### 1.3　上游分组的一种选择

对直筛的 Heath–Brown 分组阈值可考虑
$$
 \tau(\mu)=m(\mu)+(\mu-\rho)/2,\qquad
 m(\mu)=m_0-(\mu-\rho)/18 . \tag{W3}
$$
三平滑变量稿 (T4) 对 $2\sigma\le3\tau-\mu$ 与 $2\lambda\le\mu-\rho$ 的最坏检查
$$
14(D+\lambda)+9\tau<11\mu
$$
由 $14D+9m_0<11\rho$ 推出，因为 $\mu-\rho$ 的净系数恰为零。这仅保证宽度。仍需单独检查 Rosser 实际因子、标记几何、耦合的二进层、$5\tau<2\mu$、长平滑边等条件。也可以把 $m(\mu)$ 的下限抬高，但必须重查 (T4) 或更强支路。

## 2　四分之三分组

这是只使用真实因子的离散引理。固定某个模数分解 $d=x+y$，给定 $y$ 的全部素因子指数（每个素数至多出现一次）。$y\le Y$，$D\ge d$，$R_0=b-D-\epsilon_0$，其中 $\epsilon_0>0$ 为固定余量。假设
$$
 R_0\ge\tfrac25Y,\qquad
 \max e_i\le\tfrac34Y,\qquad
 \text{除最大一枚外所有 } e_i\le R_0 . \tag{W4}
$$
则可各自从两份 $Y_0$ 中选取指数 $t_1,t_2$，使
$$
 E_0+\epsilon_0\le y-R_0\le t_1+t_2\le\tfrac34Y,\qquad
 t_2\le\tfrac14Y . \tag{W5}
$$

若 $y\le3Y/4$，取第一份全体即可。否则记 $\ell=y-3Y/4\le Y/4$。若能丢弃一个和在 $[\ell,R_0]$ 的子集，取第一份其余全部即可。若不能，除最大一枚外其余指数必都小于 $\ell$。若这些其余指数的总和至多 $R_0$，单取最大一枚即可。剩下的情形，把其余指数按降序排成 $q_1,q_2,\ldots$，取首次达到 $\ell$ 的前缀。该前缀和必大于 $R_0$。它不可能有三枚或更多，因为加入最后一枚时，新增量不超过此前总和的一半，总和将小于 $3\ell/2\le3Y/8<R_0$。故 $q_1+q_2>R_0$，且 $q_1\ge q_2$。取
$$
t_1=q_1+q_2,\qquad t_2=q_1 .
$$
有 $t_1+t_2>3R_0/2\ge Y-R_0\ge y-R_0$，同时 $t_1+t_2<3Y/4,\ t_2<Y/4$。这里同一素数只在两份模数中各用一次。若需要避免枚举一般子集，先检验单项，再按上述非最大项的降序前缀尝试即可，证明相同。

用于真实筛时，各个比较只涉及指数和与固定阈值。先固定所有分离标签及两份选择的二进层，再平方。不可让第二份的选择依赖第一份的实际素数。直筛中若至多移动一枚最小的标记，其他因子均至多 $1/17$，故 (W4) 的第三项可用 $R_0\ge1/17$ 保证。若 $R_0$ 较小，不能无条件套用本引理。

例如 $\rho=.86,\ D=.464,\ a=.3279,\ b=.5321,\ \delta=.00004,\ \epsilon_0=.00001$，则 $Y=D-a+\delta=.13614$，$R_0=.06809$。若最大移动标记至多 $.088236$，(W4) 可用。取 $t\le.75Y,\ t_2\le.25Y$ 后，将 (V2) 中 $K=.14$，对 $Y$、$E_0\le2D-\rho+\delta$ 和 $t,t_2$ 用上界，得到两倍费用指数至多 $-.005295$。这里可保守取 (V1) 中 $Q_0-B_*\le Y+t$，无需两上界同时取到。

[对应 Lean 文件](../../lean/ShortIntervalChenPulseReflectionWindow.lean)核对 (W1)–(W3) 的大、小实相位标量归约及 (W5) 的前缀和重复选择不等式。具体筛行可另用[算术窗口稿](ArithmeticWindow.md)的单份因子支路。
