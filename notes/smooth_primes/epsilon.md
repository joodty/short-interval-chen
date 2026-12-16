# 带任意正损失的有理指数

本文把 [固定参数稿](parameters.md) 最后一节的形式边界转成一个对**每个固定 $\epsilon>0$** 的候选结论。固定光滑度的 $.5258$ 版本不依赖这一步。以下各处 $\epsilon$ 均在令 $x$ 趋于无穷之前固定。

## 陈述

取
$$
 \Theta_\infty=\frac{957}{1820}=.525824175824\ldots,\qquad
 \varepsilon_*=\min(\epsilon,4\cdot10^{-5}),\qquad
 \eta(\epsilon)=\frac{\varepsilon_*}{80\,000\,000}.
$$
对任意固定 $\epsilon,A>0$，任意充分大的 $x$ 以及任意一个可随 $x$ 变的共同整数 $a\in\mathbb Z$，主张
$$
 \sum_{\substack{q\le x^{\Theta_\infty-\epsilon}\\
           q\ \mathrm{squarefree},\ (q,a)=1\\
           P^+(q)\le x^{\eta(\epsilon)}}}
  \sup_{I\subseteq(0,x]}
  \left|\pi(I;q,a)-\frac{\pi(I)}{\varphi(q)}\right|
  \ll_{A,\epsilon}\frac{x}{(\log x)^A}.
$$
计全部素数，$I$ 取半开区间，每个模数可单独选择区间。没有剩余类的大小限制，所有模数共用 $a$。该式不包含 $\epsilon=0$，也未证明同一个固定正光滑度可支持所有趋于零的损失。

## 局部参数族

在每个大尺度 $X$ 上用 [parameters.md](parameters.md) 的相同论证，仅换下列参数，
$$
 \theta=\Theta_\infty-\varepsilon_*/2,\quad
 \delta=\theta-1/2,\quad
 \eta_0=\varepsilon_*/40\,000\,000,\quad
 \tau=\varepsilon_*/100,\quad \lambda=\varepsilon_*/10,\quad r=.020 .
$$
其中 $\lambda$ 取代原 $\rho=t-\beta-10^{-5}+d_D$ 中的 $10^{-5}$，即 $\rho=t-\beta-\lambda+d_D$。$X^r$ 仍是坏模式截断。第一格的目标指数仍为 $.133$，末段仍从 $y=.095$ 开始。全部五次约数超调 $d_s,d_l,d_D,d_1,d_q$ 分别属于 $[0,\eta_0]$。$P_2$ 向上选到首次达到 $M/(P_1\sqrt W)$，使余模 $Q\le\sqrt W$。没有改变 Cauchy 及取绝对值的位置。有限域条件同 [local.md](local.md) 和 [shear.md](shear.md)。

### 连续参数证书

[脚本](shear_check.py) 的 `endpoint_certificate` 分别运行 $\varepsilon_*=0$ 和 $\varepsilon_*=4\cdot10^{-5}$ 的端点检查，前者只要求非负，后者每一行均严格为正。理由如下。

1. 固定 $\varepsilon_*$，取 $y$ 各段端点及五个独立超调区间端点。损失变量按 (D6) 取 $w_0=0$，检查非负单纯形 $S\le .020$ 的原点和七个轴顶点。末段有 512 种组合，$\max(0,t-m)$ 的两支均须通过。大 $y$ 的非空频率比较 $1-t-2\sigma>\rho$ 与原稿一样在使用 $w_0=0$ 以前检查。
2. 对任一这样的端点选择，$\theta,\delta,\eta_0,\tau,\lambda$、分段端点、各超调均为 $\varepsilon_*$ 的仿射函数。单纯形不随 $\varepsilon_*$ 变化。所有幂次比较在拆开最大值以后也都是仿射式。若某行是 $f$，令 $\varepsilon_1=4\cdot 10^{-5}$，则
   $f(\varepsilon_*)=(1-\varepsilon_*/\varepsilon_1)f(0)+(\varepsilon_*/\varepsilon_1)f(\varepsilon_1)>0$。即使最小值在不同端点取得，逐行插值再取最小值仍有同一方向的不等式。
3. $\varepsilon_*=0$ 的退化只用于检验仿射延拓。此时不执行光滑因子选取，也不声称 $K$、整数对角或三坐标完成已有严格余量。对任意固定 $\varepsilon_*>0$，再选择远小于各正余量的辅助 $\xi>0$，最后令 $X$ 充分大。三自由槽另按 $\Theta_\infty$ 和较宽的局部光滑度 $10^{-12}$ 统一检验，无需让三槽的内部损失参数随 $\varepsilon_*$ 缩小。

| 末段检验 | $\varepsilon_*=0$ 的下界 | $\varepsilon_*=4\cdot10^{-5}$ 的下界 |
|---|---:|---:|
| 第一格 | .00546153 | .00573253 |
| 第二格 | .00166483 | .00201183 |
| 三坐标 Fourier 完成 | 0 | .0004363749885 |
| 删线 | .00604395 | .00648545 |
| 例外尾部 | .00021978 | .00067978 |
| 第二个周期相对 $B_*$ 的指数差 | .00046153 | .00072453 |
| 整数对角 | 0 | .000003999999 |

表中循环小数向下截断。三坐标完成的净余至少 $10.9093747125\,\varepsilon_*$，整数对角至少 $.099999975\,\varepsilon_*$。小 $y$ 对角的余量至少 $\tau/2$。这些均是对应步骤的指数差。$\Theta_\infty$ 源于 $y=.1$、零超调和零安全量时 $24u=(.3+20u)/16$，其中 $u=\theta-.525$。

### 不依赖枚举的四项交叉检查

固定所有取整量，令 $\Delta=.1-y$，以 $y=.1$ 且公因子等损失全部取零时的值记为 $m_0,w_0,E_0$。本段下标 0 表示参考点。沿用 [参数账第 3 节](parameters.md) 的 $H,J,S$，有
$$
 m=m_0-2\Delta-H,\quad w=w_0-3\Delta-H-J,\quad E=E_0-4\Delta .
$$
因 $m_0>.4$，$d_*\le z_\gamma+3\Delta+H$。又 $H+J\le S,\ H+z_\gamma\le S/2$。将 $p_2=m-p_1-w/2+d_q$ 代入，四行净余相对参考点的增量依次至少为
$$
 \frac52\Delta+\frac S2,\qquad 2\Delta+\frac S4,\qquad
 \frac{13}{16}\Delta+\frac7{16}S,\qquad
 \frac74\Delta+\frac58 S .
$$
例如第三行的增量为 $S+4\Delta-(3\Delta+H+J)/16-d_*$，代入即得。故四项均可回到同一参考点核查。第三行在参考点为
$$
 .5875-\frac{91}{16}\beta-\frac{29}{16}(\lambda-d_D)-\frac{d_q}8.
$$
取 $d_s=d_l=d_q=\eta_0,\ d_D=0$，代入 $\beta=4\delta+5\tau+d_s+d_l$ 即得 $10.9093747125\,\varepsilon_*$。在固定 $.5258$ 版本代入其参数，得到 $.0005315906135$。这个推导也说明为什么把 $\epsilon$ 直接设为零会丢掉严格节省。

### 回到全素数

使用 [triple.md](triple.md) 的原始六重分组。$s_0=.210$，局部三槽光滑度上界 $10^{-12}$，$\alpha=10^{-4},\xi=10^{-6}$，(I) 的三项净余下界大于 $.00305$。这里不使用针对固定 $.5258$ 的替代三槽分组。按 [primes.md](primes.md) 应用局部结论时，将该文的局部模数指数取为 $\theta$，全局额外损失取为 $\epsilon-\varepsilon_*/2\ge\epsilon/2>0$，局部和全局的光滑度改取本页的 $\eta_0$ 和 $\eta(\epsilon)$。对所有保留的 $X\gg x/(\log x)^D$，有
$$
 x^{\Theta_\infty-\epsilon}\le X^\theta,\qquad x^{\eta(\epsilon)}\le X^{\eta_0}.
$$
底段原估计不变。最终的常数允许依赖 $\epsilon,A$，不依赖 $a$。这就把指数处的极限算术与实际严格不等式分开了。
