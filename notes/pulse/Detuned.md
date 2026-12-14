# 直筛的非共振谱估计

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文依赖[谱矩 (S7)](Spectrum.md)和[两次消权与完整相位 (K3)–(K8)、(K12)–(K14)](ReflectionKuz.md)。以下是解析稿，尚未形式化。目的在于覆盖实际短窗的**直筛双线性项**，不涉及三平滑变量估计。

## 1　参数

采用[单变量完成稿](Reflection.md)的乘积窗与符号。写 $X=R=A+\lfloor H/2\rfloor$。由 $2A\le N,\ A+H\le N$，
$$
 X\le (N+A)/2\le3N/4,\qquad X\asymp MU\asymp N^\mu.
$$
取 $0<\rho\le1$，$H\ge N^\rho,\ AN^\rho\le H^2$，故
$$
 N^{-\zeta}=\min(1,H/(MU)),\quad
 \alpha=\log_N U,\quad a=\alpha-\zeta,\quad b=\mu-\alpha-\zeta,
 \quad r=a+b\ge\rho-o(1),\quad K=1-\rho .
$$
忽略常数倍尺度造成的 $O(1/\log N)$。假定 $a\le b$，模数分解满足 (K1) 第一行的可分离性和支撑条件，$x<a,\ y>0,\ E_0=x+2y-b<t=t_1+t_2$，各有固定正余量。令 $Q_0=2y+t$。

**直筛充分条件。** 若 $2E_0<b$ 且
$$
 Q_0-\tfrac12-(t-E_0)/2+
 \tfrac12\max(K,\tfrac12-Q_0)+
 \tfrac12\max(K,Q_0-(b-a))<0, \tag{D1}
$$
均留固定正余量，则对这样的双线性项有 (P2) 的逐目标省幂界。若 $\rho\ge0.817$，首个条件已由后式推出，因
$2E_0<2y+(t+E_0)/2<1/2-K\le\rho/2\le b+o(1)$。这里 $K=1-\rho$。条件仅接受分离模数权，不得逐模数选择相位。

## 2　连续权与 Bessel 核

从两次平方到 (K8) 都使用 $X\asymp MU,\ J=UN^{-\zeta}, M'=MN^{-\zeta}$，未用 $X\asymp N$。特别是 $k=0$、$g\ge G$、$Z=0$ 的处理不变，$\ell=0$ 的估计只要求 $2E_0<b$。按 (K9) 定义两个振荡尺度 $A_*,C_*$（下标用来区别窗起点）和 Kuznetsov 变量尺度 $R_*$。写
$$
 \xi=\tfrac12(1-r)=\zeta+\tfrac12(1-\mu),\qquad \beta=\sqrt{X/N}\le\sqrt3/2.
$$
这次恒等关系为
$$
 A_*\asymp N^\zeta Z_*/Z_{\max},\qquad C_*\asymp N^\zeta L_*/L_{\max},\qquad
 R_*=\frac{4\pi}{\beta}\sqrt{A_* C_*}
 \asymp N^\xi\sqrt{(Z_*/Z_{\max})(L_*/L_{\max})}. \tag{D2}
$$
允许各式附带 $N^{O(\eta+\epsilon)}$。这里一般不能再写 $R_*\asymp\sqrt{A_*C_*}$。

若 $\max(A_*,C_*)$ 大于 $N^{C_1\eta}$，与反射稿相同，非驻相可忽略，剩余同号且 $A_*\asymp C_*$。二次化后取出 $e^{\pm i\beta z}$，振幅归一化导数费用 $N^{O_i(\eta+\epsilon)}(\beta R_*)^{-1/2}$，因为临界区长度是 $(\beta R_*)^{-1/2}$。该因子可保守地放宽为 $N^{O_i(\eta+\epsilon)}$。若两个尺度都不超过阈值，则 (K6) 的权直接光滑分离，不取出实相位。两种情形下按 (Kuz §5.1) 在归一化变量上作 Fourier 展开，估计每个模式，导数的多项式损失由系数衰减吸收。

对于 $R_*\ge1$，同号权为 $\Psi(z/R_*)e^{\pm i\beta z}$ 或 $\Psi(z/R_*)$，其中 $\Psi$ 支于固定紧正区间。第二种可视为 $\beta=0$。全纯和 Maass 变换均满足
$$
 \ll_j R_*^{-1}(1+|t_f|/R_*)^{-j}. \tag{D3}
$$
这里全纯的谱参数换成 $k-1$。由 [DLMF 10.9.2](https://dlmf.nist.gov/10.9#E2) 用全纯角表示，先对 $z$ 积分，得到 Schwartz 函数 $W$ 作用在 $R_*(\cos u\pm\beta)$。因 $\beta\le\sqrt3/2$，每个根附近 $|\sin u|$ 一致离开零。故零阶 $L^1$ 范数为 $O(R_*^{-1})$，第 $j$ 阶为 $O_j(R_*^{j-1})$，分部积分即可。这是此处相对共振界额外节省的来源。同号 Maass 核给出 $W(R_*(\cosh u\pm\beta))$，因 $\cosh u-\beta$ 一致大于正常数，实际有任意幂衰减，包含例外谱。

异号仅需光滑无振荡权。权零的异号核是常数倍 $\cosh(\pi t)K_{2it}(z)$。由 [DLMF 10.32.9](https://dlmf.nist.gov/10.32#E9) 的整线表示，分别平移至虚部 $\pm\pi/2$ 再平均，使用
$$
 \cosh(\pi t)K_{2it}(z)=\tfrac12\int_{\mathbb R}
 \cos(z\sinh u)e^{2itu}du
$$
的光滑配对形式。先只移动到 $\pm(\pi/2-\delta)$，对 $z$ 积分时反复分部给出关于 $|\sinh u|$ 的一致幂衰减，故可令 $\delta\downarrow0$，例外谱也适用。配对后的 $W(R_*\sinh u)$ 在实轴有一个简单根位置，和全纯情形同理得到 (D3)。这里指内部自变量 $\sinh u$ 在零点的导数非零，不会要求 $W(0)=0$。

$R_*<1$ 时大振荡驻相情形不可能，由反射稿的缓变小参数界，包括例外谱可付 $N^{o(1)}R_*^{-1}$。高谱尾由 (D3) 或 Bessel 方程分部积分求和。因此统一的变换代价为 $N^{O(\eta+\epsilon)+o(1)}R_*^{-1}$，谱长度平方
$$
 T^2\ll N^{O(\eta+\epsilon)}(1+R_*^2)\le N^{K+O(\eta+\epsilon)+o(1)} .
$$
与反射共振情形比较，全纯允许的谱长度变长，但单项积分缩小。两者的费用可以统一。

## 3　代回算术和

把 (D2) 的 $R_*^{-1}$、(K7) 总系数、(K8) 的 $\sqrt D$、(K12) 和 (K14) 相乘。两个小尺度的平方根都抵消。谱中的混合长度指数不超过 $Q-(b-a)$。谱费用之外的部分为
$$
 \begin{aligned}
 &-p_0-2\gamma-u+\gamma/2-\xi+\omega/2+E+
       (Q+p_0-a-\gamma)/2\\
 &\qquad=Q-\tfrac12-2\gamma-u+(\omega+E-t'+u)/2 .
 \end{aligned}
$$
此处 $u=\log_N\Delta,\ E=p_0+2y-b,\ Q=2y+t'-u$。等号用 $2\xi=1-a-b$。与反射稿 (K13) 的比较逐项相同。$Q$ 缩小 $\delta_Q=t-t'+u$ 时，第一个谱费用最多增加 $\delta_Q/2$，抵消后余下的差至多 $-2\gamma-u+\omega/2\le O(\eta)$。这就证明 (D1)。

## 4　一个边界算例

取原点最短窗 $\rho=\mu=0.817,\ \zeta=0$。均衡双线性盒 $a=b=0.4085$ 时，若可保证 $x\le0.40846,\ 0<y\le0.06154$ 且 $y$ 有固定下界，令 $t=2y$，可覆盖至 $D_{\rm sieve}=0.47$ 的相应模数分解。最坏 $Q_0=0.24616$，(D1) 左边至多 $-0.00386$。但是同样 $D_{\rm sieve}$ 的不均衡盒 $a=0.33,\ b=0.487$ 取 $x=0.32996,\ y=0.14004,\ t=2y$ 已不能满足 (D1)。这里没有断言整个直筛都到 $0.47$。短边选择、标记大小、所有非均衡盒和三变量支路必须共同覆盖。
