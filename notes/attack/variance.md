# 同一目标的两列约数和在短窗口中的协方差

2026 年 12 月 15 日 · 本地解析推导 · [有限复算](variance_check.py)

同一目标时，两组同余都要求一个整数被指定因子整除。短窗可能不足以覆盖两个分母的一个公周期。下面先对任意两列独立的约数系数证明，求和后可以把短窗计数同时换成各自的完整周期均值，误差省固定幂。一个应用是给 [distinct 第 7 节](distinct.md) 的自身平方和更小的上界。同一目标的协方差公式不使用 Kloosterman 和或谱矩。

## 1. 结论

设 $X$ 充分大，$c_0,C_0>0$ 固定，
$$
 X^{.817}\le H\ll X,\qquad J\subset[c_0X,C_0X],\qquad |J|\ll H.
$$
$J$ 是单个实区间，$|J|$ 表示实长度，端点开闭不限。$a,b$ 为正整数，系数 $\alpha_a,\beta_b$ 的支撑分别在 $a,b\ll X^{.498}$，且 $\sup_a|\alpha_a|+\sup_b|\beta_b|\le X^{o(1)}$。系数可以依赖窗口、目标和 $X$，上界取一致的 $o(1)$。写
$$
 D_\alpha(n)=\sum_{a\mid n}\alpha_a,\qquad
 D_\beta(n)=\sum_{b\mid n}\beta_b.
$$
存在绝对常数 $\nu>0$，使
$$
 \boxed{\displaystyle
 \sum_{n\in J\cap\mathbb Z}D_\alpha(n)\overline{D_\beta(n)}
  =|J|\sum_{a,b}\frac{\alpha_a\overline{\beta_b}}{[a,b]}
       +O(HX^{-\nu}).} \tag{1}
$$
$[a,b]$ 为最小公倍数。两列都无需平方自由或分解条件。这里只允许乘积权 $\alpha_a\overline{\beta_b}$，不能给每对 $(a,b)$ 自由指定符号。$X^{.817}$ 的下限用于本项目，定理没有追求最佳参数。

例如给定同一偶数 $N\asymp X$，在 $m$ 窗口 $I$ 内有 $N-m\asymp X$ 且为正。可用 $J=N-I$。若两个目标不同，移位同余一般没有本稿的乘积形式，应另用 [distinct](distinct.md)。

## 2. 展开最小公倍数，保留一个自由变量

令 $D\ll X^{.498}$ 为两个支撑的共同上界。取 $\epsilon=.0001$，区间两端向内各用厚度 $HX^{-\epsilon}$ 的光滑过渡，得 $0\le\psi\le 1$，
$$
  \operatorname{supp}\psi\subset J,\qquad
  \|\psi^{(j)}\|_\infty\ll_j (X^\epsilon/H)^j .
$$
因 $n\asymp X$，两个约数和点值都为 $X^{o(1)}$。对主项有
$$
 \sum_{a,b\le D}\frac{1}{[a,b]}
 =\sum_{g\le D}\frac1g
     \sum_{\substack{x,y\le D/g\\(x,y)=1}}\frac1{xy}
 \ll (1+\log D)^3 .
$$
因此可把左侧窗权换成 $\psi$，右侧 $|J|$ 换成 $\int_0^\infty\psi(w)\,dw$，误差 $O(HX^{-\epsilon+o(1)})$。极短的 $J$ 直接取 $\psi=0$。

记
$$
 \mathcal E(Q)=\sum_{\ell\ge1}\psi(Q\ell)-\int_0^\infty \psi(Qv)\,dv .
$$
先令 $g=(a,b)$，$a=gx,\ b=gy$，**在 $(x,y)=1$ 上**用 $[a,b]=gxy$。平滑后的差恰为
$$
 \begin{aligned}
 &\sum_{g\ge1}\sum_{x,y\ge1}
       \alpha_{gx}\overline{\beta_{gy}}\,1_{(x,y)=1}\mathcal E(gxy)\\
 &\quad=\sum_{g,d\ge1}\mu(d)
       \sum_{i,j\ge1}\alpha_{gdi}\overline{\beta_{gdj}}
                    \mathcal E(gd^2ij). \tag{2}
 \end{aligned}
$$
第二行先把互素指示写成 $\sum_{d\mid x,\,d\mid y}\mu(d)$，再置 $x=di,\ y=dj$。在扩展到不互素的 $(x,y)$ 后，表达式中仍是 $gxy$。不再计算新最小公倍数。此处 $g$ 可有平方因子，$d$ 取全部正整数且平方因子由 $\mu(d)$ 自行处理。没有添加 $(g,d)=1$、$(i,j)=1$ 等条件。

取 $i\asymp A,\ j\asymp B$ 的二进盒，$gd\le D,\ gdA,gdB\le D$。若 $\min(A,B)<X^{.19}$，由 $\int|\psi'|\ll1$ 得 $\mathcal E(Q)\ll1$。固定 $g,d$ 时这部分的整数对 $(i,j)$ 至多有 $O(X^{.19}D/(gd))$ 个，合计
$$
 \ll X^{.688+o(1)} .
$$
余下 $A,B\ge X^{.19}$。令
$$
                L=\frac{X}{gd^2AB}\gg gX^{.004}.
$$
因 $a,b$ 最大指数之和小于 1，自由变量总有幂长度。取固定光滑权 $V$ 紧支撑在正半轴，在 $[c_0/4,C_0]$ 上为 1。对 $A\le i<2A,\ B\le j<2B$，求和和积分中的 $\ell$ 或 $v$ 均可乘上 $V(\ell/L)$ 或 $V(v/L)$。以下一律取 $X^{.0039}\le L\ll X$。

## 3. 一个自由列的离散和减连续积分

记
$$
 E_L(t)=\sum_{\ell\ge1}V(\ell/L)\ell^{it}
              -\int_0^\infty V(v/L)v^{it}\,dv,\qquad t\in\mathbb R.
$$
声称存在绝对 $\delta_0>0$，例如 $\delta_0=10^{-6}2^{-96}$，使
$$
           \sup_{|t|\le X^{.184}} |E_L(t)|\ll L X^{-\delta_0}. \tag{3}
$$
该常数很小，下面只使用它严格为正。

**小频率，含 $t=0$。** 对 $|t|\le X^{.001}$，比较单位区间内的积分与整数点，误差不超过固定常数乘 $\int |(V(v/L)v^{it})'|\,dv\ll1+|t|$。由 $L\ge X^{.0039}$ 足够。零频的连续积分已在 (2) 精确扣去。若 $X^{.001}<|t|\le X^{.184}$，连续积分在 $\log(v/L)$ 上反复分部，至多 $O_D(L|t|^{-D})$。剩下估计离散和。

**离散和。** 用分部求和去掉 $V$，只需对任一固定尺度 $v\asymp L$ 内的整数子段一致估计相位 $f(v)=t\log v/(2\pi)$ 的和，记 $e(x)=\exp(2\pi i x)$。选最小非负整数 $m$ 满足
$$
                     |t|L^{-m/2}\le L^{3/2}.
$$
因 $.0039(3/2+96/2)>.184$，有 $m\le96$。取 $R=\lfloor L^{1/2}\rfloor$，作 $m$ 次 van der Corput 差分。为明确短段和每次损失，将单位模序列限制在该段并在外补零，得到
$$
 \left|\frac1L\sum_n z_n\right|^2
 \ll \frac1R+\frac1R\sum_{1\le j\le R}
                 \left|\frac1L\sum_n z_{n+j}\overline{z_n}\right|. \tag{4}
$$
这是把同一和写成 $R$ 个平移和的平均，再对 $O(L)$ 个外层位置用 Cauchy 并展开。差分后支撑仍为一段，空段取零。每次把 $j\le L^{.499}$ 的项取平凡界，只费 $O(L^{-.001})$。若 $m=0$，不做这一步。

其余平移记为 $j_1,\ldots,j_m$。设
$$
 G(v)=\Delta_{j_m}\cdots\Delta_{j_1}f(v),\qquad
 U_t=|t|L^{-m}\prod_{i=1}^m j_i,\qquad
 \Delta_j f(v)=f(v+j)-f(v).
$$
$m=0$ 取 $G=f,\ U_t=|t|$。在所需支撑上
$$
              |G''(v)|\asymp_m U_t/L^2 .
$$
确实，二阶导数是 $f^{(m+2)}(v+s_1+\cdots+s_m)$ 在 $0\le s_i\le j_i$ 上的多重积分。该导数同号，所用自变量都与 $L$ 同阶。由 $m$ 的最小性，若 $m>0$ 则 $|t|L^{-m/2}>L$，故 $U_t\ge L^{1-.001m}\ge L^{.904}$。无论 $m$ 是否为零均有
$$
                      X^{.001}\le U_t\le L^{3/2}.
$$

写 $\lambda=U_t/L^2$。二阶导数检验给
$$
 \left|\frac1L\sum_n e(G(n))\right|
      \ll_m \sqrt{\lambda}+\frac1{L\sqrt{\lambda}}
      =\frac{\sqrt{U_t}}L+\frac1{\sqrt{U_t}}\ll X^{-.0005}. \tag{5}
$$
这里也可直接证明。$G'$ 单调，值域长度 $O_m(L\lambda)$。删去 $G'$ 距任一整数小于 $\sqrt\lambda$ 的区间，共 $O_m(1+L\lambda)$ 段，每段长 $O_m(1/\sqrt\lambda)$。在其余各段，相邻相位差单调，均在同一对相邻整数之间且离两端至少 $\sqrt\lambda$。用
$e(G(n+1))-e(G(n))=e(G(n))(e(G(n+1)-G(n))-1)$
作分部求和，每段至多 $O(1/\sqrt\lambda)$，因为 $(e(v)-1)^{-1}$ 在对应值域上最大模和总变差均为 $O(1/\sqrt\lambda)$。各段端点另付常数。相加即得 (5)。

现在按 (4) 反推至多 96 次。每次的短移位项 $L^{-.001}$ 至多 $X^{-.0000039}$，其余取下一层的统一上界。有限次开平方给出 (3)。

## 4. 其余两列只用二次均值

取 Mellin 变换
$$
 \widehat\psi(t)=\int_0^\infty\psi(w)w^{-it}\frac{dw}{w}.
$$
实轴反演为 $\psi(w)=(2\pi)^{-1}\int_\mathbb R\widehat\psi(t)w^{it}dt$。在 $\log w$ 上分部积分给出
$$
 |\widehat\psi(t)|\ll_j
 \frac H X \left(1+\frac{|t|H}{X^{1+\epsilon}}\right)^{-j}.
$$
对 (2) 中固定 $g,d,A,B$ 的一盒，令
$$
 P_A(t)=\sum_{i\asymp A}\alpha_{gdi}i^{it},\qquad
 Q_B(t)=\sum_{j\asymp B}\overline{\beta_{gdj}}j^{it}.
$$
该盒除去 $\mu(d)$ 后为
$$
 \frac1{2\pi}\int_{\mathbb R}
   \widehat\psi(t)(gd^2)^{it}P_A(t)Q_B(t)E_L(t)\,dt . \tag{6}
$$
所有正整数和与自由变量积分都在紧支撑上，反演绝对收敛。$|t|>X^{.184}$ 时，由 $.184+.817-1-\epsilon=.0009>0$，取足够多次分部积分后，用三列平凡界即可使高尾任意省幂。

写 $T=X^{.184}$，则
$$
 \int_{-T}^T |P_A(t)|^2dt\ll X^{o(1)}(TA+A^2)\ll X^{o(1)}A^2 .
$$
对角按 $2T$ 计，非对角积分至多 $O(A/|i-i'|)$，求和即得。对 $Q_B$ 同理，所用 $A,B$ 均至少 $X^{.19}$。以 (3) 取上确界，再对两列用 Cauchy，(6) 至多
$$
 \ll X^{o(1)}\frac H X A B L X^{-\delta_0}
 =\frac{H X^{-\delta_0+o(1)}}{g d^2}.
$$
二进分段只付对数幂，$\sum_{gd\le D}1/(gd^2)\ll\log(2D)$。并入短列、平滑和尾项，(1) 成立，例如可取 $\nu=\delta_0/2$，起算点允许依赖给定的 $o(1)$ 上界。

## 5. 对同一目标的分母核

仅取平方自由分母，约定 $K_1=1$，设
$$
 K_v(n)=\prod_{p\mid v}(1_{p\mid n}-1/p),\qquad
 F(n)=\sum_{v\le D}A_vK_v(n),\quad G(n)=\sum_{v\le D}B_vK_v(n).
$$
两列权均为 $X^{o(1)}$ 一致上界。展开为约数和时
$$
 \alpha_a=\sum_{a\mid v,\ v\le D} A_v\mu(v/a)\frac a v,\qquad
 \beta_b=\sum_{b\mid v,\ v\le D} B_v\mu(v/b)\frac b v
$$
仍满足 (1) 的条件。其主项是对每一对 $K_v,K_w$ 的完整周期均值。由中国剩余定理，若 $v\ne w$，只出现在其中一个分母的素数令均值为零；若 $v=w$，局部二阶矩为 $(p-1)/p^2$。所以
$$
 \boxed{\displaystyle
 \sum_{n\in J\cap\mathbb Z}F(n)\overline{G(n)}
    = |J|\sum_{v\le D} A_v\overline{B_v}\frac{\varphi(v)}{v^2}
        +O(HX^{-\nu}).} \tag{7}
$$
这条公式同时适用于两档实际窗口内的 $n=N-m\asymp X$。若两组分母不相交，右侧只有省幂误差。若只给同一组复制标签，则相同分母的对角主项完整保留。

取 $Z=\log X$。由 $|A_v|\ll Z$ 及 $\sum_{v\le D}\varphi(v)/v^2\ll Z$，直接得到
$$
                   \sum_{m\in I}|F_N(m)|^2\ll H Z^3 .
$$
代入 [distinct 第 7 节](distinct.md) 原有的不同目标交叉估计和共同输入二矩 $O(H Z)$，每个位置盒内的例外数上界为 $O(Z^6)$。这里仍需该稿对**不同**目标的窗口长度及解析前提。本稿单独不能把带素数权的单目标偏差估成省幂。
