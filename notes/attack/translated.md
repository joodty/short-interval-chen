# 正移位双非零频的大实相位 Bessel 变换

2026 年 12 月 15 日 · [spectral §§5–7](../attack/spectral.md) 的局部补充

本稿只处理大实相位。排序 $X\le N_1<N_2\le2X$，记
$$
 M=N_2-N_1,\qquad 1\le M\le X,\qquad
 t=N_2-m\asymp X,\qquad t-M=N_1-m\asymp X .
$$
两个 $\asymp$ 要求一致的正下界。取共同的实积分变量 $t$ 后再平方。下文对每个这样的 $t$ 一致。记 $W\asymp X^h,\ \tau=1-h$。不涉及层与移位的互素性或小实相位段的估计。

## 1. 移位后的测试函数

沿用 [spectral (8)](../attack/spectral.md) 的 $U,P,q,k,j',d$，只将 Kloosterman 大指标换为 $Mk$。约定 $e(v)=\exp(2\pi i v)$，
$$
 \frac{S(Mk,j';dq)}{dq}\,g(d/P)
 \int f(y)e\left(-\frac{tk/(Uy)+j'Uy}{dq}\right)dy,\qquad
 S(m,n;c)=\sum_{a\bmod c}^{*}e\left(\frac{m\bar a+na}{c}\right).
 \tag{1}
$$
$f,g$ 是固定紧正区间上的光滑上包，$k j'\ne0$。取
$$
 |k|\asymp K'=K X^{-u},\quad |j'|\asymp L''=L' X^{-v},\quad
 K\asymp UPq/W,\quad L'=X^\tau Pq/U ,
$$
$$
 z=\frac{4\pi\sqrt{M|k j'|}}{dq},\quad
 Y=\frac{4\pi\sqrt{M K'L''}}{Pq},\quad
 \beta=\sqrt{t/M},\qquad T=\beta Y\asymp X^{1-h-(u+v)/2}.
 \tag{2}
$$
以下固定 $\delta>0$，只论 $T\ge X^\delta$。这里 $T$ 与该范围内用正部定义的尺度只差常数。允许 $Y\to0$。关键是
$$
 1-\beta^{-1}=\frac{t-M}{\sqrt t(\sqrt t+\sqrt M)}\ge c_0>0,\qquad
 \beta\ll\sqrt X .
 \tag{3}
$$

积分中两实相位尺度分别为 $X^{\tau-u}$、$X^{\tau-v}$，几何平均与 $T$ 同阶。若 $k,j'$ 异号或两尺度之比在足够大的固定紧正区间之外，则支撑上一阶导数的绝对值至少为较大尺度的常数倍，分部积分任意省幂。余下 $k,j'$ 同号，故 $Mk,j'$ 也同号。令 $\epsilon=\operatorname{sgn}k$。以
$$
 y_0=\sqrt{\frac{t|k|}{U^2|j'|}}\asymp1,\qquad
 y=y_0v_0,\quad b=\sqrt{v_0}-1/\sqrt{v_0}
$$
代入 (1)，连续相位精确为
$$
 \exp(-i\epsilon\beta z)\exp(-i\epsilon\beta z b^2/2). \tag{4}
$$
第二个指数连同振幅积分后给出 $T^{-1/2}$。除去此因子，关于 $|k|/K',|j'|/L''$ 和 $z/Y$ 的各固定阶导数一致有界。具体地，
$$
 \frac dP=\frac{\sqrt{(|k|/K')(|j'|/L'')}}{z/Y},\qquad \beta z=T(z/Y).
$$
各个参数在固定紧正区间内，求导只引入幅度导数或 $(Tb^2)^j$。在 $|b|\ll T^{-1/2}$ 内直接估计，外面按 $|b|\asymp 2^nT^{-1/2}$ 分段。放缩到固定区间后每次分部积分省 $2^{-2n}$，足以吸收 $(Tb^2)^j$ 和段长。即使 $y_0$ 在实际支撑外，估计仍成立。

在固定紧盒上补光滑上包，仅对前两个归一变量作 Fourier 级数，系数保留 $z/Y$ 为参数。各固定阶 $C^j$ 范数随两个模式序号任意幂衰减，原 $k$ 列的频率重数仍由算术系数承担。因此提出 $T^{-1/2}$ 后，只需估计
$$
                  \phi(z)=\Psi(z/Y)\exp(-i\epsilon\beta z),
             \quad \Psi\in C_c^\infty([a_0,b_0]),\quad 0<a_0<b_0.
             \tag{5}
$$
常数只需 $\Psi$ 的有限个光滑半范数。此时 $g(d/P)$ 已在 (5) 中，不能在谱端再单独对 $d$ 求和。

## 2. 核与归一化

与 [Detuned (D3)](../pulse/Detuned.md)、[ReflectionKuz §5.2](../pulse/ReflectionKuz.md) 相同，几何侧为 $S(m,n;c)\phi(4\pi\sqrt{|mn|}/c)/c$，Bessel 配对使用 $dz/z$。谱端采用 [Pascadi 命题 3.5](https://doi.org/10.1017/fmp.2026.10025) 对应的归一化，参见 [spectral §6](../attack/spectral.md)。只需按下列核证明模长界，约定间的绝对常数和全纯的单位因子不影响估计。没有另乘谱参数或 $Y$ 的幂。
$$
 \begin{aligned}
 \mathcal H_n(\phi)&=\int_0^\infty J_n(z)\phi(z)\frac{dz}{z},
                  &&n=k_f-1,\quad k_f\ge2\ {\rm even},\\
 \mathcal M_r(\phi)&=\int_0^\infty
  \frac{\pi i}{\sinh(\pi r)}(J_{2ir}(z)-J_{-2ir}(z))
     \phi(z)\frac{dz}{z}.
 \end{aligned} \tag{6}
$$
$r=0$ 按连续极限解释。几何两指标同为负时，Kloosterman 和同时换号不变。无需异号核。

**结论。** 任给 $A,B\ge0$，在 (2)–(5) 下有
$$
 \begin{aligned}
 |\mathcal H_n(\phi)|&\ll_{A,B}T^{-A}(1+n/T)^{-B},\\
 |\mathcal M_r(\phi)|&\ll_B T^{-1}(1+|r|/T)^{-B} &&(r\in\mathbb R),\\
 |\mathcal M_{i\nu}(\phi)|&\ll_{A,\delta}X^{-A} &&(|\nu|\le1/2).
 \end{aligned} \tag{7}
$$
实谱界也用于连续谱。第二行可允许常数依赖 $\delta$。这给出谱长 $T X^\varepsilon$ 和高段任意省幂。小 $Y$ 时若在实根附近先对例外谱振幅取绝对值，会有一个可达 $\beta^{2|\nu|}$ 的损失。第 4 节保留 Fourier 核的消去，故 (7) 对 $1\le M\le X$ 一致。

## 3. 全纯与同号实谱

采用普通角频率，定义
$$
 F(s)=\int_0^\infty \Psi(x)\exp(isx)\frac{dx}{x}.
$$
若按 (1) 的 $e(v)$ 写，则指数为 $e(sx/(2\pi))$。Schwartz 半范数由 $\Psi$ 的有限阶导数控制。按 [DLMF 10.9.2](https://dlmf.nist.gov/10.9#E2)，$\mathcal H_n$ 在单位因子外是 $F(Y(\cos u-\epsilon\beta))$ 的第 $n$ 个圆周 Fourier 系数。由 (3) 自变量绝对值至少 $c_0T$。每次角导数最多花 $O(T)$，故先用 Schwartz 衰减，再在 $n>T$ 时对角变量多次分部积分，得 (7) 第一行。

同号核恒等式与 [DirectKuz §1](../pulse/DirectKuz.md) 一致，
$$
 \frac{\pi i}{\sinh\pi r}(J_{2ir}(z)-J_{-2ir}(z))
  =2\{K_{2ir}(iz)+K_{2ir}(-iz)\}
  =4\int_0^\infty\cos(z\cosh u)\cos(2ru)\,du .
 \tag{8}
$$
第一步由 [DLMF 10.27.4](https://dlmf.nist.gov/10.27#E4) 和 [10.27.6](https://dlmf.nist.gov/10.27#E6) 得到。第二步按光滑配对理解，由 [10.32.9](https://dlmf.nist.gov/10.32#E9) 先取 $(\eta\pm i)z,\ \eta>0$，配对后令 $\eta\downarrow0$。每个固定的 $Y,\beta$ 上，先积 $z$，当 $\cosh u>2\beta$ 时对 $z$ 的分部积分给出关于 $\cosh u$ 的任意幂衰减，对 $\eta\in(0,1]$ 一致。因而交换和极限在 $|\Im r|\le1/2$ 内合法。以下直接估计极限后的表达式以取得参数一致性：
$$
 \mathcal M_r(\phi)
   =\sum_{\pm}\int_{\mathbb R}
       F\!\left(T(\pm\cosh u/\beta-\epsilon)\right)e^{2iru}\,du .
 \tag{9}
$$

记 $v=\cosh u/\beta$，取 $0<\eta_0<c_0/4$。在 $|v-1|\le2\eta_0$，分 $u>0$、$u<0$ 两支，有
$$
 |dv/du|=\sqrt{v^2-\beta^{-2}}\asymp1 .
$$
因而 (9) 内 $F$ 的复合函数对 $u$ 的 $j$ 阶导数在该段的 $L^1$ 范数至多 $O_j(T^{j-1})$。这是用 $T^j(1+T|v-1|)^{-2}$ 积分，根向 $|u|\asymp\log(2+\beta)$ 移动不影响常数。其余区域中，$v\le2$ 的长度 $O(\log(2+\beta))$，离根处自变量至少为 $cT$，任意 Schwartz 衰减吸收此长度。$v>2$ 时 $du\ll dv/v$，$j$ 阶导数至多 $O_{j,C}((Tv)^{j-C})$，可任取 $C$。故全线仍是 $O_j(T^{j-1})$。对实 $r$ 先用 $j=0$，再在 $|r|>T$ 时由 (9) 对 $u$ 分部积分 $j$ 次，得 (7) 第二行。

## 4. 例外谱的根附近消去

离根区域照第 3 节估计，增加的权
$$
                 |e^{2iru}|\le e^{2|\nu|\,|u|}
                       \le(2\beta v)^{2|\nu|}
$$
至多带来 $\ll\beta^{2|\nu|}\log(2+\beta)$ 乘任意负幂的 $T$。根附近取支撑于 $|v-1|\le2\eta_0$、在 $|v-1|\le\eta_0$ 为 1 的固定光滑截断 $\chi$。在可能有根的一项、每一支上，(9) 的局部和形如
$$
 \int F(\pm T(v-1))\,b_\pm(v)\,dv,\qquad
 b_\pm(v)=
 \chi(v)\frac{\exp(\pm 2\nu\,\operatorname{arcosh}(\beta v))}
                   {\sqrt{v^2-\beta^{-2}}}.
$$
两处符号可独立选。由 (3) 和 $\partial_v\operatorname{arcosh}(\beta v)=1/\sqrt{v^2-\beta^{-2}}$，
$\|b_\pm^{(j)}\|_\infty\ll_j \beta^{2|\nu|}$，各常数对 $|\nu|\le1/2$ 一致。

这里使用 (5) 的支撑离开原点。对任意整数 $D\ge0$，
$$
 F_D(s)=\int_0^\infty (ix)^{-D}\Psi(x)\exp(isx)\frac{dx}{x}
 \quad\text{为 Schwartz 函数，且}\quad F_D^{(D)}=F .
$$
代入局部和，对 $v$ 分部积分 $D$ 次，取绝对值得
$$
 T^{-D}\|b_\pm^{(D)}\|_\infty\int_{\mathbb R}|F_D(\pm T(v-1))|\,dv
   \ll_D \beta^{2|\nu|} T^{-D-1}.
$$
所以对任意固定 $C$ 有 $\mathcal M_{i\nu}\ll_{C,\delta}\beta^{2|\nu|}T^{-C}$，离根项中的对数可多用一次 $T$ 的衰减吸收。由 $\beta\ll X^{1/2},\ T\ge X^\delta$，取 $C>(A+1)/\delta$ 即得 (7) 第三行。这里只用到 $|\Im r|\le1/2$。

## 5. 接入谱和时的尺度

(4) 的 $T^{-1/2}$ 和 (7) 的 $T^{-1}$ 是两次不同的估计。故 [spectral (10)](../attack/spectral.md) 中与变换有关的系数在此大实相位段应取
$$
 \frac{B_0\sqrt{K'L''}}{T^{3/2}}
 =\frac{B_0Pq}{4\pi\sqrt t}\,T^{-1/2}
 \asymp\frac{B_0Pq}{\sqrt X}\,T^{-1/2},
 \qquad
 \frac{K'L''}{q}=\frac{T^2 P^2q}{16\pi^2t}.
 \tag{10}
$$
$B_0$ 是原频率对重数的上界。等号用 (2) 中的精确定义。特别是这里的分母尺度是 $\sqrt t$，对任意 $M$ 都没有 $\sqrt{X/M}$ 的额外损失。另需单独代入实际谱矩，尤其 $M$ 与 $q$ 有公因子时需要相应的矩界。(7) 不覆盖 $T<X^\delta$，也不证明相关和的算术零频估计。

若事先约掉公共因子 $g_0\mid M$，把 (1) 中的 $(M,t)$ 成对换成 $(M/g_0,t/g_0)$，按约分后的实际参数定义 $Y$、$T=\beta Y$。只要 $T\ge X^\delta$ 且两相位尺度可比，(3) 的 $\beta$ 完全不变，(4)–(9) 仍按原证成立。(10) 的两处 $t$ 都要换成 $t/g_0$，即第一式相对于 $PqT^{-1/2}/\sqrt X$ 多一个 $\sqrt{g_0}$，第二式多一个 $g_0$。
