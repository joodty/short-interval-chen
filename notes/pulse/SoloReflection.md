# 0.1174 曲线的反射侧复核与离散证明

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日，研究稿。本文独立处理[交叉稿第 5.1 节](HourPairs-cross.md)的反射扣款。与[上一版的连续配对](HourPairs.md)不同，这里只用有限傅里叶和、普通移位乘法大筛、目标第四矩、极小模数的扭曲素数定理和 Selberg 平方权。在这条曲线上，反射侧不需要零密度定理、局部中心段计数、逐目标平移频率尾估计，也不用直筛侧的带符号交叉和。

**结论的范围。** 第 1 节命题是纸面推导。第 7.1 节解释了仅凭这些混合矩界为什么会停在 0.1174。第 7.2 节给出一个逐目标的新归约，能去掉全部相等字符和低比值导子的不同字符。有限大模数归约和从本原特征到 Selberg 的换算可独立用 Lean 检查。极小模数、质量、渐近误差和参数的代入仍有纸面步骤。本文不复核直筛，不声称已经证明逐个偶数的目标。

## 1. 反射命题

设 $X\le N<2X$，$N$ 为偶数，$\ell=\log X$。整数 $A\ge0,H>0$ 满足
$$
 2A\le N,\quad A+H\le N,\quad H\ge N^{0.817},\quad A N^{0.817}\le H^2.
$$
记
$$
 L=A+\lfloor H/4\rfloor,\quad R=A+\lfloor H/2\rfloor,\quad
 W=R-L,\quad I=[N-R,N-L),\quad
 u=\min(1,2\log_N H-0.817),\quad
 \kappa=0.37570/0.817,\quad s=\kappa u.
$$
$N-R\ge (N-A)/2\ge N/4$。对 $m\in I$，有 $H/4<N-m\le 2N^u$，因为 $u\ge\log_N H$ 且 $A\le N^u$。后者不能在一般曲线上直接将 $2N^u$ 写成 $N^u$。取 $a=19/200,\ b=181/600$，则 $a+3b=1$。以下两个函数仅依赖 $X$，按有序素数三元组计数，允许相等因子。
$$
 f_0(m)=\tfrac16\!\!\!\sum_{xyz=m,\ x,y,z>X^b}\!1,\qquad
 f_1(m)=\tfrac14\!\!\!\sum_{xyz=m,\ X^a\le x\le(2X)^b,\ y,z>X^b}\!1.
$$
由算术基本定理，每个有序计数最多 6，故 $0\le f_i\le 2$。对真实三元组 $x<y<z,\ x\ge N^a,\ m=xyz\in I,\ p=N-m$ 素数，原扣款为
$\tfrac12(1_{x>N^b}+1_{y>N^b})\log p$。当 $x>N^b$ 时第一个有序计数有六个排列，当 $x\le N^b<y$ 时第二个至少有两个排列。故两个非负序列的上界之和足够。上游若有更严的下截点，同一上界继续适用。

记
$$
 C_0=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad
 \mathfrak S=C_0\prod_{p\mid N,\ p>2}\frac{p-1}{p-2},\qquad
 \mathcal B=\mathfrak S W/\log N.
$$
**命题。** 对任意 $\epsilon>0$，除 $O_\epsilon(X^{0.1174+\epsilon})$ 个不同的 $N$ 外，同一 $N$ 的所有允许窗口同时满足
$$
 \text{反射总扣款}\ \le\ \left(\frac{4(0.817)\mathcal I}{0.37570}+o(1)\right)\mathcal B,\qquad
 \mathcal I<0.393923444074. \tag{1}
$$
对所有更小的二进段求和仍得相同的例外幂。这里的 $0.1174$ 约束例外个数，$0.817$ 约束区间长度，两者用途不同。

## 2. 需要估计的投影和端点误差

以下固定 $f=f_i$。只取奇平方自由且与 $N$ 互素的 $q$，星号指本原特征，模一含唯一特征。置
$$
 M_q(m;N)=\varphi(q)^{-1}\sum_{\chi\bmod q}^{*}\chi(m)\overline{\chi(N)},\qquad
 P_q=\sum_{m\in I} f(m)M_q(m;N).
$$
下文证明，给定常数 $B_0=40$，在命题所许例外以外
$$
 \sum_{1<q\le N^s}|P_q|\ll H\ell^{-B_0},\qquad
 P_1=(I_f+o(1))W/\log N. \tag{2}
$$
$P_1$ 的结论甚至没有例外。可将 $B_0$ 替换为任意更大的固定常数。

对每个素因子 $p\mid q$，本原等价于在各局部分量非主。正交给出
$$
 M_q(m;N)=\prod_{p\mid q}1_{p\nmid m}
     \left(1_{p\mid N-m}-\frac1{p-1}\right).
 \tag{3}
$$
在 $p\mid m$ 处整个因子为零。另一证明是先在 $(m,q)=1$ 时按导子分解全部特征，再用因子乘积展开和约数归纳。后者正是本文的 Lean 实现。若 $0<m<N$，展开绝对值的上界得
$$
 \sum_{q\le 2X}|M_q(m;N)|
 \le \sum_{d\mid N-m}\sum_{v\le 2X}\frac1{\varphi(v)}
 \ll \ell\,\tau(N-m).
$$
末步用 $v/\varphi(v)=\sum_{w\mid v}\mu^2(w)/\varphi(w)$ 及收敛积 $\prod_p(1+1/(p(p-1)))$。对长度 $D$ 的任意一条端点带，$1\le N-m\le2X$，逐个统计不超过 $\sqrt{2X}$ 的小约数即得
$$
 \sum_{m\text{ 在带内}}\tau(N-m)\ll D\ell+\sqrt X. \tag{4}
$$
这里使用的是对数级均值。若用单个整数的 $X^{o(1)}$ 约数界替代，后面固定对数宽度的截断将不够。

## 3. 对数格子及有限大筛

从 $X^{0.817}$ 起翻倍取高度下端 $H_0\le X$，补一个 $H_0=X$，用 $H_0\le H<2H_0$ 覆盖。定义
$$
 h=\log_X\min(2H_0,X),\quad d_*=\kappa\min(1,2h-0.817),\qquad
 U=\lceil (X/H_0)\ell^{K}\rceil,\quad J=8U,\quad K=B_0+20.
$$
有 $H_0\asymp X^h$，$\log_N H\le h$，故 $N^s\le 2X^{d_*}$。各素因子分别在半开二进段 $[Y_i,2Y_i)$ 内，再与 $f$ 的固定限制相交。只保留 $P=Y_1Y_2Y_3\in[X/32,2X]$ 的盒，因 $m\in I$ 时 $m\in[X/4,2X)$，不会漏项。盒总数 $O(\ell^3)$，不按目标重新选择素数集合。每盒按
$$
 g_i(v)=\lfloor U\log(v/Y_i)\rfloor,\qquad
 g=g_1(x)+g_2(y)+g_3(z)
$$
编码。各 $0\le g_i<U$，且 $g\le U\log(m/P)<g+3$。取 $D_N$ 为本盒中乘积落入 $I$ 的实际三元组编码在 $\mathbb Z/J$ 中的像。令 $K_0=\lceil8UH_0/X\rceil$，则
$$
 U(N-L)\le (K_0+U)(N-R),\quad
 |D_N|\le K_0+3,\quad W_c=(K_0+3)/J\ll H_0/X. \tag{5}
$$
第二个不等式来自 $\log(1+t)\le t$ 和三个向下取整的总误差小于 3。替换 $1_I(m)$ 为 $1_{D_N}(g)$ 时没有漏计。多计只可能与某个窗内乘积同码，故到至少一个端点的距离至多 $24P/U\ll X/U$。因 $N-m$ 在窗内大于 $H/4$，放大后仍严格为正。所有盒合计，逐个整数的有序表示数仍至多六次。由 (3)、(4)，全部模数的投影替换误差合计
$$
 \ll \ell\big((X/U)\ell+\sqrt X\big)=o(H\ell^{-B_0-4}). \tag{6}
$$
格子上的傅里叶系数 $\widehat D_N(t)=J^{-1}\sum_{j\in D_N}e(-tj/J)$ 满足 $|\widehat D_N(t)|\le W_c$。这里 $e(v)=\exp(2\pi i v)$。精确逆变换后，本盒三素数和等于
$$
 P\sum_{t\in\mathbb Z/J}\widehat D_N(t) F_1(\chi,t) F_2(\chi,t) F_3(\chi,t),\qquad
 F_i=\frac1{Y_i}\sum_{v\in\mathcal P_i}\chi(v)e(t g_i(v)/J). \tag{7}
$$
$\mathcal P_i$ 为本盒第 $i$ 个素数集合。此后可以扩大到所有 $q\le Q$ 的本原特征。记 $\sum^+$ 为对这些特征和 $t\in\mathbb Z/J$ 求和。若 $Q\ge1$，则
$$
 \sum^+ |F_i|^2\le32+\frac{4JQ^2}{Y_i},\qquad
 \sum^+ |F_iF_j|^2\le512+\frac{16JQ^2}{Y_iY_j}. \tag{8}
$$
证明只用[普通移位乘法大筛](https://kskedlaya.org/18.785/largesieve2.pdf#page=1)，在长度 $D$ 的整数区间上，对本原特征的平方和至多 $(D+Q^2)\sum|a_n|^2$。先对 $t$ 用 Parseval，只保留同码项，代价 $J$。一条边的同码整数在长度 $\lceil2Y_i/U\rceil$ 的某个移位区间内。两条边时，两乘积 $m\ge m'$ 同码给 $U\log(m/m')<2$，故 $U(m-m')<2m<8Y_iY_j$，可用长度 $\lceil8Y_iY_j/U\rceil$。这些区间可依编码变化。同一乘积至多有两个有序双素数分解，故各格子系数平方和的总和至多 $2|\mathcal P_i||\mathcal P_j|$。代入 $|\mathcal P_i|\le2Y_i,\ J=8U$ 并吸收向上取整的 1 即得 (8)。

## 4. 低导子和总质量

### 4.1 不需要平均目标的中档

取 $F=B_0+20$。先处理 $\ell^F<q\le X^{0.08}$。对 $Q/2<q\le Q$，有 $1/\varphi(q)\ll\ell/Q$。对单个 $N$，由 (7) 取绝对值，第一边用 $|F_1|\le2$，第二、三边都满足 $Y_i\ge X^b/2$，用 (8) 和 Cauchy。在每盒、每模数段上，除以 $H_0$ 后的界为
$$
 \ll \frac{\ell}{Q}(1+JQ^2/X^b).
$$
第一项由 $F$ 支付。第二项中，$J\ll X^{0.183}\ell^K$ 且 $0.183+0.08-b<-0.0386$。求和 $O(\ell^4)$ 盒段并用 (6)，仍为 $O(\ell^{-B_0})$。

这里还有一个更宽的逐目标版本。用第二边与第一、三边之积作 Cauchy，(8) 直接给每盒、每段
$$
 \ll\ell\left(\frac1Q+\sqrt{J/X^b}+\frac{JQ}{\sqrt X}\right).
 \tag{9}
$$
因为 $Y_2\gg X^b,\ Y_1Y_3\gg X^{a+b}\gg X^b,\ P\asymp X$。故任意固定 $\delta>0$ 下，(9) 甚至可处理到 $Q\le X^{h-1/2-\delta}$，也可到 $X^{h-1/2}\ell^{-C}$，取固定 $C>K+B_0+10$ 即可。主证明只需要较短的 $0.08$ 版本。

### 4.2 小模数扭曲素数定理

令 $Y\gg X^a,\ Y\le 2X$，$E$ 为 $[Y,2Y]$ 的任意子区间，开闭端点均可。对本原 $\chi\bmod q$，$q\le\ell^F,\ |\tau|\le X^{0.20}$，任给 $D>0$，一致有
$$
 \sum_{p\in E}\chi(p)(p/Y)^{i\tau}
 =1_{q=1}\int_E (x/Y)^{i\tau}\frac{dx}{\log x}
 +O_{D,F}(Y\ell^{-D}). \tag{10}
$$
为明确扭曲范围，给出证明。使用 [Thorner–Zaman 式 (2.4) 的 Vinogradov–Korobov 无零区](https://arxiv.org/pdf/2108.10878#page=5)和 [Siegel 界的零点推论](https://people.math.harvard.edu/~elkies/M259.02/free_q.pdf#page=5)。在 $q=1$ 时可由模二主特征得到同样的 $\zeta$ 无零区。可能的实例外零满足
$1-\beta\gg_F q^{-1/(2F+2)}\gg_F\ell^{-1/2}$。因此适当小的常数 $c>0$ 给
$$
 \eta=c\ell^{-2/3}(\log\ell)^{-1/3},\qquad
 \sigma\ge1-4\eta,\quad |t|\le 2X^2
$$
内无零。这里的充分大门槛可以是无效的。

在 $\sigma=1-\eta, |t|\le X^2$ 及 $\sigma\in[1-\eta,1+1/\ell], |t|=X^2$ 上有 $|L'/L|\ll\ell/\eta$。具体而言，取 $G=L(s,\chi)$，模一改取 $G=(s-1)\zeta(s)$。以 $s_0=1+2\eta+it$ 为中心、半径 $5\eta$ 的圆盘内，$G$ 全纯且不为零。对非主特征用周期部分和 $\ll q$ 作分部求和，主特征用 $\zeta(s)=s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}dx$，均得 $\log|G|\ll\ell$。圆心由 Euler 乘积得 $|G(s_0)|\gg\eta^2$。取在圆心为零的 $f=\log(G/G(s_0))$，有 $\Re f\le M\ll\ell$。对 $f/(2M-f)$ 用 Schwarz 引理，再在半径 $4\eta$ 内用 Cauchy 导数估计，得半径 $3\eta$ 内 $|G'/G|\ll\ell/\eta$。还原模一的单极点项，在所用线段上其代价至多 $1/\eta$。

将 $1_{E/Y}$ 与宽 $\ell^{-D-5}$ 的光滑概率核卷积为 $\psi$。端点代价按整数个数估计为 $O(Y\ell^{-D-5}+1)$，不依赖 $\tau$。用 $\Lambda(n)/\log n$ 替换素数时，素数幂只多出 $O(\sqrt Y\ell^2)$。记
$$
 \Psi(s)=\int_0^\infty\frac{\psi(v)}{\log(Yv)}v^{s-1}\,dv.
$$
Mellin 反演的被积式为 $-L'(s,\chi)Y^s\Psi(s+i\tau)/L(s,\chi)$，起始线 $\Re s=1+1/\ell$。在本段实部范围，对任意固定 $j$，分部积分给
$|\Psi(\sigma+it)|\ll_{j,D}\ell^{O_D(j+1)}(1+|t|)^{-j}$。
截到 $\pm X^2$ 后移至 $\sigma=1-\eta$。原线两尾可用绝对收敛的 $\sum\log n/n^{1+1/\ell}\ll\ell^2$，两横边用上述导数界。因 $|\tau|\le X^{0.20}$，它们都可忽略。新竖线积分为 $O_D(Y^{1-\eta}\ell^{O_D(1)})$，由 $Y\gg X^a$ 可省任意固定对数幂。仅模一的极点给 $Y\Psi(1+i\tau)$，去掉平滑端点即为 (10)。

### 4.3 在第一边作线性插值

不能对阶梯相位 $e(t\lfloor w\rfloor/J)$ 直接作有限项连续傅里叶截断而忽略跳点，第一边可能短于 $U$。这里单独为 $q\le\ell^F$ 使用连续插值。记 $w=U\log(x/Y_1)$，$\alpha=t/J\in[0,1)$，以
$$
 B_\alpha(w)= e(\alpha\lfloor w\rfloor)
   (1-\{w\}+\{w\}e(\alpha))
$$
替换第一边的相位。此处还须将第 3 节的 $D_N$ 换成所有满足
$$
 0\le j<J,\quad U\log((N-R)/P)-3 \le j\le U\log((N-L)/P)+1
$$
的整数。这样任意实数 $x$ 的乘积若在窗内，两个相邻码都被覆盖。对窗外被覆盖的乘积，距相应端点仍 $\ll X/U$，因为对数偏差至多 $4/U$。码数 $\ll UH_0/X$，两个码的线性加权在 $[0,1]$ 内。故 (5) 的常数倍及 (6) 仍适用。

令 $\operatorname{sinc}(v)=\sin(v)/v$，零点取 1。精确恒等式为
$$
 B_\alpha(w)=\sum_{k\in\mathbb Z}
  \operatorname{sinc}^2\!\big(\pi(\alpha+k)\big)e((\alpha+k)w).
$$
因为左端为 $\sum_{j\in\mathbb Z}(1-|w-j|)_+e(\alpha j)$，乘以 $e(-\alpha w)$ 后成为周期一的连续函数。分段积分得到三角核的傅里叶系数如上，级数绝对一致收敛。代入 $w=0$ 得系数非负且和为 1。截去 $|k|>\ell^{D+3}$ 的尾和为 $O(\ell^{-D-3})$，保留的 $\tau=2\pi U(\alpha+k)$ 绝对值均小于 $X^{0.20}$。由 (10)，第一边归一化后可替换为
$$
 1_{q=1}Y_1^{-1}\int_E B_\alpha(U\log(x/Y_1))\frac{dx}{\log x}
$$
且误差 $O_{D,F}(\ell^{-D})$，这里 $E$ 是原第一边素数限制对应的实区间。对误差项，取 $Q=\lfloor\ell^F\rfloor$，利用 $1/\varphi(q)\le1$、$|\chi(N)|\le1$ 及 (8) 的两条长边，余下 $\sum^+|F_2 F_3|\ll1$。按 (7) 的归一化，每盒总误差为 $O(H_0\ell^{-D})$。取 $D>B_0+10$ 即够。这一处必须保留长边均方，逐频率平凡估计会损失 $J$。

### 4.4 模一的积分

将主项做有限逆变换，第一边已变为实积分，另两边仍按素数求和。固定 $y,z$ 后两端多计的实 $x$ 总长度 $\ll X/(Uyz)$，并且 $\log x\gg\ell$。求和后即使用每盒整数调和和，各盒代价 $\ll X/(U\ell)$，仍可吸收。因此回到真实区间 $I$。换元 $m=xyz$ 后，第一条和第二条序列的积分分别给
$$
 c_f\int_I\sum_{y,z>X^b\ {\rm prime}}
 \frac{1_{m/(yz)\ \text{满足第一边限制}}}{yz\log(m/(yz))}\,dm,\qquad
 c_{f_0}=1/6,\quad c_{f_1}=1/4 .
$$
取 $v=\log_X y,\ w=\log_X z$。实际求和只须 $v,w\in[b,2]$。有 $\log_X m=1+O(1/\ell)$ 一致成立，且所有有效分母满足 $\log_X(m/(yz))\ge a$。素数倒数测度 $\sum_p p^{-1}\delta_{\log_X p}$ 在该紧区间上弱收敛至 $dv/v$，可由 (10) 在 $\tau=0$ 时分部求和得到。实际域与极限域的差异只在宽度 $O(1/\ell)$ 的有限条直线带内。先放大到固定宽度，利用乘积测度收敛，再令宽度趋于零，证明误差对 $m,N$ 一致。于是
$$
 I_f=c_f\iint_{\Omega_f}\frac{dv\,dw}{vw(1-v-w)},\qquad
 \Omega_f=\{v,w>b,\ 1-v-w\in E_f\},
 \quad E_{f_0}=(b,\infty),\ E_{f_1}=[a,b].
$$
用 $\ell/\log N\to1$，得到 (2) 的总质量。

## 5. 高导子和共同例外

对每个高度档，固定 $f$，用区间 $[X^d,2X^d]$ 覆盖 $[X^{0.08},2X^{d_*}]$，从下端翻倍并补最后一档 $d=d_*$。重叠处任选一档即可。令 $Q=\lfloor2X^d\rfloor$。若有某个窗口违背 (2)，去掉第 4 节已处理的低导子后，至少有一档的原始投影绝对值之和大于常数倍的 $H_0\ell^{-B_0-1}$。按该档与高度档分组。对每个不同的 $N$ 只取一个见证窗口。该组目标集记为 $S$，$M=|S|$。

### 5.1 同一相位适用于所有盒

取
$$
 c_{q,N}=\frac{X^d}{C\ell\,\varphi(q)}
$$
于当前档内符合奇平方自由、$(q,N)=1$ 和 $q\le N^s$ 的模数，其余取零。取绝对常数 $C$ 充分大，则 $0\le c_{q,N}\le1$。写 $G_i(q,N)$ 为盒 $i$ 的本原特征投影分子，对各三元组乘 $1_{D_N}(g)$，不除 $\varphi(q)$，不乘序列的 $1/6$ 或 $1/4$。由 (6) 和见证条件，
$$
 \sum_{q\le Q,N\in S}c_{q,N}\left|\sum_i G_i(q,N)\right|
 \gg M H_0 X^d\ell^{-B_0-2}. \tag{11}
$$
更精确地，(6) 先界定所有盒合并后的投影差，再在 $(q,N)$ 层取绝对值。按硬窗口的投影差计入阈值等价可用。**不能把 (6) 套在先逐个特征取绝对值的和上。**

取 $\mathcal L\ge576$，使它支配所需固定对数幂、所有绝对常数及 $1\le n\le\lceil2X\rceil^2$ 的 $\tau(n)$ 上界，可取 $\mathcal L=X^{o(1)}$。初等证明是对任意 $\delta>0$，大素数满足 $k+1\le 2^k\le p^{\delta k}$，小素数有限，逐个吸收 $\sup_k(k+1)p^{-\delta k}$。由盒数及 $W_c P\ll H_0$，(11) 的右侧可覆盖 $\sum_i W_c P_i M X^d/\mathcal L$，这里 $P_i$ 是盒 $i$ 的三边底数乘积。

令 $z_{q,N}=\sum_i G_i(q,N)$，取 $u_{q,N}=c_{q,N}\overline{z_{q,N}}/|z_{q,N}|$，零点置零。先乘相位，再交换盒和并用三角不等式。于是有一个盒满足
$$
 \left|\sum_{q\le Q,N\in S}u_{q,N}G_i(q,N)\right|
 \ge W_c P_i M X^d/\mathcal L. \tag{12}
$$
定义
$$
 w_{q,t,N}=u_{q,N}\widehat D_N(t)/W_c,\qquad
 T(\chi,t)=\sum_{N\in S} w_{q,t,N}\overline{\chi(N)}.
$$
$|w_{q,t,N}|\le1$，可以随模数、频率、窗口变化，但不随同一模数的特征变化。故 (7)、(12) 给
$$
 M X^d/\mathcal L\le\sum^+|F_1F_2F_3 T|. \tag{13}
$$

### 5.2 目标第四矩

固定 $t$ 后可把非负第四次幂放宽到全部特征。展开并正交，只有 $N_1 N_2\equiv N_3 N_4\bmod q$ 的项保留，系数模至多 $\varphi(q)\le Q$。已知前两项且乘积相等时，后两项至多 $\mathcal L$ 种，可用至多 $Q$ 个模数。若两积不同，非零整数差至多有 $\mathcal L$ 个正约数。由此
$$
 \sum^+|T|^4\le JQ\mathcal L(QM^2+M^4).
 \tag{14}
$$
这一步对 $N$ 的要求仅为互异且正整数，不要求窗口互异、位于共同中心或互不相交。

### 5.3 指数和吸收

将 $\log_X Y_i$ 各改动 $O(1/\ell)$ 得 $x_1\ge a,\ x_2,x_3\ge b,\ x_1+x_2+x_3=1$。确实，先抬到各下限，若和大于 1 则按超过下限的余量调低，若不足则补上。因 $a+2b<1$ 且初始和为 $1+O(1/\ell)$，改动量如述。于是 $J\le\mathcal L X^{1-h}$ 及 $X^{1-x_k}\le\mathcal L Y_iY_j$。记 $g_k=(2d-h+x_k)_+$。由 (8)、(14)
$$
 \sum^+ |F_i F_j|^2\le\mathcal L^3 X^{g_k},\qquad
 \sum^+ |T|^4\le\mathcal L^3 X^{1-h}(X^{2d}M^2+X^d M^4).
$$
在 (13) 中对三项 $|F_i F_j|^{1/2}$ 和 $|T|$ 作四次 Hölder。若 $M>0$，约去 $M^2X^{4d}$ 得
$$
 M^2\le\mathcal L^{16}X^E(1+M^2/X^d),\qquad
 E=1-h-2d+\sum_{k=1}^3 g_k. \tag{15}
$$
按三个正部中选取的仿射项数 $0,1,2,3$，可分别使用以下上界。
$$
 E_0=1-h-2d,\quad E_1=2(1-h)-a-b,\quad
 E_2=3(1-h)+2d-1-a,\quad E_3=4(1-h)+4d-2.
$$
在 $h\ge0.817,\ 0.08\le d\le\kappa(2h-0.817)$，前两项及减去 $d$ 的版本都可取最小 $d$。后两项及减去 $d$ 的版本都可取最大 $d$，代入后均随 $h$ 减小而增加。四项的最大值逐一为

| 项 | $\sup E_i$ | $\sup(E_i-d)$ |
|---|---:|---:|
| 0 | 0.023 | −0.057 |
| 1 | −0.030666… | −0.110666… |
| 2 | 0.2054 | −0.1703 |
| 3 | 0.2348 | −0.1409 |

故 $E\le0.2348,\ E-d\le-0.057$。当 $2\mathcal L^{16}\le X^{0.05}$ 时，(15) 右端含 $M^2$ 的项可吸收到左端。特别地
$$
 M\le2\mathcal L^{16}X^{0.1174}. \tag{16}
$$
这条较宽松的常数与 Lean 中的有限定理一致。合并两个序列与 $O(\ell^2)$ 个高度及导子档，得 (2) 所需共同例外界。

## 6. Selberg 传递与常数

取 $D=\lfloor N^s\rfloor,\ Z=\lfloor\sqrt D\rfloor$。有 $1\le Z^2\le D\le H$，且 $N-m>H/4>Z$。令
$$
 G=\sum_{\substack{k\le Z,\ (k,2N)=1\\k\ \text{平方自由}}}\prod_{p\mid k}\frac1{p-2},
 \qquad \Pi=\sum_{1<q\le D}|P_q|,\qquad \mathcal H_D=\sum_{1\le j\le D}\frac1j.
$$
使用有限反射传递定理（项目模块 `HourTransferFinite`）及 (3)，取 $C=2,\ Y=X^a$，有
$$
 (1-3/(Y-1))\sum_{\substack{m\in I\\N-m\ \text{素数}}}f(m)
 \le \frac{P_1}{G}+\mathcal H_D^8\sqrt{2CH\Pi}. \tag{17}
$$
这里不要求 $(q,m)=1$。为让传递可独立复查，另给一条无需 (17) 的纸面推导。

令 $g=(q,m)$。由 (3) 在每个素因子上相乘，
$$
 \sum_{r\mid q}M_r(m;N)/\varphi(q/r)=1_{q/g\mid N-m}/\varphi(g).
$$
右边减 $1_{q\mid N-m}$ 非负。只有 $g>1$ 时非零，此时 $q\mid N-m$ 与 $(q,N)=1$ 矛盾。固定 $m$ 后全部模数上的额外项至多
$\tau(N-m)(\prod_{p\mid m}(1+1/(p-1))-1)\ll X^{-a}\tau(N-m)$，因为 $f(m)>0$ 时至多三个素因子且都至少 $X^a$。用 (4) 和 $\sum_{v\le D}1/\varphi(v)\ll\ell$，得
$$
 E_q=\sum_{\substack{m\in I\\q\mid N-m}} f(m)-P_1/\varphi(q),\qquad
 \sum_{q\le D}|E_q|\ll \ell\Pi+X^{-a}(H\ell+\sqrt X)\ll H\ell^{-39}.
$$
平凡计数给 $|E_q|\ll H/\varphi(q)$，因 $q\le H$。对平方自由 $q$ 有 $9^{\omega(q)}/\varphi(q)\le18^{\omega(q)}/q=\tau_{18}(q)/q$，其中 $\tau_{18}$ 为有序 18 因子分解数。调和求和及 Cauchy 给 $\sum3^{\omega(q)}|E_q|\ll H\ell^{(18-39)/2}$。

记上面 $G$ 中的整数族为 $\mathcal D$，$w(p)=1/(p-2)$，$g_0(p)=1/(p-1)$，乘法延拓。取
$$
 A_d=\sum_{k\in\mathcal D,\ d\mid k}w(k),\quad
 \lambda_d=\mu(d)A_d/(Gg_0(d)),\quad d\in\mathcal D.
$$
从 $pd\mid k$ 删除 $p$，若 $p\nmid d$，得 $A_{pd}\le w(p)(A_d-A_{pd})$，从而 $A_{pd}\le g_0(p)A_d$，故 $|\lambda_d|\le1$。交换约数求和得
$\sum_{r\mid d,\ d\in\mathcal D}\lambda_d g_0(d)=\mu(r)w(r)/G$。又
$1/g_0((d,e))=\sum_{r\mid(d,e)}1/w(r)$，故 $\sum_{d,e\in\mathcal D}\lambda_d\lambda_e g_0([d,e])=1/G$。对素数 $N-m>Z$，$\sum_{d\mid N-m,\ d\in\mathcal D}\lambda_d=1$，对一般整数其平方非负。平方展开，每个 $q=[d,e]$ 至多出现 $3^{\omega(q)}$ 次，故主项为 $P_1/G$，余项由上段控制。通过 (17) 直接得到的误差项为 $O(H\ell^{-12})$，亦已足够。

令 $G_0$ 去掉对 $N$ 的互素限制，按与 $N$ 的公因子分组有 $G_0\le G\mathfrak S/C_0$。将 $w$ 在非奇平方自由数上延拓为零，写作 $w=(n\mapsto1/n)*b_0$。有 $b_0(2)=-1/2$，奇素数上 $b_0(p)=2/(p(p-2)), b_0(p^2)=-1/(p(p-2))$，其余素数幂为零。故 $\sum|b_0(n)|(1+\log n)<\infty$ 且 $\sum b_0(n)=1/(2C_0)$。调和求和给
$$
 G_0=\log Z/(2C_0)+O(1),\qquad
 1/G\le(1+O(1/\ell))\,4\mathfrak S/(s\log N).
$$
结合 (2)、$\log(N-m)\le u\log N+O(1)$，各序列分别贡献至多 $(4u I_f/s+o(1))\mathcal B$。因为 $s=\kappa u$，合并即得 (1)。

积分也可独立用正级数核算。记 $c=1-2b,\ r_l=(c-l)/(c(1-l))$，
$$
 J(l)=\int_l^c\frac{\log((1-x-b)/b)}{x(1-x)}dx,\quad
 \mathcal I=I_0+I_1=J(b)/3+(J(a)-J(b))/2 .
$$
这来自先固定第一因子指数 $x$，沿第二因子指数积分。代入 $v=(c-x)/(c(1-x))$，得
$$
 J(l)=\sum_{n\ge1}\frac{r_l^{n+1}}{n+1}
 \left(2\sum_{\substack{1\le j\le n\\j\ \text{奇}}}c^j/j\right).
$$
括号项上界 $2c/(1-c^2)$，在 $n=M$ 后的余项不超过
$2cr_l^{M+2}/((1-c^2)(M+2)(1-r_l))$。用有理数上下界相减可得 (1) 中常数。此处用的是 $0.37570$ 的新参数，旧的扣款预算不可直接照搬。

## 7. 逐目标还差什么

只看反射侧，(9) 的最后一项是 $\ell JQ/\sqrt X$。当 $Q\asymp X^d$ 时，该项的幂为 $d+1/2-h$。要有任意指定的对数节省，足够有 $d+1/2<h$ 且保留固定余量。在 $h=0.817$，本稿要求到 $d=0.37570$，逐目标估计停在 $0.317$ 附近，相差 $0.05870$。这个差在 (15) 里出现为 $E_3=4(0.05870)=0.23480$，再对 $M^2$ 开平方才得到 $0.11740$。

可以更精确地表述为什么四矩不能排除最后一个目标。在 $M=1$ 时，第四矩的乘积相等项已经允许 $JQ^2$ 量级，上界 (15) 在上述端点允许 $1\le X^{0.2348+o(1)}$。即使把不等乘积的贡献全部删掉，仍没有矛盾。若只改进 (13) 右侧应用 Hölder 后的上界，则需在瓶颈处给这个**一次**上界再省 $X^{0.05870}$ 并支付对数和约数损失，或给**四次**上界再省 $X^{0.2348}$ 外加相应损失。这只是该估计的充分改进幅度，不是对真实误差的下界。

下面的两项推论可直接从 (9) 读出，均只针对反射扣款。

* 在整个曲线上，用 $d\le\kappa\min(1,2h-0.817)$。若 $h>0.5+\kappa=0.9598531211750\ldots$ 并留固定余量，所有反射模数都可逐目标处理。
* 在 $A=0$ 时，允许将 $u$ 改成 $\log_N H$，因 $p\le H$。为保留 (1) 的主项比例，**同时**将 $s$ 改为 $\kappa\log_N H$。此时 $d\le\kappa h$，只要 $h>0.5/(1-\kappa)=0.9256741445728\ldots$ 并留固定余量，反射侧即可逐目标处理。这是降低所需筛层后的命题，不能据此断言原曲线上较大筛层的所有投影都小。

估计 (9) 在最坏处的损失来自单边大筛的 $JQ^2$ 和双边大筛的 $JQ^2$ 同时占优。单独改进目标的不等乘积计数、改进无零区、把格子加密或缩小两端带宽均不能靠上述不等式消去这项。仍需在高导子上利用具体剩余类、筛权或素数系数的相位，或重构筛法以降低所需层。

### 7.1 为什么升高矩、改变配对仍有共同限制

接下来只分析上述不等式包含多少信息，不把抽象模型等同于真实素数和。去掉固定常数及对数幂，将谱集合的总权记作 $V=JQ^2$。设每个谱点的形式幅度均为
$
 |F_i|=Y_i^{-1/2},\qquad |T|=\sqrt M.
$
对任意非负整数 $k_1,k_2,k_3$ 和 $r$，这个常幅度模型同时满足
$
 \int\prod_i |F_i|^{2k_i}=\frac{V}{\prod_iY_i^{k_i}}
 \le 1+\frac{V}{\prod_iY_i^{k_i}},\qquad
 \int |T|^{2r}=V M^r.
$
这里的积分可具体理解为单点上质量 $V$ 的积分。第一式已经符合把任意幂乘积当作一个多项式再用大筛的界。第二式只用到目标矩的相等乘积对角额度。它们却同时允许
$
 \int|F_1F_2F_3T|=JQ^2\sqrt{M/P}\ \ge MQ
 \quad\Longleftrightarrow\quad
 M\le(JQ)^2/P.
$
所以单靠这些范数界对非负幅度数组做推理，即使同时使用所有阶数，也不能排除大小在这个范围内的目标集。取 $J=X^{1-h},Q=X^d,P=X$，右端为 $X^{2(d+1/2-h)}$。最短高度和最高筛层代入恰是 $X^{0.1174}$。对真实特征族的常数、素数密度对数、整数量化等作 $X^{o(1)}$ 调整不改变这个幂层面的观察。它不否定能利用实际相位、特征的正交结构或更强的分布估计。

同一现象有一个不依赖模型的权重计算。作任意次 Hölder 拆分，第 $j$ 组用权重 $\lambda_j\ge0$，$\sum_j\lambda_j=1$，其混合矩对应的长度指数为 $z_j=\sum_i k_{ji}x_i$。对每条边的幂要求 $2\sum_j\lambda_j k_{ji}=1$，若有一部分只取平凡上界则左边更小。由 $\sum_i x_i=1$ 得 $\sum_j\lambda_j z_j\le1/2$。于是单目标的模数归一化上界指数满足
$
 \sum_j\lambda_j(1-h+2d-z_j)_+-d
 \ge 1-h+d-\sum_j\lambda_j z_j
 \ge d+1/2-h .
$
在 $h=0.817,\ d=0.37570$ 时，任何允许的 $x_i$ 均有 $2d-h+x_i\ge0.0294$，因此第 5.3 节的 $E=0.2348$ 对每个三素数盒都取到，除去几种极端分解也不降低这个最坏指数。这个限制针对所写的一类混合大筛上界。改善对角项以外的目标矩、单纯增加 Hölder 组合数都无法完成任务。

### 7.2 可以消掉所有相等字符和一批不同字符

这一段跳过常幅度模型中丢失的相位，先在同一个模数内相加。只考虑 $h-0.501\le d\le d_*$，更低的模数用 (9)。固定一个三素数盒，$P=Y_1Y_2Y_3$，$Q\asymp X^d$，置 $a_\chi(t)=F_1 F_2 F_3$，以及
$
 \mathcal E_N=\sum_{q\asymp Q}\frac1{\varphi(q)}
   \sum_{t\in\mathbb Z/J}\left|\sum_{\chi\bmod q}^{*}
        \overline{\chi(N)}a_\chi(t)\right|^2.
$
模数仍限于奇平方自由且与 $N$ 互素者。由 (7)、$|\widehat D_N|\ll H_0/X$ 和 Cauchy，逐目标投影绝对值的总和除以 $H_0$ 后至多
$O((J\ell\mathcal E_N)^{1/2})$。故若 $J\mathcal E_N\ll\ell^{-100}$，已经足够支付 $B_0=40$ 和所有盒、模数段。

展开平方，先看 $\chi=\psi$ 的对角。对三条边的联合乘积直接做一次格子 Parseval 和移位大筛。同码乘积的整数跨度至多 $\lceil24P/U\rceil$，每个乘积最多六重，故
$
 \sum^+|a_\chi(t)|^2\ll 1+JQ^2/P,\qquad
 J\mathcal E_{\rm diag}\ll \ell(J/Q+J^2Q/P).
$
两项的幂分别为 $1-h-d\le-0.133$ 和 $1-2h+d\le-0.2583$，固定对数幂可吸收。因此整个对角已经对每个 $N$ 可控。

还能进一步删去所有满足 $\operatorname{cond}(\chi\bar\psi)\le X^\lambda$ 的字符对，包括上述对角。固定 $q,\chi$，每个 $r\mid q$ 产生至多 $\varphi(r)$ 个导子为 $r$ 的比值字符，且比值唯一确定 $\psi$。故每行、每列最多 $X^\lambda\tau(q)$ 项。用 $2|a_\chi a_\psi|\le |a_\chi|^2+|a_\psi|^2$，这一批的绝对贡献乘 $J$ 后至多
$
 X^{\lambda+o(1)}\big(X^{1-h-d}+X^{1-2h+d}\big).
$
例如所有档统一可取 $\lambda=0.132$，还剩 $0.001$ 的幂余量。逐档可取
$\lambda=\min(d+h-1,2h-1-d)-0.001$。在最短高度、最高层处能删到 $0.1917$。

**剩余的充分条件。** 对每个 $N$ 与每个这样的盒段，只需证明
$
 J\,\Re\sum_{q\asymp Q}\frac1{\varphi(q)}
 \sum_t\sum_{\substack{\chi,\psi\bmod q\ {\rm primitive}\\
                  \operatorname{cond}(\chi\bar\psi)>X^\lambda}}
 \overline{\chi(N)}\psi(N)a_\chi(t)\overline{a_\psi(t)}
 \ll\ell^{-100}.
$
这是一个带符号的单侧上界。这里无需把全部字符对的模相加，也无须证明每一个字符都小。这个高比值导子的和仍未估出。该条件是 Cauchy 后的充分条件，可能比反射原命题更强。

## 8. 有限定理与复查路径

### 8.1 从硬窗口识别例外

为避免渐近记法掩盖假设，以下写出 Limit.hard_count（项目模块 `SoloReflectionLimit`） 的有限阈值。所有新增模块共用名字空间 `ChenSolo.Reflection`。有限盒族记作 $\mathcal A$，每盒原始三素数本原和为 $G_i^{\rm hard}(q,n)$，不含 $1/\varphi(q)$ 和 $1/6$、$1/4$。$S$ 为目标集。给 $n\in S$ 配整数区间 $[\lambda_n,\rho_n)$，可在集合外将两端延拓为零。令 $n\le N_0\le R_0^2$，且
$$
 U\rho_n\le(K_0+U)\lambda_n,\qquad
 24P_i\le UB,\qquad \lambda_n+B<n,\quad \rho_n+B<n .
$$
适用参数为 $N_0=\lceil 2X\rceil,\ R_0=\lceil\sqrt{N_0}\rceil,\ B=\lceil48X/U\rceil$。定义
$$
 C_{\rm end}=24\big((2B+1)\mathcal H_{R_0}+R_0\big)\mathcal H_Q^2,\qquad
 T=\frac{X^d}{C\ell}.
$$
对每个 $n$ 取任意 $\mathcal F_n\subseteq\{q\le Q:q\ {\rm squarefree},\ (q,2n)=1,\ \varphi(q)\ge T\}$。权 $c_{q,n}=1_{q\in\mathcal F_n}T/\varphi(q)$ 符合有限定理的条件。若
$$
 T\sum_{n\in S}\sum_{q\in\mathcal F_n}
     \frac{\left|\sum_{i\in\mathcal A}G_i^{\rm hard}(q,n)\right|}{\varphi(q)}
 \ \ge\
 \sum_{i\in\mathcal A} W_c P_i M X^d/\mathcal L
    +M|\mathcal A|T C_{\rm end}, \tag{18}
$$
且第 5.3 节的参数条件及除数上界成立，则 (16) 成立。这里的额外端点项不含任何待估计的字符和。每个目标、每个盒用两条长度至多 $2B+1$ 的整数带，每个乘积最多六次，每条带的约数和上界为 $2((2B+1)\mathcal H_{R_0}+R_0)$，逐点本原核上界为 $\mathcal H_Q^2\tau(n-m)$。三者给出常数 $24$。这个有限版本比 (6) 多付一档调和和且逐盒收取误差，因 $K=B_0+20$，仍为 $o(H_0\ell^{-B_0-1})$。给定任一违例档，(18) 因而可由纸面参数代入得出。

### 8.2 Lean 4.36.0 对照

下表按证明用途排列。文件名前缀均为 `ShortIntervalChenSoloReflection`，源码仅作本地研究检查。表中“已验”专指本地 Lean 检查。

| 已验内容 | 模块 |
|---|---|
| 有限傅里叶反演、系数界、格子 Parseval、两素数表示数 | Fourier（项目模块 `SoloReflectionFourier`）、Bins（项目模块 `SoloReflectionBins`）、Pair（项目模块 `SoloReflectionPair`） |
| 对数格子、同码整数跨度、编码数、硬窗差异只能出现在端点 | Grid（项目模块 `SoloReflectionGrid`）、Window（项目模块 `SoloReflectionWindow`） |
| 由项目普通移位乘法大筛得到 (8) | Bridge（项目模块 `SoloReflectionBridge`）、Mean（项目模块 `SoloReflectionMean`）、Low（项目模块 `SoloReflectionLow`） |
| 真实字符与目标第四矩、三素数乘积展开、选取共同相位与一个盒 | Spectrum（项目模块 `SoloReflectionSpectrum`）、Transport（项目模块 `SoloReflectionTransport`）、Phase（项目模块 `SoloReflectionPhase`） |
| 四次 Hölder、八段仿射界、吸收及 (16) | Holder（项目模块 `SoloReflectionHolder`）、Scale（项目模块 `SoloReflectionScale`）、High（项目模块 `SoloReflectionHigh`）、Complete（项目模块 `SoloReflectionComplete`） |
| 本原和按导子重组、乘积核 (3)、含非单位的 Selberg 上界 (17) | Induce（项目模块 `SoloReflectionInduce`）、Product（项目模块 `SoloReflectionProduct`）、Selberg（项目模块 `SoloReflectionSelberg`） |
| 固定整数的绝对本原核和、小约数配对、六重数、两端误差和 (18) | Endpoint（项目模块 `SoloReflectionEndpoint`）、Strip（项目模块 `SoloReflectionStrip`）、Count（项目模块 `SoloReflectionCount`）、Leak（项目模块 `SoloReflectionLeak`）、Limit（项目模块 `SoloReflectionLimit`） |
| 允许每个目标取不同的模数子集，直接以 (18) 作输入 | Shell（项目模块 `SoloReflectionShell`） 中的 `conductor_count` |
| 单个目标的硬窗口式 (9) 与显式边缘费 | Single（项目模块 `SoloReflectionSingle`） 中的 `Cube.single_bound` |
| 常幅度模型、任意权重的指数下界和端点等号 | Barrier（项目模块 `SoloReflectionBarrier`） |
| 三素数同码大筛与对角两项的幂余量 | Diagonal（项目模块 `SoloReflectionDiagonal`） 中的 `Cube.triple_mean` 和 `diagonal_margin` |

第 7.2 节按比值字符导子筛去部分非对角的步骤仍是纸面推导。

已验依赖包括项目的 ChenCleanLargeSieve.sharp（项目模块 `CleanLargeSieve`）、目标第四矩（项目模块 `ThetaFour`）、[八段界](../../lean/ShortIntervalChenHourPairsScale.lean)、有限 Selberg（项目模块 `HourTransferFinite`） 和 三素数表示数（项目模块 `HourTransferTriples`）。它们的源头和依赖可由各模块的 import 复查。以上 Lean 结论均为有限命题，未在 Lean 内构造全体窗口的二进覆盖、验证 (10) 及其应用、推导渐近密度或将两个分支接成冻结任务。

### 8.3 复算记录

[纯 Python 复算](../../certificates/pulse/Chen-20261214-SoloReflection.py) 只用标准库，运行 `python Chen-20261214-SoloReflection.py`。精确有理数在 $M=192$ 处给出
$$
 0.3939234440730\le\mathcal I\le0.3939234440731,\qquad
 3.4265153453038\le4\mathcal I/\kappa\le3.4265153453039.
$$
另外逐一复核参数梯形、长度单纯形和八个仿射分支的顶点，使用 34,254 组有理数实例检查非单位纠偏，再用 30 组浮点样例校验码数、两端定位及傅里叶反演。样例的最大浮点误差约 $2.51\cdot10^{-15}$。数值测试只作交叉检查。
