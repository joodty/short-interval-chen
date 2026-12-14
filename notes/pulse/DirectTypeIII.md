# 三平滑变量完成后，对余积再做算术差分

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。本文接续[三平滑变量稿](Triple.md)和[非共振直筛稿](Detuned.md)。得到三平滑变量估计的一个额外支路，适用于余积偏长且固定的那份模数还可继续分解的场合。末节给出一组参数，原先的 (T3) 在最坏角点是空区间，这里可保留固定正幂。尚未完成所有大标记行的分配、整个筛下界或 Lean 核验。

## 1　结论

沿用三平滑变量稿 (T1)–(T8) 的符号。式 (T7) 中 $q=q_0 y,\ y\asymp Y=N^s,\ q\asymp N^d$，余积 $c\asymp C=N^\sigma$，Mellin 包长 $T=N^\lambda$，三频乘积长
$$
B=N^{3(d+\lambda)-\mu+\sigma} .
$$
允许 $q,c$ 两指标之间有任意有界权。使用 $\ll_*$ 时省去固定的约数损失 $N^{o(1)}$，变换步骤的小幂 $N^{O(\epsilon)}$ 最后合并。

设 $k\ge1$ 固定。给每个 $q_0$ 选取分解
$$
 q_0=A_1\cdots A_k P,\qquad A_i\le N^{a_i},\qquad
 P=N^{b+o(1)} .
$$
$A_i=1$ 也允许。$P$ 是终端模数，不要求为素数。可按二进层分开。取 $\theta>0$，要求
$$
 \begin{aligned}
 g_*=\min\big\{&
 \sigma-a_1-\theta,\quad
 \min_{2\le i\le k}(\sigma-a_i),\quad
 b/2,\quad(\sigma-\lambda)/2,\quad
 \sigma-(b+\lambda)/2\big\}>0,\\
 \chi_*&=\min\{\theta,\ g_*/2^{k+1}\}.
 \end{aligned} \tag{V1}
$$
$k=1$ 时略去空的最小值。若只有逐项分解的存在性，先固定 $q_0$ 的一个合格分解即可，同一 $q_0$ 的第二份平方不必再选。

**命题。** 在上述条件下，三平滑变量稿 (T2) 的右侧可换为
$$
 N^{2(d+\lambda)-\mu+\sigma+O(\epsilon)+o(1)}
 \left(
 \frac1{YC}+\frac1{YN^d}
 +N^{-\chi_*}\frac{\sqrt{N^d Y T}}B
 \right)^{1/2}.
 \tag{V2}
$$
特别地，当 $\sigma\le d$ 时，选取 $s$ 的充分条件成为
$$
 4(d+\lambda)-2\mu+\sigma<s<
 2\mu-2\sigma-3(d+\lambda)+2\chi_* . \tag{V3}
$$
所需余量取严格正数。若 (T3) 已够用，无需满足 (V1)。

这里的新节省发生于 Poisson 的非零频率。先保留 $c,c'$ 上的符号，固定 $q_0,y,y'$ 与非零频率 $\ell$。单独来自 $y$ 或 $y'$ 的素数只涉及两个余积中的一个。真正耦合的部分集中在 $q_0$ 和 $(y,y')$。下面先处理这个耦合在单个素数上的形状。

## 2　局部混合核

对奇素数 $p$，仍用三平滑变量稿 (T5) 的 $K_p$。对 $a,b,h\in\mathbb F_p^\times$，令
$$
 U_p(c,d)=p^{-1/2}\sum_{x\in\mathbb F_p}
 K_p(ax/c)\overline{K_p(bx/d)}\,e_p(hx),
 \qquad c,d\in\mathbb F_p^\times .
 \tag{V4}
$$
在非单位处按零。此处 $d$ 暂指第二个余积变量，和模数指数无关。由 [Fouvry–Kowalski–Michel 推论 3.4](https://arxiv.org/pdf/1405.2293#page=18)，$|U_p|\ll1$。设 $d,d'$ 是两个不同的非零类，写
$$
 D_p(c)=U_p(c,d)\overline{U_p(c,d')}.
$$

**局部引理。** 对任意固定 $m\ge1$、模 $p$ 互异的 $b_1,\dots,b_m$、每个位置独立选择恒等或复共轭的 $\iota_j$，有
$$
 \sup_{t\in\mathbb F_p}\left|
 \sum_{c\bmod p} e_p(tc)
       \prod_{j=1}^m \iota_j D_p(c+b_j)\right|\ll_m\sqrt p.
 \tag{V5}
$$
特别地，$t=0$ 时也有同样的界。这个引理不需要确定混合核的全部几何单值群。

### 2.1　两次 Fourier 变换

以下先忽略 $K_p$ 里的常数修正，(V4) 中逐点只损 $O(p^{-3/2})$，因为 $|\mathrm{Kl}_{3,p}|\le3$ 且修正为 $1/(p(p-1))$。写
$$
 \mathcal F f(s)=p^{-1/2}\sum_x f(x)e_p(sx),\qquad
 If(s)=1_{s\ne0}f(1/s).
$$
固定 $\xi=b/d$，令
$f(x)=1_{x\ne0}\overline{\mathrm{Kl}_{3,p}(\xi x)}e_p(hx)$。
展开第一个三维核后，(V4) 的主部正是
$$
 \frac1p\sum_{u,v\ne0} e_p(u+v)
               \mathcal F f\left(\frac{a}{cuv}\right)
 =(\mathcal F I\mathcal F I\mathcal F f)(a/c).
$$
具体地，写 $A=a/c$，右端按算子定义等于
$$
 p^{-1}\sum_{U,V\ne0} e_p(AU+V/U)\mathcal F f(1/V).
$$
令 $u=AU,\ v=V/U$，便得到左端。对第二个三维核先求 $x$ 和，得
$$
 \mathcal F f(s)
 =1_{s+h\ne0}\,\mathrm{Kl}_{2,p}\left(\frac{\xi}{s+h}\right)
      -p^{-3/2},\qquad
 \mathrm{Kl}_{2,p}(x)=p^{-1/2}\sum_{u\ne0}e_p(u+x/u).
$$
确实 $x$ 和先给 $p1_{uv(s+h)=\xi}-1$，再把 $u,v$ 同时换为负数。因此 $I\mathcal F f$ 是
$$
 t\longmapsto \mathrm{Kl}_{2,p}\left(\frac{\xi t}{1+ht}\right)
 \tag{V6}
$$
在除 $0,-1/h$ 外的限制，另有逐点误差 $O(p^{-3/2})$。任意位置可以补上中间延拓的值。小误差经 $\mathcal F I\mathcal F$ 后，其 $\ell^\infty$ 范数至多原 $\ell^2$ 范数 $O(p^{-1})$。两个点的有界改动经同一算子成为
$$
 O(1)\frac1p\sum_{z\ne0} e_p(Az+t/z),\qquad A=a/c\ne0,
$$
各为 $O(p^{-1/2})$，包括 $t=0$。中间一次反演 $I$ 在零处按零或按中间延拓值，也只造成最后一个 Fourier 变换的 $O(p^{-1/2})$ 改动。

### 2.2　几何输入与独立性

这里列出所用的标准结果，避免从一个三维核的一般平方根界直接推测 (V5)。

* 经典秩二 Kloosterman 层几何不可约，在 $\mathbb G_m$ 上光滑，导子有界。见 [Fouvry–Kowalski–Michel 对 Kloosterman 层的说明](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Algebraic-Twists-of-Modular-Forms-and-Hecke-Orbits.pdf#page=74)。
* 对无加性线性组成的纯权零中间延拓，归一化 Fourier 变换仍属此类，保持几何不可约性，迭代两次相当于反射，导子有界性保留。见 [Wu–Xi 引理 2.2](https://arxiv.org/pdf/1603.07060#page=13)。层的标准变换可与这里的 $\mathcal F$ 相差常数符号。
* 若输入在无穷处驯，则 Fourier 变换在 $\mathbb G_m$ 上光滑、在零处驯。这是 Katz《Exponential Sums and Differential Equations》推论 7.4.5 (1)–(2)，可核对[同一推论的应用](https://people.math.ethz.ch/~kowalski/examples-correlation.pdf#page=4)。
* 纯权零光滑层的完整迹和若无几何常数商，则由迹公式和 Deligne 的曲线估计获得平方根界，常数由导子与删点数控制。可对照 [Fouvry–Kowalski–Michel 第 28 页](https://arxiv.org/pdf/1405.2293#page=28)。

(V6) 由分式线性变换拉回秩二层，几何不可约、权零，在无穷处光滑，因为 $h\ne0$。其第一次 Fourier 变换几何不可约，在 $\mathbb G_m$ 上光滑、零处驯。反演后仍几何不可约，无穷处驯。它没有线性加性组成，因为非恒定线性加性层在无穷处野分歧，恒定层则由上次变换仍是 Fourier 层排除。故可再作一次 Fourier 变换，结果同样在 $\mathbb G_m$ 上光滑、零处驯。最后拉回 $A=a/c$，得到在 $c\ne0$ 光滑、无穷处驯的几何不可约层 $\mathcal U_d$。由 §2.1，(V4) 与其迹函数相差 $O(p^{-1/2})$，这一逐点误差在 (V5) 的总和中只花 $O_m(\sqrt p)$。

若 $d\ne d'$，则 $\xi\ne\xi'$。伸缩后的 Kloosterman 层不几何同构。一种直接检查是若几何同构，则由几何不可约性和 Schur 引理，两组非零点上的迹仅差一个固定相位。可是直接对 $x$ 求和得
$$
 \sum_{x\in\mathbb F_p}\mathrm{Kl}_{2,p}(\xi x)
                 \overline{\mathrm{Kl}_{2,p}(\xi' x)}
  =\begin{cases}p-1&\xi=\xi',\\-1&\xi\ne\xi'.\end{cases}
$$
$x=0$ 只贡献 $1/p$，故对充分大的 $p$ 矛盾。公共的分式线性拉回和两次 Fourier 变换均可逆，反演后取中间延拓也由稠密开集唯一决定。因此 $\mathcal U_d$ 与 $\mathcal U_{d'}$ 不几何同构。于是 $\mathcal H=\mathcal U_d\otimes\mathcal U_{d'}^\vee$ 在几何上没有常数子表示或商，且在无穷处驯。

现在平移这份张量或其对偶。因为 $b_j$ 互异，有限奇点 $-b_j$ 各只属于一份。若 $t\ne0$，无穷处的野惯性在原张量上平凡，在扭曲 $e_p(tc)$ 上非平凡，不可能有几何常数商。若 $t=0$，考虑 $-b_1$ 的惯性群在整个几何基本群中的正规闭包。它只作用于第一份。在第一份的表示中，这个正规闭包的像稠密于整个几何单值群，因为杀掉它后所得几何表示在全部有限点无分歧，仅在无穷处允许驯分歧，而这样的几何商平凡。最后一点可对任一有限商用 Riemann–Hurwitz 验证，只有一个允许驯分歧的点时，次数 $n>1$ 的连通覆盖会给 $2g-2\le-2n+(n-1)<-2$。故整个张量没有几何常数商。由上列曲线估计得到 (V5)，删去有限个奇点及把有限个小素数吸收进隐常数均可行。

## 3　保留两份余积的符号

按三平滑变量稿 (T7) 对 $(q_0,v)$ 作 Cauchy，用光滑上包去掉 $b_v$。此处不对每一对 $c,c'$ 的和取绝对值，先只固定 $q_0,y,y'$。记
$$
 q=q_0y,\quad q'=q_0y',\quad g=(y,y'),\quad
 J=[q,q']=q_0yy'/g.
$$
零频沿用三平滑变量稿 (T8) 的精确公式。非零频率 $\ell$ 的部分，每个 $q_0,y,y'$ 的归一化代价需按以下有符号和估计
$$
 \frac1{C^2}\sum_{c,c'}a_c\overline{a'_{c'}}
 I_\ell(c,c')\,\frac1J\sum_{v\bmod J}
 K_q(\pm v/c)\overline{K_{q'}(\pm v/c')}\,e_J(\ell v),
 \tag{V7}
$$
$$
 I_\ell(c,c')=\int \psi(x)
 e\left(\Theta(c,c')x^{1/3}-\ell Bx/J\right)dx,\qquad
 \Theta=\mp3(X B)^{1/3}
       \left(\frac1{q c^{1/3}}-\frac1{q'(c')^{1/3}}\right).
$$
$\psi$ 固定光滑且支于紧正区间，在小 Mellin 包忽略实相位，允许 $B$ 等尺度有 $N^{O(\epsilon)}$ 误差。$a_c,a'_{c'}$ 含全部原始算术权与互素条件，模至多 $N^{o(1)}$。两份权允许不同，但不能在这一阶段人为引入同时依赖 $c,c'$ 的任意系数。

有 $|\Theta|\ll T$，其关于 $c/C,c'/C$ 的任意固定阶导数亦然。若 $|\ell|B/J\gg T N^{\epsilon}$，非驻相分部积分使总尾可略。其余处置
$$
W_\ell=(1+|\ell|B/J)^{-1/2}.
$$
对任意固定阶 $j$，有
$$
\partial_{c/C}^j I_\ell(c,c')\ll_j T^j W_\ell . \tag{V8}
$$
确实，求导后只是 $T^j$ 倍的有界光滑幅度。当 $|\Theta|$ 与 $|\ell|B/J$ 可比且较大时，二阶导数与该尺度同阶，其余大参数用一阶导数，小参数用平凡界。这一步让后面在 $c$ 上再求导时保留 $W_\ell$，避免重复支付整个 Mellin 包长度。还可对 $c/C,c'/C$ 乘固定光滑上包，保证离开零点并覆盖全部原始权。

(V7) 的局部和根据三平滑变量稿 (T8) 除以 $\sqrt{J(J,\ell)}$ 后，每个素数因子均为 $O(1)$。只出现在 $y$ 或 $y'$ 一侧的局部因子可以完全吸入对应的 $a_c,a'_{c'}$。即使其余参数中出现另一侧的 $y'$ 或 $y$，此时二者已固定。共同素数恰为 $q_0g$ 的素因子。对 $p\mid q_0g,\ p\nmid\ell$，其局部因子正是 (V4)，$h=\ell\overline{J/p}$，$a,b$ 含 $N$、符号和两份原模数的立方逆元缩放。对 $p\mid(q_0g,\ell)$，另除掉的 $\sqrt p$ 已经计入 $(J,\ell)$，只保留一个模 $p$ 的有界函数。以下将这些共同因子统一写为 $U_p(c,c')$。

若 $g>N^\theta$，沿用原非零频率界即可。事实上
$$
 \sum_{1\le|\ell|\ll JTN^\epsilon/B} W_\ell (J,\ell)
 \ll_* (J/B)\sqrt{T}\,N^{O(\epsilon)} .
 \tag{V9}
$$
分母按 $d\mid J$ 展开公因子，在每个二进层 $|\ell|\asymp L$ 上用 $\#\{\ell:|\ell|\asymp L,\ d\mid\ell\}\ll L/d$ 即可。于是对任意固定标签，非零频率代价至多 $N^{O(\epsilon)+o(1)}\sqrt{JT}/B$。这样的 $y,y'$ 至多 $O(Y^2/N^\theta)$ 对，由 $\sum_{l>N^\theta}(Y/l)^2$ 得出。这给 (V1) 的第一种节省。余下可设 $g\le N^\theta$，把 $g$ 附到 $A_1$ 上，记 $D_1=A_1g,\ D_i=A_i\ (i>1)$。这些模数与 $P$ 两两互素，且各小于 $C$ 一个固定幂。

## 4　沿余积的差分

先把 $I_\ell$ 除以 $W_\ell$，记 $V(c,c')$ 为所得光滑权。第 $j$ 阶归一化导数 $\ll_j T^j$。暂时只处理
$$
 \mathcal B_\ell=\frac1{C^2}\sum_{c,c'} a_c b_{c'} V(c,c')
                   \prod_{p\mid q_0 g}U_p(c,c').
$$
两个数列可以为任意有界数列，$N^{o(1)}$ 损失略去。先对 $c$ 作外层 Cauchy，去掉 $a_c$ 后，在非负平方和上用 $c/C$ 的固定光滑上包。以 $d_1,d_2$ 表示两份 $c'$。得到
$$
 |\mathcal B_\ell|^2\ll_*
 \frac1{C^2}\sum_{d_1,d_2\asymp C}
 \left|\frac1C\sum_c V_0(c)\prod_{p\mid q_0g}D_p(c)\right|,
 \quad D_p(c)=U_p(c,d_1)\overline{U_p(c,d_2)}.
$$
这里 $V_0$ 是两份光滑权的乘积，依赖已固定的 $d_1,d_2,\ell$。若 $d_i$ 在某共同素数上非单位则原项可设为零。

依次以 $D_i$ 为移位步长做 $k$ 次算术 van der Corput。取 $H_i=\lfloor C/D_i\rfloor$，$h_i$ 在 $[1,H_i]$ 取整数。具体地，对 $D_i$ 周期、绝对值 $\ll_*1$ 的 $F$ 与支撑长 $O(C)$ 的 $G$，$|G|\ll_*1$，把 $\sum_c F(c)G(c)$ 写成 $\sum_c F(c) H_i^{-1}\sum_{h\le H_i}G(c+hD_i)$。Cauchy 后展开，得到
$$
 \left|\frac1C\sum_c F(c)G(c)\right|^2
 \ll_* H_i^{-1}+
 \frac1{H_i}\sum_{h=1}^{H_i}
 \left|\frac1C\sum_c G(c+hD_i)\overline{G(c)}\right|.
$$
每次选取当前模 $D_i$ 的全部因子作 $F$，其余作为 $G$。在已有标签上用 Jensen 后迭代，$|\mathcal B_\ell|^{2^{k+1}}$ 至多由 $\sum_i H_i^{-1}$ 加上下式在 $d_1,d_2,h_1,\dots,h_k$ 上的平均控制，另乘 $N^{o(1)}$。
$$
 \left|\frac1C\sum_c V_k(c)
  \prod_{p\mid P}\prod_{\epsilon'\in\{0,1\}^k}
    \iota_{\epsilon'}D_p(c+s_{\epsilon'})\right|,
 \qquad s_{\epsilon'}=\sum_i\epsilon'_i h_i D_i.
 \tag{V10}
$$
$V_k(c)$ 是固定个数的平移权之积，支撑长 $O_k(C)$。关于 $c/C$ 的 $j$ 阶导数仍 $\ll_{j,k} T^j$。

### 4.1　终端完成

置
$$
 \mathcal E=(d_1-d_2)\prod_{\epsilon'<\epsilon''}
  (s_{\epsilon'}-s_{\epsilon''}),
$$
其中任选固定全序。若 $p\mid P$ 且 $p\nmid\ell\mathcal E$，可用 (V5)，其余用平凡界。由 CRT，对模 $P$ 的任意完整加性扭曲和，除以 $P$ 后的上界为
$$
\ll_* P^{-1/2}\sqrt{(P,\ell)(P,\mathcal E)}.
$$
对于 $V_k(c)=V_*(c/C)$，有
$$
 \sum_{j\in\mathbb Z}|\widehat V_*(jC/P)|
 \ll (1+TP/C)^{1/2}(1+P/C)^{1/2}.
 \tag{V11}
$$
按权 $(1+|j|C/(PT))^{-1}$ 用 Cauchy，需估计 $V_*$ 与 $T^{-1}V_*'$ 两个 Fourier 变换在格点 $jC/P$ 上的平方和。二者支撑长 $O_k(1)$ 且有界。按周期 $P/C$ 折叠后 Parseval，重叠次数至多 $O_k(1+C/P)$，故平方和均 $\ll_k1+P/C$。这也处理 $P<C$ 的情形。于是 (V10) 至多
$$
 \ll_* \min\left(1,\sqrt{(P,\ell)(P,\mathcal E)}
         \left(P^{-1/2}+\sqrt{T/C}+\frac{\sqrt{PT}}C\right)\right).
 \tag{V12}
$$
按 (V1) 括号 $\ll N^{-g_*+o(1)}$。

### 4.2　碰撞与小公因子

对 $l\mid P$，在上述矩形标签中有
$$
 \Pr(l\mid\mathcal E)
 \ll_* \frac1l+\frac1C+\sum_i H_i^{-1}.
 \tag{V13}
$$
为证此式，将 $l$ 每个素数指定给一个被整除的线性因子，只有 $O_k(1)^{\omega(l)}$ 种指定。指定给 $d_1-d_2$ 的素数给 $d_1$ 关于 $d_2$ 的单类。对其余每个素数，取相应线性因子中最后一个非零系数的位置 $i$。此系数为 $\pm D_i$，模该素数可逆。按 $h_1,\dots,h_k$ 顺序选取，每步只须满足关于前面变量的一条同余。若上述分配的各素数乘积分别是 $l_0,\ldots,l_k$，概率上界为
$$
 \ll_k (1/l_0+1/C)\prod_i(1/l_i+1/H_i).
$$
展开，除第一项 $1/l$ 外各项都有至少一个长度的倒数。这证明 (V13)，也包含某些差精确为零的标签。

在 (V12) 中按 $l=(P,\mathcal E)$ 分类，用 (V13) 估计。对其 $1/l$ 部分使用带平方根项，按 $\sum_{l\mid P}l^{-1/2}\le\tau(P)$ 求和。含长度倒数的项用平凡界 1。故
$$
 |\mathcal B_\ell|^{2^{k+1}}\ll_* \sqrt{(P,\ell)}\,N^{-g_*+o(1)} .
$$
回到 (V7) 须乘 $J^{-1/2}\sqrt{(J,\ell)}W_\ell$。因 $P\mid J$ 且 $1/2+1/2^{k+2}\le1$，两处公因子合计至多 $(J,\ell)$。应用 (V9) 并用 $J\ll N^d Y$，即得非零频率代价
$$
 \ll N^{O(\epsilon)+o(1)-g_*/2^{k+1}}\frac{\sqrt{N^dYT}}B .
$$
对标签求和时，按全数 $(N^d/Y)Y^2$ 放宽未选中模数，正好与三平滑变量稿 §5 的归一化相消。再加 $g>N^\theta$ 的项，开平方，证得 (V2)。


## 5　一个能越过 (T3) 的明确直筛参数区间

记窗口要求为 $H\ge N^{h},\,AN^h\le H^2$，取
$$
 h=.870,\qquad D=.464145,\qquad a_* = .334224,\qquad
 \tau(\mu)=a_*+(\mu-h)/2 .
$$
此处 $D$ 为直筛层，$\tau$ 为 Heath–Brown 分组阈值。只考察原始标记的总指数至多 $.20$ 的行，包括空标记。按[模数分离稿 (3)](ArithmeticSplit.md)假定原约数封闭的稠密取因子性质，未标记素因子指数至多 $1/17$。以下各数用[有理数脚本](../../certificates/pulse/Chen-20261214-PulseDirectTypeIII-check.py)核验。

### 5.1　三变量

$h\le\mu\le1,\ 0\le2\lambda\le\mu-h,\ 2\sigma\le3\tau-\mu$，暂略微小的分包误差。只需高模数 $d\in[h/2-.00001,D]$。置
$$
 l(d)=4(d+\lambda)-2\mu+\sigma,\quad
 u(d)=2\mu-2\sigma-3(d+\lambda),\quad
 \Delta=D-d .
$$
直接代入得到
$$
 \sigma\le .098836,\quad \lambda\le .065,\quad
 l(d)\le .215416-4\Delta,\qquad
 u(d)\ge .214893+3\Delta .
$$
$\mu=1,\lambda=.065,\sigma=.098836,\ d=D$ 时以上四个极值可同时达到。这时单靠 (T3) 并无可选区间。三个相同的平滑指数 $u_i=(1-\sigma)/3=.300388$ 满足 $u_i+\sigma=.399224=\tau(1)$，可向内作微小扰动而保持 $l(d)>u(d)$。

预装所有保留的标记到 $y$ 中。取 $s_{\rm aim}=\max(.20,l(d)+.00003)$，从非标记部分中提取剩余目标指数，得到
$$
s_{\rm aim}\le s\le s_{\rm aim}+\Delta .
$$
因 $s_{\rm aim}<d$，总指数足够。具体可对每个 $q$ 单独选择，不用将 $q_0,y$ 的权分离。于是 $s-l(d)\ge.00003$。若 $u(d)-s>.00003$，直接用 (T3)。

剩下的困难区间有
$$
 u(d)-.00003\le s\le l(d)+.00003+\Delta .
$$
右端从 $\max$ 的第二分支得到，因为第一分支 $.20+\Delta$ 已严格小于左端。由
$l(d)\le 4D-2h+\sigma-4\Delta$
推出 $\sigma\ge.098253$。且
$$
 .190389\le d-s\le .249282 .
$$
$q_0$ 的全部素因子均为未标记因子。先留出一份指数至少 $.02$ 的乘积，按首次达到为止，其指数至多 $.02+1/17$。对剩余因子做三轮。每轮若有单个素因子指数至少 $.044$ 就取它作 $A_i$。否则累积至首次达到 $.044$，若不足则全部取走，后续允许 $A_i=1$。这样每次指数不超过 $.088$，除非耗尽，每次至少取出 $.044$。把最后余下的因子乘到先留出的那份，记为 $P$。于是
$$
 .02\le b\le\max(.02+1/17,\ .249282-3\cdot .044)=.117282 .
$$
取 $\theta=.001,\ k=3$，(V1) 得 $g_*\ge.007112$，$\chi_*\ge .0004445$。因而
$$
 u(d)+2\chi_*-s
 \ \ge\ .214893+.000889-.215416-.00003=.000336 .
$$
原本为空的 (T3) 已能改用 (V3)。所有固定余量足以支付分包及 dyadic 误差。

### 5.2　与其他算术盒的接口

仍用前面的 $\tau(\mu)$。$5\tau<2\mu,\ \mu-2\tau>.2,\ D+\tau<h$ 均有固定余量。长单边的费用沿用直接窗旧估计。双线性令短边有效指数为 $a$、长边为 $b$，此处 $b$ 恢复非共振直筛稿的含义。则 $a+b\ge h,\ a\le b,\ a\ge a_*$，允许 $o(1)$ 扰动。记 $a'=\min(a,h/2)$，用[分离稿 (4)](ArithmeticSplit.md)的阈值 $a'-.00004$ 取 $x,y$。有
$$
 d-a'+.00004\le y\le D-a'+.00004,\qquad
 E_0=x+2y-b\le 2D-h+.00004=.05833 .
$$
这里 $y\ge .00003$，$2y-E_0=b-x\ge.00004$。用 $Y_0$ 素因子的两份副本，在总数中取两份因子，合计指数至少 $\max(0,E_0)+.00001$。若有单个达标就取它，否则累积到首次达到。每份内部同一素因子最多用一次，故可分别附在两份 $Y_0$ 上。总指数 $t$ 至多 $\max(1/17,2(.05833+.00001))=.11668$。在平方前先按两份选取指数同时分层，$E_0$ 的阈值用整盒代表值并留余量。如此不同 $Y_0$ 交叉配对时两份指数的和仍达标，选择无需依赖释放的模数 $c$。

[非共振直筛稿 (D1)](Detuned.md)中的左侧不随 $t$ 增大而减少。令 $\mathcal Q=2y+t$，则
$$
 \mathcal Q\le 2(D-a_*+.00004)+.11668=.376602,\qquad
 \mathcal Q-(b-a)\le2D-h+.00008+.11668.
$$
后一式分别用 $a\le h/2$ 时 $a+b\ge h$ 与 $a\ge h/2$ 时 $b\ge a$。将两项上界代入，(D1) 的费用指数至多 $-.000048$，并且 $2E_0<b$。因此该例不靠假设所有双线性盒均可取连续的任意大小因子。

这里的尺度提升只针对这些小标记行。若把超过 $.20$ 的标记任意留在 $q_0$，其单个素因子可能已经大过所有 $A_i$ 的允许上界，§5.1 的三轮构造便不能直接使用。还需根据标记格与可实际取得的因子分别定层。
