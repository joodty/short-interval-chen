# 薄删事件上的真筛权矩和必要删量

2026 年 12 月 15 日。独立解析推导，待复核。沿用 [thin](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md)、[spacing](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 和 [projection](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的记号。[有限复算](rough_check.py) 只检验组合恒等式和常数。第 3 节用经典素数定理带余项，第 5 节的选择另用 thin、spacing 的平均结果。未作 Lean 核验。

## 1. 结论与量词

令 $X\le N\le 2X$ 为偶数，$Z=\log X$，$H_2=\log Z$，$Y=X^{1/H_2^2}$。考虑 [projection 第 1 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的原单标记场，近端 $(\delta,\ell)=(.4945,.40849)$ 或远端 $(.498,.37124)$，$D=\lfloor N^\delta\rfloor,\ L=\lfloor N^\ell\rfloor$。实际窗口 $I$ 的长度 $W\gg X^{.817}$，素数 $p\in I$ 满足 $p\gg X^{.817},\ N/4\le N-p<N$。写
$$
 J(t)=1_{(t,\prod_{2<q<Y}q)=1},\qquad
 B_N=\mathfrak S(N)W/\log N .
$$
这里和下文的素数乘积只遍历素数。令 $c_d$ 为原筛系数，$K_v(t)=\prod_{q\mid v}(1_{q\mid t}-1/q)$，
$$
 A_v=\sum_{v\mid d} c_d v/d,\qquad
 F_N(p)=\sum_{L<v\le D} A_v K_v(N-p).
$$

**逐个目标。** 对每个固定正整数 $a$，有常数 $C_a$ 使得
$$
 \boxed{\quad
 \sum_{p\in I}(\log p) J(N-p)|F_N(p)|^a
 \ll_a B_N H_2^{C_a}.
 \quad}                                                         \tag{1}
$$
对 $p$ 求和均限素数。若只在 $J(N-p)=1$ 内删去素数，删去部分的场和绝对值至少为 $c B_N$，$c>0$ 固定，那么取 $a=2$ 用 Cauchy 得
$$
 \sum_{\rm 删去}\log p\gg_c B_N/H_2^{C_2}
       \gg_{\epsilon,c} W/Z^{1+\epsilon}\qquad(\epsilon>0).        \tag{2}
$$
若只知道删后总和很负，删前也可能已经很负，不能省略关于改变量的前提。第 5 节说明在 thin 的每个候选好窗中都能选到很多删前场很小的目标。

这里 (1) 不用素数的低模分布。另若假定 [projection (1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的低模分布，则逐个目标有
$$
 \sum_{p\in I}(\log p)J(N-p)
     =(2e^{-\gamma_{\rm E}}+o(1)) B_N H_2^2 .                       \tag{3}
$$
事实上取不超过 $.00003 H_2^2$ 的最大偶数和它前一阶作容斥上、下界。删去 $q\mid N$ 的筛条件，因 $p>Y$。所有展开模数都小于 $L$，模型中命中率 $1/(q-1)$，两界之差至多 $W(O(H_2)/\lfloor .00003 H_2^2\rfloor)^{\lfloor .00003 H_2^2\rfloor-1}$。用 Mertens 公式即得 (3)，其中 $\prod_{q\mid N,q\ge Y}(1+O(1/q))=1+o(1)$。

## 2. 截断低分母后出现的系数

对奇数 $1\le t\le 2X$ 且 $J(t)=1$，将原 $d$ 唯一写成 $rb$，其中 $r$ 的素因子均 $\ge Y$，$b$ 的素因子均 $<Y$。不含标记者的基筛限及标记行内的截点都大于 $Y$，因为标记指数至多 $.346$，且 $\delta-.346$ 留有固定正量。令 $\mathcal Q=\{2<q<Y:q\nmid N\}$，$E=\lfloor D/r\rfloor+1$。原前缀检验给
$$
 c_{rb}=c_r\lambda_E(b),\qquad
 \lambda_E(b)=\mu(b)1_{\rm 通过},
$$
其中 $b$ 只用 $\mathcal Q$ 的不同素数。前缀按素数降序，检查奇数位置或偶数位置，由 $r$ 的因子数奇偶决定。受检前缀的乘积乘末项平方须严格小于 $E$。对**每个**前缀另检查总积 $<E$，等价于保留原来的 $rb\le D$。特别地，空积通过。若 $c_r=0$，追加小素数也不能修复原支撑。

对实数 $1\le A\le 2X$ 定义
$$
 C(E,A)=\sum_b\frac{\lambda_E(b)}b
                   \sum_{\substack{k\mid b\\k\le A}}\mu(k).
$$
下一节证明一致界
$$
                         |C(E,A)|\ll H_2^{C}                         \tag{4}
$$
对 $2\le E\le 2X$ 及两种奇偶均成立。把低层 $v\le L$ 写成 $v=uk,\ u\mid r,\ k\mid b$，有 $k K_k(t)=\mu(k)$，所以低层精确等于
$$
 \sum_{r} c_r\sum_{\substack{u\mid r\\u\le L}}
              \frac ur K_u(t) C(\lfloor D/r\rfloor+1,L/u).          \tag{5}
$$
全层之和为 $\sum_{d\mid t}c_d$，模长不超过 $\tau(t)$。又 $u|K_u(t)|\le(u,t)$，故 (5) 除去 (4) 的因子后，绝对和至多
$$
 \sum_{\substack{r\le D\ {\rm sf}\\P^-(r)\ge Y}}\frac1r
                \sum_{u\mid r}(u,t)
 \le \prod_{\substack{Y\le q\le D\\q\nmid t}}(1+2/q)
      \prod_{\substack{Y\le q\le D\\q\mid t}}(2+1/q)
 \ll H_2^4\tau(t).
$$
因此在 $J(N-p)=1$ 时，
$$
                       |F_N(p)|\ll H_2^{C+4}\tau(N-p).              \tag{6}
$$

## 3. 首个失败前缀与两颗相邻素数

本节给出 (4) 的证明，可取 $C=12$。频率记为 $\xi$。先证
$$
 T_E(\xi)=\sum_{b\ {\rm 通过}}\prod_{q\mid b}\frac{q^{i\xi}-1}{q},
 \qquad
 \sup_{|\xi|\le Z^{10}}|T_E(\xi)|\ll H_2^{O(1)}.                   \tag{7}
$$
不加任何前缀限制时总和为乘积，模长至多 $1$，因每个因子为 $1-1/q+q^{i\xi}/q$。不通过的项按最早失败的前缀 $f$ 归类，记 $p_*=P^-(f)$。其余更小的素数不再受限，故每个前缀附带因子
$$
 T_{<p_*}=\prod_{\substack{q\in\mathcal Q\\q<p_*}}
              (1-1/q+q^{i\xi}/q),\qquad |T_{<p_*}|\le1 .
$$
关键是
$$
                         E/p_*^2\le f<Ep_* .                        \tag{8}
$$
左边来自首次失败，右边来自上一个前缀总积的检验，包括前缀长度为一的情形。

### 3.1 分档和单色项

$\xi=0$ 时直接成立。其余取 $v_0=H_2^5\max(1,1/|\xi|)$，以下各尺度指**自然对数**。$\log q<v_0$ 的项不拆，绝对费用至多
$$
 \prod_{\log q<v_0}\left(1+\frac{\min(2,|\xi|\log q)}q\right)
                   \ll H_2^{O(1)}.                                \tag{9}
$$
这是先对 $\log q\le1/|\xi|$ 用 $\sum_{q\le y}(\log q)/q\ll\log y$，余段用 Mertens。若 $1/|\xi|<1$ 从常数起算。即使 $v_0>\log Y$ 仍成立。

对 $\log q\ge v_0$ 的前缀素数，把分子分别取 $q^{i\xi}$ 或 $-1$，称为两种颜色。以 $v_0,2v_0,4v_0,\ldots$ 分档，取 $u$ 满足 $u\le\max(v_0,\log p_*)<2u$。各档数均为 $O(H_2)$。会反复用到
$$
 \sum_{\substack{|\log n-a|\le C' w\\ P^-(n)\ge e^w}}\frac1n
                  \ll_{C'}1\qquad(w\ge 2).                         \tag{10}
$$
其中允许 $n=1$。给每个 $n$ 乘上全部 $1\le j<e^w$，所有积两两不同，比较扩大区间的调和和即可。

若大素数部分只用一种颜色，固定小素数部分后，由 (8) 大素数部分的对数位于长 $O(u)$ 的区间，且每颗的对数至少为 $u$。用 (10)、(9) 即可。没有大素数的项直接用 (9)。

### 3.2 混色项

从大到小看大素数的颜色，取**第一次换色的相邻两颗** $Q_1>Q_2$，记
$$
 x=\log Q_1\in[w,2w),\qquad y=\log Q_2\in[v,2v),\qquad w\ge v\ge u .
$$
严格固定这两颗之前、之后的前缀因子及其颜色。之前的全部同色，与 $Q_1$ 相同。之后的允许任意颜色。若 $Q_2$ 是末位失败者，则 $p_*=Q_2$ 随之变化，$u=v$，不把它再固定一次。除两颗本身以外的素数倒数暂不计，下面证明两颗合计的模长是
$$
                  \ll \frac{u}{w v|\xi|}+O_A(Z^{-A})               \tag{11}
$$
对任意固定 $A>0$ 成立。只在有大素数时用此式，故 $v_0\le\log Y$。

两颗须按实际大小和格段范围排序，并执行原始每一条前缀比较，末位要求失败。用受检位置的较强比较即可，故区域是线性半平面的交。若固定其余因子不满足次序或先前某条检验，可直接置零。由 (8)，$x+y$ 落在长 $O(u)$ 的区间。被积相位为 $e^{i\xi x}$ 或 $e^{i\xi y}$，恰有一个振荡因子。自由尾 $T_{<p_*}$ 在 $p_*=Q_2$ 时关于 $y$ 的总变差至多 $\sum_{v\le\log q\le 2v}2/q=O(1)$，否则是常数。

使用经典素数定理 $\pi(t)=\operatorname{li}(t)+O(t\exp(-c\sqrt{\log t}))$，这里仅需模一。对 $\log q\in[a,2a]$ 的每个子区间，倒数素数测度与 $dz/z$ 的差是 $O(\exp(-c'\sqrt a))$，由分部求和得到。删去 $q\mid N$ 至多再付 $O(Z e^{-a})$。对 $x,y$ 依次换测度，各次另一坐标固定时是单区间，振荡及尾乘积的总变差加上上确界为 $O(1+|\xi|Z)$，另一坐标总质量有界。因 $v_0\ge H_2^5$ 且 $|\xi|\le Z^{10}$，总误差为 $O_A(Z^{-A})$，对开闭端点均一致。

换成 $dx\,dy/(xy)$ 后固定 $x+y$，横截仍是区间。沿该截面相位导数为 $\pm\xi$，$T_{<p_*}/(xy)$ 的总变差加上上确界为 $O(1/(wv))$。一次分部积分，再付 $x+y$ 的宽度 $O(u)$，得到 (11)。这里先合计两颗，不能先对其中一颗逐值取绝对值。

现恢复其他因子。固定后段后，前段的积只含对数至少 $w$ 的素数，且由 (8) 及 $x+y=O(w)$，其对数在长度 $O(w)$ 的区间内，(10) 令这部分只付常数。后段大素数的对数全在 $[u,2v]$，故两色的绝对总费用为
$$
                  \prod_{u\le\log q\le2v}(1+2/q)\ll (v/u)^2 .
$$
余下小素数用 (9)。相乘时
$$
                    (v/u)^2\frac{u}{wv|\xi|}
                     =\frac{v}{w u|\xi|}\le H_2^{-5}.
$$
误差项中的 $(v/u)^2\ll Z^2$ 也可吸收。各档和两种首色只付 $O(H_2^3)$。明确地，(9) 的后段对数尺度之比至多 $O(H_2^5)$，故该式上界为 $O(H_2^{10})$。混色项由此至多 $O(H_2^{10+3-5})$，单色项只按 $u$ 分档，至多 $O(H_2^{11})$。这就证明了 (7)，其中总幂可取 $11$。

### 3.3 从频率和恢复硬截断

令 $A'=\lfloor A\rfloor+1/2$，$T=Z^{10}$。对 $x=\log(A'/k)\ne0$ 用
$$
 1_{x>0}=\tfrac12+\frac1\pi\int_0^T\frac{\sin(\xi x)}{\xi}\,d\xi
                   +O(\min(1,(T|x|)^{-1})).
$$
$\sum_{b\le E}\tau(b)/b\ll Z^2$，故 $|x|\ge Z^{-4}$ 的截断误差可略。若 $|x|<Z^{-4}$ 则 $A'\gg Z^4$，因半整数与整数至少相距 $1/2$。这些 $k$ 的倒数和为 $O(Z^{-4})$，再乘余因子 $b/k$ 的调和费用 $O(Z)$ 仍可略。对 $0\le\xi\le Z^{-6}$ 用 $|\sin(\xi x)|\ll\xi Z$。余下频率注意
$$
 \sum_b \frac{\lambda_E(b)}b\sum_{k\mid b}\mu(k) k^{i\xi}=T_E(\xi).
$$
由 (7) 和 $\int_{Z^{-6}}^{Z^{10}}d\xi/\xi=O(H_2)$ 得 (4)。特别是并未假设 $A$ 或 $E/A$ 留出幂宽余量。

## 4. 在薄事件上估计约数矩

对 $t=N-p$ 且 $J(t)=1$，把 $t$ 的素因子按重数列出。大于 $X^{.1}$ 的至多十颗。其余依次相乘，每次到达 $X^{.1}$ 收一块，末块可不足该值。每块不超过 $X^{.2}$，至多十一块。用约数函数的次乘性，取约数个数最大的块（无块时取 1）即得
$$
  \tau(t)^a\ll_a\sum_{\substack{d\mid t,\ d\le X^{.2}\\ P^-(d)\ge Y}}
                            \tau(d)^{11a}.
$$
对每个这样的 $d$，用 $J(m)J(N-m)$ 主控 $m$ 为素数且 $J(N-m)=1$ 的指示，并保留 $m\equiv N\bmod d$。按 [thin 第 4 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 至不超过 $.00003 H_2^2$ 的最大偶阶做上容斥。因 $d$ 与所有小素数互素，每个余类组合在进程中只付一次取整费用。写 $\nu_q=\#\{0,N\bmod q\}$，$U=X^{.00003}$。筛后整数数目至多
$$
 \frac Wd\left(\prod_{2<q<Y}(1-\nu_q/q)+O_A(Z^{-A})\right)
                +O(U\log U)
 \ll \frac Wd\frac{\mathfrak S(N)H_2^4}{Z^2}+O(U\log U).
$$
这里容斥阶末项估计同 (3)，组合数至多 $\sum_{j\le U}\tau(j)$。又
$$
 \sum_{\substack{d\le X^{.2}\\P^-(d)\ge Y}}
               \frac{\tau(d)^{11a}}d
 \le \prod_{Y\le q\le X^{.2}}
       \left(1+\frac{2^{11a}}q+O_a(q^{-2})\right)
 \ll_a H_2^{O_a(1)} .
$$
取整余项合计至多 $X^{.20003+o(1)}$。乘素数权上界 $O(Z)$ 及 (6) 中的固定次 $H_2$ 幂，证得 (1)。

**二阶可以取 $C_2=42$。** 令 $\tau_j$ 计有序 $j$ 因子分解。在素数幂上比较即得 $\tau^2\le\tau_4$。把每个四元组中最大的一项拿走，剩余积至多 $(2X)^{3/4}$，故
$$
 \tau(t)^2\le4\sum_{\substack{d\mid t\\d\le(2X)^{3/4}}}\tau_3(d).
$$
仍有 $.75+.00003<.817$，取整余项足够小。粗糙的 $d$ 上，$\sum \tau_3(d)/d$ 至多 $\prod_{Y\le q\le(2X)^{3/4}}(1-1/q)^{-3}\ll H_2^6$。第 3 节取 $C=12$，代回 (6) 后，二阶的总幂为 $2(12+4)+4+6=42$。

## 5. 对原薄删构造的含义

只在本节取 [spacing 第 1、6 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的远端窗口、$H=\lceil(2X)^{.87125}\rceil$、$\theta(I)\ge .995 W$。对每个偶目标定义
$$
 S_N=\sum_{p\in I}(\log p)F_N(p),\qquad
 D_N^+=\sum_{p\in I}(\log p)J(N-p)\max(F_N(p),0).
$$
薄删规则删除 $J=1$ 且 $F_N(p)\ge0$ 的素数。由 [thin 第 3 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的逐素数平均以及 [spacing 第 7 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的原场平均，
$$
 \mathbb A D_N^+\ \ge\
 \mathbb A\sum_{p\in I}(\log p)J(N-p)(1-w(N-p))F_N(p)
 \ >\ .00966 W/Z
$$
最终成立，因 $.995\times .00972=.0096714$。这里 $\mathbb A$ 是全部偶目标平均，且 $\mathbb A B_N=(1+o(1))W/Z$。又由 (1) 及 $\mathfrak S(N)\ll H_2$，每个 $D_N^+\ll (W/Z)H_2^{O(1)}$。所以至少 $\gg X/H_2^{O(1)}$ 个目标满足 $D_N^+>.00963 B_N$。

还可同时要求 $|S_N|\le W/Z^2$。为说明这一点，固定同一个窗口，用 [SoloDirect 第 3 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md) 的加法大筛步骤，只取高核。若有 $M$ 个目标违反要求，乘相位令各和同向，按 $v\asymp V$ 取共同的一个二进档。因 $|A_v|\ll Z$，加法大筛和目标侧 Ramanujan 和给
$$
 (MW/Z^3)^2\ll Z^{O(1)}(V^2+W)W\left(M+\frac{M^2X^{o(1)}}{V}\right).
$$
具体地，用 $K_v(t)=v^{-1}\sum_{a\bmod v}^*e(at/v)$，对 $(v,a)$ 用 Cauchy。素数列的平方和至多 $O(WZ^2)$，频率间距 $\gg V^{-2}$。目标侧对角用 $\sum_{v\asymp V}\varphi(v)/v^2\ll1$，非对角用 $\sum_{v\asymp V}|K_v(N-N')|/v\ll X^{o(1)}/V$。由于 $X^{.37124}\ll V\ll X^{.498}$，二次项可吸收，得 $M\ll X^{.12475}Z^{O(1)}$。这里不需额外低模输入。

因此在每个好窗可选 $\gg X/H_2^{O(1)}$ 个目标，同时有 $S_N-D_N^+<-.0096 B_N$ 和 (2)。各窗最终各选一个不同目标仍可行。其删量下界为 $B_N/H_2^{O(1)}$，上界由第 4 节用 $d=1$ 即为 $O(B_N H_2^4)$。这在对数幂上确定了这个构造所需的删量，但没有证明所有可能的删量均 $\gg B_N$，也没有控制真实素数场在孤立目标上的符号。

## 6. 只在薄事件上改权时的一阶和二阶检验

沿用 [fullmom 第 1 节](fullmom.md) 的观察量，允许在 $J(N-p)=1$ 时以任意 $a_p\ge0$ 代替倍数 $1$，其余素数仍取 $a_p=1$。在这个见证窗内记
$$
 T_N(a)=\sum_{p\in I}(\log p)a_p F_N(p),\qquad
 V=\sum_{p\in I}(\log p)(a_p-1)^2.
$$
不需 $a_p\le1$，也不需 $a_p$ 与 $N$ 独立。由 (1) 的 $a=2$ 情形与 Cauchy，
$$
               |T_N(a)-S_N|^2\ll V B_N H_2^{C_2}.                 \tag{12}
$$
固定 $\epsilon>0$。设
$$
 \sum_{p\in I}(\log p)a_p\ge W-W/Z^{1+\epsilon},\qquad
 \sum_{p\in I}(\log p)a_p^2\le W+W/Z^{1+\epsilon}.                 \tag{13}
$$
使用真实素数的模一估计 $\theta(I)=W+o(W/Z^{1+\epsilon})$，见 [SoloDirect 第 3 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md) 的短区间输入，此处下端 $\gg W$ 且至多 $O(X)$，$W\gg X^{.817}$。于是 $V\le(3+o(1))W/Z^{1+\epsilon}$。因 $\mathfrak S(N)\gg1$，(12) 给
$$
                |T_N(a)-S_N|\ll B_N H_2^{C_2/2} Z^{-\epsilon/2}
                                     =o(B_N).
$$
不能在这个推论中令 $\epsilon=0$。

反之，若场变化至少 $c B_N$ 且仍满足 (13) 的第一式，则
$$
 \sum_{p\in I}(\log p)a_p^2-W
 =V+2\left(\sum_{p\in I}(\log p)a_p-W\right)-(\theta(I)-W)
 \gg_c B_N/H_2^{C_2}.
$$
尤其 [repair (2)、(3)、(5)](repair.md) 的共同改权在每个见证窗都具备上述条件。其模一差额可省任意对数，改动都发生在该目标的 $J=1$ 层，且原场为 $o(B_N)$。所以这些见证窗全都违反 (13) 的第二式，即使取任意小的固定正 $\epsilon$。该结论只检验相对于真权的变化，仍不单独排除 $S_N$ 自身的负偏差。
