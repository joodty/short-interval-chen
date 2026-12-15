# 对只改权的升级模型，额外检验一条平方和

2026 年 12 月 15 日 · joodty 与 GPT · 纸面估计，待独立复核

[单向版本与系数估计](mass.md) · [完整周期协方差](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/variance.md) · [数值复算](fullmom_check.py)

## 1. 两条可观察的不等式

沿用 [mass](mass.md) 的窗口和 $T_N(a)$，这里允许 $a_p$ 大于 1，输入仍然只给素数赋权。检验
$$
 \sum_{p\in I}(\log p) a_p\ge W-W/Z^4,\qquad
 \sum_{p\in I}(\log p) a_p^2\le W+W/Z^4.                            \tag{1}
$$
后者也可以直接从给定权 $u(m)$ 算 $\sum_{m\in I}u(m)^2/\log m$，不需要知道被删的素数。真实素数的两式由 [Timofeev 短区间估计的模 1 情形](https://arxiv.org/pdf/1405.6592#page=1) 立即成立。两个误差均按理论主项 $W$ 计。

令 $V=\sum_{p\in I}(\log p)(a_p-1)^2$。由 (1) 并用真实素数总量式，$V\le(3+o(1))W/Z^4$。本稿的核心估计是对每个偶目标都有
$$
                     \sum_{p\in I}(\log p)|F_N(p)|^2\ll WZ .        \tag{2}
$$
从而 $|T_N(a)-T_N|\ll\sqrt{V WZ}$。在 [mass (4)](mass.md) 的良好基线上，(1) 能同时挡住两种方向的偏差，充分大时 $|T_N(a)|\le .0002B_N$。反过来，如果基线在 $.0001B_N$ 内，某种权使信号低于 $-.0096B_N$，则 $V\gg W/Z^3$。此时若它的总量精确到 $O(W/Z^4)$，第二个观测值一定超过 $W$ 至少常数倍的 $W/Z^3$。对 $0/1$ 权，二式中两个观测值相同。

这些仍是**相对真权**的稳定性结论。它们不能排除 $T_N$ 自身很负。若只要求建立定性分辨，可直接沿用 mass 第 3 节的 $O(WZ^8)$ 代替 (2)，同时把 (1) 的 $Z^4$ 改成 $Z^{11}$。下文给更强的定量版本，避免在第二层截断处分开计算两种符号。

## 2. 同一个目标的短窗协方差，加入一个小模数

采用 [variance 第 1 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/variance.md) 的记号，$D_\alpha(n)=\sum_{a\mid n}\alpha_a$，两列支撑 $a,b\ll X^{.498}$，系数一致为 $X^{o(1)}$。令 $n=N-m$，$n$ 的实区间 $I'$ 位于 $[cX,CX]$ 内，长 $W\gg X^{.817}$。对 $1\le q\le X^{10^{-40}}$，任意整数 $r$，有
$$
 \sum_{\substack{n\in I'\\n\equiv r\bmod q}}D_\alpha(n)\overline{D_\beta(n)}
 = W\sum_{a,b}\alpha_a\overline{\beta_b}
       \frac{1_{(q,[a,b])\mid r}}{[q,a,b]}+O(W X^{-10^{-37}}).        \tag{3}
$$
中括号是最小公倍数。幂节省取极小常数，只用于保证可对模数求和。

沿用 variance 的光滑化及先按 $g=(a,b)$ 分再作 Möbius 反演的次序。主项的相容条件正是 $[a,b]\ell\equiv r\bmod q$ 有解。换成 $a=gdi,\ b=gdj$ 后，原公式中的离散减连续算子改为
$$
 \sum_{\substack{\ell\ge1\\Q\ell\equiv r\bmod q}}\psi(Q\ell)
  -\frac{1_{(Q,q)\mid r}(Q,q)}q\int_0^\infty\psi(Qv)\,dv,
 \qquad Q=gd^2ij .
$$
不相容时为零。相容时是一个等差数列减其密度积分，平凡误差仍为 $O(1)$，由总变差有界。故 $i\asymp A,j\asymp B$ 中有一列短于 $X^{.19}$ 的费用仍至多 $X^{.688+o(1)}$。

在其余部分先按 $i,j\bmod q$ 分，至多 $q^2$ 组。固定组中 $\ell$ 的条件只是一条固定的同余类 $\ell\equiv c'\bmod e$，其中 $e=q/(q,Q)$。自由长度 $L_0=X/(gd^2 AB)\gg X^{.004}$。将 [variance §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/variance.md) 的离散列写成 $\ell=e(k+\theta)$，$\theta\in[0,1)$，并对连续积分作相同代换。除去单位因子 $e^{it}$（此处表示整数 $e$ 的虚幂）后，列长 $L_1=L_0/e\ge X^{.0039}$。光滑函数 $V_0$ 同该稿，需估
$$
 \sum_{k+\theta>0}V_0((k+\theta)/L_1)(k+\theta)^{it}
       -\int_0^\infty V_0(v/L_1)v^{it}\,dv .
$$
对 $|t|\le X^{.184}$，上界仍是 $O(L_1 X^{-\delta_0})$，$\delta_0=10^{-6}2^{-96}$。这是因为小频比较只用单位间距和变差，平移不改变误差。较大频率时令 $m$ 为满足 $|t|L_1^{-m/2}\le L_1^{3/2}$ 的最小非负整数，有 $m\le96$。在整数 $k$ 上每次差分步长取至 $L_1^{1/2}$，舍去至多 $L_1^{.499}$ 的小步长。差分相位的二阶导数仍是同号导数在长方体上的积分，所有点同时平移 $\theta$，其绝对值与 $U_t/L_1^2$ 同阶，$X^{.001}\le U_t\le L_1^{3/2}$。二阶导数检验和至多 96 次开方的损失与该稿 (4)–(5) 完全相同。

最后 [variance (6)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/variance.md) 的两个 Dirichlet 多项式只多了各自的剩余类指示，二次均值上界不变，高频尾亦不变。对 $g,d$ 及二进档求和，费用
$$
          \ll W q^2 X^{-\delta_0+o(1)}
                   +W X^{-.0001+o(1)}+X^{.688+o(1)}
          \ll W X^{-10^{-37}}.
$$
由此得 (3)。这里不把固定幂节省当作数值上可观的误差。

## 3. 迁移完整平方和

取 [mass §5](mass.md) 的平方上筛 $U(m)$，只把其中的 $R$ 改成 $X^{10^{-42}}$。展开 $U$ 的两层约数 $a_1,a_2\le R$，对每对使用 (3)，令 $q=[a_1,a_2]$，$r=N$。$F_N(m)$ 本身是对 $N-m$ 的约数和，每个展开系数绝对值 $\ll Z^2$。故
$$
 \sum_{m\in I} U(m)|F_N(m)|^2
       = W\mathbb E U(m)|F_N(m)|^2
          +O(W R^2 X^{-10^{-37}}).
$$
期望是各奇素数处独立均匀取剩余类的完整周期均值。$R^2\le X^{10^{-40}}$，误差省固定幂。与 mass §5 的 (10) 相比，不再需要 $R^2D^2<W$。因此同一条件上筛、局部 Gram 矩阵和 [mass (8)](mass.md) 适用于全部 $L<v\le D$，期望 $\ll Z/\log R\ll1$。在窗口内每一颗素数均大于 $R$，所以 (2) 成立。

若窗口位置改为近端且 $N-m\asymp X$、$W\gg X^{.817}$，此处的 (2) 仍适用。若 $I$ 可能包含 $p\le R$，先以 $|F_N(p)|\ll Z^2\tau(N-p)$ 单独处理这些素数，费用 $R X^{o(1)}=o(W)$，只对 $p>R$ 使用 $U(p)=1$。与 (1) 的短区间素数输入结合时，应另查实际位置与长度的条件。本篇没有使用 Kuznetsov 公式或双目标谱矩。它的分析依赖同目标自由列的短窗消去以及实际 Rosser 系数的均方估计。
