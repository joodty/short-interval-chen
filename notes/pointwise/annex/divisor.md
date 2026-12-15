# 在同一个父余类中检查粗余数删点

2026 年 12 月 15 日。沿用 [thin](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的远端不交窗口和 [spacing](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的原单标记系数。这里给出逐窗口比较，选出合适目标的步骤见 [mass 第 2 节](mass.md)。只检验删点造成的额外损失，不预设真实素数信号小。[有限检验程序](divisor_check.py) 复算整数恒等式、常数和小型余类检验，未证明渐近输入。

## 1. 两个可观察的偏差

用 $X\le N\le 2X$ 偶，$Z=\log X,\ Z_2=\log Z,\ Y=X^{1/Z_2^2}$，$D=\lfloor N^{.498}\rfloor,\ L=\lfloor N^{.37124}\rfloor$。取 $p\in I$ 的素数，$p\asymp X$，$t=N-p$ 为正奇数，$W=|I|\asymp X^{.87125}$，$B=\mathfrak S(N)W/\log N$。写
$$
 u_0(p)=\log p,\qquad u(p)=u_0(p)-\Delta(p),\qquad
 0\le\Delta(p)\le u_0(p),\qquad \Delta(p)>0\ \Longrightarrow\ P^-(t)\ge Y .
$$
$P^-(1)=+\infty$。允许分数删点或全删。令 $T(u)=\sum_{p\in I}u(p)F_N(p)$。以下测试使用父模数和乘上一颗小素数后的子模数。

取 $\mathcal Q=\{Z^2<q\le Z^3:q\ \text{素},\ q\nmid N\}$，$H_Q=\sum_{q\in\mathcal Q}1/(q-1)$。由 Mertens 及 $N$ 的素因子个数上界，$H_Q=\log(3/2)+o(1)$，且 $Z^3<Y$。对 $(b,q)=1,\ (a,b)=1$，置
$$
 C_{b,a}(u)=\frac1{H_Q}\sum_{q\in\mathcal Q}
   \left(\frac1{q-1}\sum_{p\equiv a\bmod b}u(p)
          -\sum_{\substack{p\equiv a\bmod b\\p\equiv N\bmod q}}u(p)\right).
                                                               \tag{1}
$$
所有素数和都限制在 $I$。每个括号只比较父类内部的分布。其系数在模 $q$ 的可逆剩余类上和为零，等于
$$
  -\frac1{q-1}\sum_{\substack{\chi\bmod q\\\chi\ne\chi_0}}
       \overline{\chi(N)}\sum_{p\equiv a\bmod b}\chi(p)u(p).
$$
这两式中的 $q$ 都小于窗口素数。因所有被删点都避开子类，
$$
                    C_{b,a}(\Delta)=\sum_{p\equiv a\bmod b}\Delta(p). \tag{2}
$$

对 $M\ge1$ 记 $\mathcal D(M)$ 为 $1<d\le M,\ P^-(d)\ge Y$ 的平方自由数，且 $(d,N)=1$。对 $a=1,2$ 设
$$
 C_a(u;M,c)=2C_{3,a}(u)+
             \sum_{d\in\mathcal D(M)} c^{\omega(d)} C_{d,N}(u),
 \qquad \mathcal E(u;M,c)=\max_{a=1,2}|C_a(u;M,c)|.
$$
只需两个带符号的和，无须给每个模数单独取绝对值。父模数都大于一。两个根类检验负责没有命中任何 $d$ 的情形，二者在删点上取平均确会读出总缺量。其余父类还对 $N-p$ 每个合格的非平凡约数单独计数，因此只知道总量不足以计算这个测试。

令 $\mathcal E_*(M,c)=\mathcal E(u_0;M,c)+\mathcal E(u;M,c)$。对充分大的 $X$，
$$
 \boxed{\quad T(u_0)-T(u)\ \le\ .0291 Z^2\,\mathcal E_*(L/Z^3,1).\quad}    \tag{3}
$$
另一项只用模数 $\le X^{.1}$，有
$$
 \boxed{\quad T(u_0)-T(u)\ \le\ 29.8 Z^2\,\mathcal E_*((2X)^{1/11},2047).\quad} \tag{4}
$$
两式可各自使用。若把 $\mathcal E_*$ 换为 $\mathcal E(\Delta;M,c)$ 仍成立。第 4 节说明真输入的对比和为何足够小。第 5 节给出不使用高模数素数分布的另一个小模数版本。

## 2. 先合并全筛，再用截断的 Möbius 和

以下 $c_n$ 是原筛系数，与测试参数 $c$ 无关。写
$$
 G(t)=\sum_{n\mid t}c_n,\qquad A_v=\sum_{v\mid n}c_n\,v/n,\qquad
 K_v(t)=\sum_{d\mid v}\frac{\mu(v/d)}{v/d}1_{d\mid t}.
$$
由原单标记筛的定义，$G$ 在无标记行是下筛，在每个命中的标记行另减去对应上筛的一半。因此
$$
                               G(t)\le 1.                           \tag{5}
$$
为核实符号，在每一行对命中的允许小素数组成的集合展开完整容斥。失去的项按首个失败的降序前缀分组。每组的和为前缀的 Möbius 符号乘以余下更小命中素数的完整容斥，后一项只能取 $0,1$。下筛在偶位置失败，失去非负项。上筛在奇位置失败，失去非正项。通过全部前缀的积不超本行级别，末位未受检用上一位置和降序，单颗未受检用基筛限。故没有其他截断项。标记行的截点按原定义单独取，不要求和无标记行相同。

由 $1_{n\mid t}=\sum_{v\mid n}(v/n)K_v(t)$，低层为
$$
 \begin{aligned}
 Q(t)&=G(t)-F_N(N-t)
     =\sum_{v\le L} A_v K_v(t)=\sum_{\substack{d\le L\\d\mid t}} B_d,\\
 B_d&=\sum_{j\le D/d}\frac{c_{dj}}j
                \sum_{\substack{b\mid j\\ b\le L/d}}\mu(b).          \tag{6}
 \end{aligned}
$$
支撑均为与 $N$ 互素的奇平方自由数，$|c_n|\le1$。写 $j=bi$，$i,b$ 都是奇数。对 $1\le d\le L$，奇数调和和与分部求和给
$$
 \begin{aligned}
 |B_d|
 &\le\sum_{\substack{b\le L/d\\2\nmid b}}\frac1b
       \sum_{\substack{i\le D/(bd)\\2\nmid i}}\frac1i\\
 &\le\frac14\left(\log(D/d)\log(L/d)-\tfrac12\log^2(L/d)\right)+O(Z)\\
 &\le (.0289919878+o(1))Z^2.                                      \tag{7}
 \end{aligned}
$$
最大值取 $d=1$，常数为 $(.498\cdot .37124-.37124^2/2)/4$。若 $L/Z^3<d\le L$，第一行另给 $|B_d|\ll ZZ_2$。这是为子模数留出空间时用到的较小上界。

## 3. 只在删点上做约数比较

所有约数只取与 $N$ 互素的部分，不需要 $(t,N)=1$。设 $t'$ 为 $t$ 中所有不整除 $N$ 的不同素因子的积。在删点上 $t'\le 2X,\ \omega(t')\le(1+o(1))Z_2^2$。记
$$
 R_{M,c}(t)=\sum_{d\mid t',\ d\le M} c^{\omega(d)} .
$$
用 (2) 对两个 $a$ 取平均，因窗口素数大于 $3$，
$$
 \sum_{p\in I}\Delta(p)R_{M,c}(N-p)
   =\tfrac12(C_1(\Delta;M,c)+C_2(\Delta;M,c))
   \le\mathcal E_*(M,c).                                          \tag{8}
$$

取 $M=L/Z^3$。任一 $d\mid t'$ 且 $M<d\le L$，除去其最大素因子后落到 $M$ 以下，因为该素因子至少为 $Y>Z^3$。给定所得约数，有至多 $\omega(t')$ 个原像。因此这段的全部 $|B_d|$ 合计为
$O(ZZ_2^3)R_{M,1}(t)=o(Z^2)R_{M,1}(t)$。由 (5)–(7)，在删点上
$$
 F_N(p)\le1+\sum_{d\mid t',\ d\le L}|B_d|
        \le(.0289919878+o(1))Z^2R_{M,1}(t).
$$
乘非负的 $\Delta$ 并用 (8)，得到 (3)。

再取 $M=(2X)^{1/11}$。若 $r=\omega(t')$，其最小的 $\lfloor r/11\rfloor$ 颗素数的积至多 $(t')^{1/11}$，它们的所有子集均可用。故
$$
 R_{M,2047}(t)\ge2048^{\lfloor r/11\rfloor}\ge 2^{r-10}.
$$
用 $2^r$ 上界 (6) 的项数，由 $1024\cdot.0289919878<29.8$ 得 (4)。这个版本即使把 $F_N(p)$ 换成 $|F_N(p)|$ 也成立，只需以 $2^r$ 上界 $|G(t)|$。同理在允许父层到 $(2X)^{1/3}$ 时可用 $c=7$，把 (4) 的 $29.8$ 换成 $.116$。

## 4. 真输入的阈值

第一个测试采用 [projection (1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的项目低模输入以及 [SoloDirect §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md) 的极小模数输入。对 $\Theta_{b,a}(u_0)=\sum_{p\equiv a\bmod b}u_0(p)$，以 $W/\varphi(b)$ 为主项。由于 $(q,b)=1,\ q\nmid N$，每个 (1) 括号中主项精确消去。父项合计只乘 $H_Q$。子项的模数 $dq\le L$，其指定余类为 $N$，由 $P^-(d)\ge Y>Z^3$ 可唯一识别 $q$。根类 $3,3q$ 如需其他可逆余类，单用极小模数输入。因此对每个固定 $A$，
$$
             \mathcal E(u_0;L/Z^3,1)\ll_A W/Z^A.                   \tag{9}
$$
第二个测试只需极小模数输入，因为 $(2X)^{1/11}Z^3<X^{.1}$。这里处理 $2047^{\omega(d)}$ 时不能径直用点值 $X^{o(1)}$ 乘任意对数节省。令 $e_m$ 是模 $m$ 各可逆剩余类中绝对误差的最大值。按上述唯一性，无权的父子误差和 $\ll_A W/Z^A$。带平方权的误差和由 $e_m\ll WZ/m$ 和下式给出
$$
 \sum_{d\in\mathcal D(M)}\frac{2047^{2\omega(d)}}d
 \le\prod_{Y\le p\le 2X}(1+2047^2/p)
 \le\exp\big(O(2047^2\log Z_2)\big)=Z^{o(1)} .
$$
故用 Cauchy，即得 $\mathcal E(u_0;(2X)^{1/11},2047)\ll_A W/Z^A$。这个结论中的起点可能极大。这里引用的极小模数输入是 SoloDirect 所用 Timofeev 定理的范围，$W/\sqrt X\gg X^{.37125}$，不需要高模谱估计。

于是若 $T(u_0)-T(u)\ge .0047 B$，按相应输入，必同时有
$$
 \mathcal E(u;L/Z^3,1)>.1615\,B/Z^2,\qquad
 \mathcal E(u;(2X)^{1/11},2047)>.0001577\,B/Z^2.                   \tag{10}
$$
若已另外选到 $|T(u_0)|\le .0001B$，要保证 $T(u)\ge-.0047B$，可把删点费用限为 $.0046B$。例如两项测试中第一项小于 $.158 B/Z^2$ 或第二项小于 $.000154 B/Z^2$ 即够。反之 [mass (4)](mass.md) 的 $T(u)<-.0096B$ 在这类目标上强制损失超过 $.0095B$，两项偏差分别大于 $.3264 B/Z^2$ 和 $.0003187 B/Z^2$。不假定每个可选目标都自动满足这个真值条件。

## 5. 不使用总量也能通过一次卷积精确扣除删点

还有一项小模数版本，说明 (4) 所需嵌套差额也能在约数上直接读取。对单个 $I$，只把 $I$ 内素数上的 $\Lambda$ 换成 $u$，其他正整数保持原值，所得为 $\Lambda_u$。取
$$
                E_u(m)=\log m-\sum_{a\mid m}\Lambda_u(a).
$$
因 $\sum_{a\mid m}\Lambda(a)=\log m$，又 $R<2l$，在 $I$ 上 $E_u$ 只在被删点非零，恰取 $\Delta$。于是 (8) 也等于
$$
 \sum_{\substack{d\in\mathcal D(M)\\\text{或 }d=1}} c^{\omega(d)}
    \sum_{\substack{m\in I\\m\equiv N\bmod d}} E_u(m).            \tag{11}
$$
这里用 $M=(2X)^{1/11}$ 即足以应用 (4)，无需对 $E_u(m)$ 再乘原高场。与 [detection 第 2 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/detection.md) 不同，(11) 只给低模数约数计数主控的上界，前提是单向粗删，不能处理窗外任意改权。多个窗口同时改动时须对本式在当前窗口之外恢复真权，前四节的嵌套比较则从始至终只读取本窗。

## 6. 还可以少付半个对数幂

只用初等 Möbius 求和能把 (3) 的 $.0291 Z^2$ 换成 $3.4Z^{3/2}$，把 (4) 的 $29.8Z^2$ 换成 $3482Z^{3/2}$。两套常数可取较小者。证明从 (6) 出发，令 $K=L/d,\ s=1+1/Z,\ U_K(j)=\sum_{b\mid j,\ b\le K}\mu(b)$。保留截断和内部的抵消，得到
$$
 |B_d|\le D^{1/Z}\sum_{j\ge1}\frac{|U_K(j)|}{j^s}
 \le D^{1/Z}\left(\zeta(s)\sum_{j\ge1}\frac{|U_K(j)|^2}{j^s}\right)^{1/2}.
$$
置 $J_s(g)=g^s\prod_{q\mid g,\ q\ {\rm prime}}(1-q^{-s})$。展开平方，用 $(a,b)^s=\sum_{g\mid a,\ g\mid b}J_s(g)$，得
$$
 \frac1{\zeta(s)}\sum_{j\ge1}\frac{|U_K(j)|^2}{j^s}
 =\sum_{g\le K}\frac{\mu^2(g)J_s(g)}{g^{2s}}
          \left(\sum_{\substack{a\le K/g\\(a,g)=1}}\frac{\mu(a)}{a^s}\right)^2 .
$$
由 $\sum_{a\le y}\mu(a)\lfloor y/a\rfloor=1$ 知 $|\sum_{a\le y}\mu(a)/a|\le1$，因为所有小数部分之和至多 $\{y\}+\lfloor y\rfloor-1$。分部求和将指数换到 $s$ 后上界仍为 $1$。将 $\mu$ 与仅含 $g$ 中素因子的整数指示作卷积即得 $\mu(a)1_{(a,g)=1}$，故有互素限制时上界为 $g/\varphi(g)$。于是上式右侧至多
$$
 \sum_{g\le K}\frac1g\left(\frac g{\varphi(g)}\right)^2
 \le (1+\log K)\prod_q
       \left(1+\frac{(1-1/q)^{-2}-1}{q}\right)
 \le (1+\log K)\frac52 e^{3/2}.
$$
乘积遍历素数，第一步把各因子写成一加非负数再展开。最后取出 $q=2$，其余用 $\sum_{n\ge3}2/(n-1)^2\le3/2$。因 $\zeta(s)\le1+Z$，所得 $Z^{3/2}$ 前常数的平方至多 $.37124(5/2)e^{5/2}+o(1)<3.4^2$。第 3 节尾部的 $ZZ_2^3$ 仍是低阶项。由此确有上述替换。

**边界。** 全体真素数代入时 $\Delta=0$，(3)–(4) 不会告诉人 $T(u_0)$ 本身多大。若允许同时增减权，(2) 仍能读出每个父类的带符号缺量，但从逐点上界到 (8) 需要非负的 $\Delta$，这个步骤会失效。即使逐窗全都通过检测，仍须另证真权的逐目标下界。
