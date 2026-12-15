# 一个能辨别整组真实筛尾的必要条件

2026 年 12 月 15 日 · 纸面证明 · [精确有理复算](triple_hidden.py)

## 1. 为什么要看中间一段素数

沿用 [triple](triple.md) 第 1、3 节的 $X,N,I,W,B,\mathcal R$，只取 $(s,N)=1$，$s=Pqr$。令 $t=N-m$。对每个固定的 $N,I$，考察整组分母的损失函数
$$
 Y(t)=-\sum_{s\in\mathcal R}\sum_e A_{se}K_{se}(t)
     =\frac12\sum_{s\in\mathcal R}K_s(t) f_s(t),\qquad
 f_s(t)=\sum_{j\mid t}\lambda^+_{s,j}.                                  \tag{1}
$$
这里 $e$ **没有平滑条件或短尾上限**。只计 $se\le D=\lfloor N^{.498}\rfloor$ 且平方自由、与 $2N$ 互素的项。原标记 $P$ 以外最大的两颗素数就是 $r,q$，任何其他普通素数必须小于 $q$，故不同 $s$ 没有重复。$\lambda^+_{s,j}$ 是级别 $E_s=\lfloor D/s\rfloor+1$ 的原上 Rosser 权，素数范围 $p^3<E_s,\ p\nmid N$。等式用
$\sum_{e\mid j}eK_e(t)=j1_{j\mid t}$，与 [primes (10)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/primes.md) 相同。特别地，$f_s$ 非负。

写 $w(p)=\log_X p$。以下区间中的素数均剔除 $p\mid N$，其余处同样允许直接观察 $p\mid N$ 的指示，它们在所取样点全为零。取
$$
 \mathcal H\subset\{p:\ .015<w(p)<.0353\},\qquad
       \eta=\sum_{p\in\mathcal H}1/p .
$$
允许 $\mathcal H$ 随 $X,N,I$ 任意变化。所谓看不见 $\mathcal H$ 的函数 $U$，只要求它对指定范围中 $\mathcal H$ 之外的 $1_{p\mid t}$ 作任意联合运算，另可依赖 $N,I$。它可取负数，可在不同 $s$ 之间任意抵消，无需线性、可分离或低阶。所有 [triple (2)](triple.md) 已定价的 $K_{se}$ 都看不见这段素数，事件 $J$ 也一样。

有两种不同的必要代价。

* **实际整数窗。** 允许观察所有 $p\le X^{.518}$ 中 $\mathcal H$ 之外的整除指示。若对窗内每个奇整数 $m$ 有 $U(N-m)\ge Y(N-m)$，则
$$
 \sum_{\substack{m\in I\\m\ {\rm odd}}}
       (U(N-m)-Y(N-m))
      \ \ge\ (.01127\eta-o(1))\, W/\log X .                            \tag{2}
$$
  取整段 $\mathcal H$ 时，系数大于 $.00957$。这里没有要求 $m$ 是素数，亦没有乘 $\log m$。此数不与原题预算直接比较。

* **用独立单位主项结算。** 在奇素数 $p\nmid N$ 处独立令 $1_{p\mid t}$ 以 $1/(p-1)$ 概率取 1。这是把 $m$ 在可逆剩余类上均匀分布后得到的局部主项，用 $\mathbb E_*$ 表示。若 $U$ 在每个局部命中模式上主控 $Y$，则
$$
    W\mathbb E_*(U-Y)\ge
    \begin{cases}
       (.124\eta-o(1))B,&\text{观察到 }X^{.0875}\text{ 及全部标记},\\
       (.0253\eta-o(1))B,&\text{观察到 }N^{.498}.
    \end{cases}                                                         \tag{3}
$$
  两行都排除 $\mathcal H$。第一行的标记只指 $.2338\le w(p)\le.2708$。整段的严格下界分别可取 $.105B$ 与 $.0215B$，使用下文未取整常数。即使较宽的第二行也超过 $.0047B$。只要求在实际窗中逐点主控时，(3) 对 $\mathbb E_*[(U-Y)_+]$ 仍成立。

因此，若目标是用低阶或高阶整除指示作点态主控，再由单位主项加 $o(B)$ 结算，就不能把整段遗漏。譬如较宽的第二行中，仅遗漏 $(.0293,.0353)$ 这一段也打穿预算。较窄的第一行里，仅遗漏 $(.03396,.0353)$ 已足够。这里“遗漏”指整条方法都看不见这些命中，单独保留带中素数的某个组合已超出本判据。**未排除**利用真素数 $m$ 专属性质、其他余类、带符号误差估计、跨区块反射或配对的做法。尤其 (2) 不给真素数和任何下界，(3) 未假定高模数下真素数真的独立。

## 2. 对每个偶数都能实现的两类整数

下列数值全由 [程序](triple_hidden.py) 在原 44960 盒上复算，
$$
  .0385\le x<y\le.0875,\quad .2338\le z\le.2708,\quad
             .3713\le x+y+z\le.3918 .
$$
于是
$$
    .3918+3\cdot.0353<.498<.3713+3\cdot.0423.
$$
$\mathcal H$ 的每颗素数都进入每份 $\lambda^+_{s,\cdot}$ 的首位，且所有筛素数都低于 $X^{.0423}$。设
$$
 \mathcal M=\{p:.2338\le w(p)\le.2708\},\qquad
 \mathcal O=\{p:.0423<w(p)\le.0875\}.
$$
取任意集合 $D_0\subset\mathcal M\cup\mathcal O$，其中标记至多一颗，普通素数至多两颗，包括空集。记
$$
 d_0=\prod_{p\in D_0}p,\qquad
 S(D_0)=\sum_{s\in\mathcal R}
      \prod_{p\mid s}(1_{p\in D_0}-1/p).
$$
对每个 $D_0$ 以及每个 $\ell\in\mathcal H$，在 $N-I$ 中同时考虑
$$
    t=d_0 a,\qquad t=d_0\ell a',\qquad a,a'\ {\rm prime}.              \tag{4}
$$
有 $\log_X(d_0\ell)\le .2708+2\cdot.0875+.0353=.4811$，$N-I$ 的位置在 $X$ 的固定正倍数之间。因此两类末素数都大于 $X^{.518}$。对 $b=d_0,d_0\ell$，按 [Huxley 的短区间素数定理，Guth 讲义第 3 页列出所需指数](https://maths-people.anu.edu.au/~plyung/MATRIXworkshop24/MATRIX2024_Guth.pdf#page=3)，$t=b\cdot\text{素数}$ 的个数一致地至少
$$
                  (1-o(1))\,\frac{W}{b\log X}.
$$
确实对 $w=\log_X b\le.4811$，甚至 $.87125-.05-w>.6(1-w)$，而 $.6>7/12$。这也允许 $U$ 按长度至少 $W X^{-.05}$ 的各个连续子窗分别选取，按子窗长度合计即可。两类均取奇 $t$，不同 $D_0,\ell$ 的分解互不重复。

在第一类，所有 $f_s=1$，在第二类，所有 $f_s=1-1=0$。所有可见命中均相同，$K_s$ 亦相同。这迫使
$$
                  U(D_0)\ge\tfrac12\max(S(D_0),0).
$$
若 $S(D_0)<0$，在第一类付款；若 $S(D_0)>0$，在第二类付款。由 Mertens 有 $\eta\le \log(.0353/.015)+o(1)<1$。将整窗上的费用按 $W/\log X$ 归一，得到
$$
  \frac12(1-o(1))\sum_{D_0}
            \frac{(-S(D_0))_++\eta(S(D_0))_+}{d_0}
       \ \ge\ \frac12(\eta-o(1))\sum_{D_0}\frac{|S(D_0)|}{d_0}.         \tag{5}
$$
只把 $D_0$ 取成恰好一颗标记和两颗普通素数会丢失很多负的项。下节统一处理这些符号。

## 3. 对整组带符号核心取一个检验

写
$$
  M=\sum_{p\in\mathcal M}1/p,\quad O=\sum_{p\in\mathcal O}1/p,\quad
  O_2=\sum_{p<p'\in\mathcal O}1/(pp').
$$
令 $u_s=|\{q,r\}\cap\mathcal O|\in\{1,2\}$，$r$ 一定在 $\mathcal O$。取符号 $(-1)^{3-|D_0|}$，换序后对每个 $s=Pqr$ 都有精确的有限恒等式
$$
\begin{split}
 \sum_{D_0}\frac{(-1)^{3-|D_0|}}{d_0}
         \prod_{p\mid s}(1_{p\in D_0}-1/p)
  =\frac{2-M}{s}\left(
      1+u_s-O+1_{u_s=2}-u_s O+O_2
               +\sum_{p\in\{q,r\}\cap\mathcal O}1/p\right).
\end{split}                                                             \tag{6}
$$
标记一列的空集和单颗合为 $(2-M)/P$。普通一列先乘 $qr$，空集给 1，单颗给 $u_s-O$，两颗给余下四项。这一步保留了同一模式下不同 $s$ 之间的全部抵消。

由 Mertens，$M<.15$，$O<.73$，$O_2=O^2/2+o(1)$。$\ell\mid N$ 的删去只影响 $o(1)$，因涉及的素数全有固定正指数下界。括号的下界在 $u_s=1,2$ 时分别为
$$
       2-2\cdot.73+.73^2/2+o(1),\qquad
       4-3\cdot.73+.73^2/2+o(1),
$$
两者都严格为正。只留 $x\ge.0425$ 的 42656 个内盒，用各坐标的盒上端估计三重 Mertens 积分，
$$
 \liminf\sum_{s:\,u_s=2}1/s
 \ \ge\sum_{\rm boxes}\frac{(.0005)^3}{x_{\max}y_{\max}z_{\max}}
 \ >\ .00587 .
$$
至此
$$
 \sum_{D_0}\frac{|S(D_0)|}{d_0}
 \ \ge\sum_{D_0}\frac{(-1)^{3-|D_0|} S(D_0)}{d_0}
 \ >\ 1.85(4-3\cdot.73+.73^2/2)\cdot .00587+o(1)
 \ >\ .02254 .                                                         \tag{7}
$$
把 (7) 代入 (5) 即证 (2)。整段下 $\eta\to\log(.0353/.015)>.85$。

## 4. 以单位主项结算的价格

对 (3) 第一行，把所有 $p\le X^{.0875}$ 与 $\mathcal M$ 都纳入，包括隐藏素数。这里先算全部不命中的概率 $V_*$。第二行对所有 $p\le N^{.498}$ 做同样处理。按奇素数的 Mertens 乘积，
$$
 \frac{V_*\log N}{\mathfrak S(N)}
 \ \longrightarrow\
     \begin{cases}
       (2e^{-\gamma}/.0875)\cdot.2338/.2708,&\text{第一行},\\
       2e^{-\gamma}/.498,&\text{第二行}.
     \end{cases}
$$
这是因为基础密度为 $1/(p-1)$，从 $p\mid N$ 去掉的因子已计入奇异级数，指数下界固定的区间上总差 $o(1)$。在各行指定的全体素数中恰好命中 $D_0$，概率为 $V_*\prod_{p\in D_0}1/(p-2)\ge V_*/d_0$。若再恰好命中一颗 $\ell\in\mathcal H$，概率总和至少为 $V_*\eta/d_0$。这两类模式的 $Y$ 与 (4) 完全相同。故 (5) 中的 $W/\log X$ 换成 $WV_*$ 后同样给出下界。由 (7) 及 $2e^{-\gamma}>1.12$，两行乘 $\eta$ 前的系数分别至少为
$$
             .01127\,\frac{1.12}{.0875}\frac{.2338}{.2708}
                         >.12454,\qquad
             .01127\,\frac{1.12}{.498}>.02534 .
$$
只在真实窗上主控时，我们对其余局部模式没有保证，故只用正部版本。若对全体局部模式均主控，主项本身满足
$$
 \mathbb E_* Y
 =\tfrac12\sum_s\frac{1}{s\varphi(s)}\mathbb E_*f_s
 = o(\mathfrak S(N)/\log N).
$$
这里每个 $s$ 与自己的筛素数范围不交，$0\le\mathbb E_* f_s\le\sum_{j\le D}1/\varphi(j)\ll\log D$。因而不能靠另有一个未知负主项消去 (3)。

**还需要什么输入。** 这个障碍直接作用于把 [triple (2)](triple.md) 的短尾与超光滑尾升级成全尾的尝试。对这些 $s$，即使把每个被观察素数的命中情况都告诉点态主控函数，不涉及额外素数 $\ell$ 的做法仍留有以上损失。下一步需要在真素数 $p$ 上处理至少部分 $Pqr\ell$ 的联合偏差，或者引入能绕开点态包络的其他算术关系。虽然本例中 $\ell$ 只有一颗，$\log_X(s\ell)$ 已可达 $.4271$。本文没有给这部分真素数偏差上界。
