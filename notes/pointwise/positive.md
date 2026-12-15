# 保留短移位的余类限制，用普通 Kloosterman 和处理整组原素数

2026 年 12 月 15 日 · joodty 与 GPT · 解析稿待独立复核

[目标](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/README.technical.md) · [旧双线性谱估计](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) · [旧三列处理](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/hyper.md) · [有限检查](positive_check.py)

## 1. 结果和范围

对每个充分大的偶数 $N$，令 $I=(A+\lfloor H/4\rfloor,A+\lfloor H/2\rfloor]$，$2A\le N,\ A+H\le N$，$W=|I|$，$R=\max I$，$h=\log_N H,\ x=\log_N\max(H,R)$，$\zeta=x-h$，$\rho=2h-x$。写 $w(a)=\log_N a$，$m\asymp N^x,\ W\asymp H\asymp N^h$，$0\le\zeta\le .12875$。取原始高模数 $v=Pqr$，其中 $P>q>r$ 为不同奇素数且 $(v,N)=1$。用 $u_0=w(P),q_0=w(q),r_0=w(r),d=w(v)$。筛权沿用 [projection §1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的 $c_n,\ A_v=\sum_{v\mid n}c_n v/n,\ K_v(t)=\prod_{p\mid v}(1_{p\mid t}-1/p)$。

取表内全部模数，另要求 $r_0\ge.020$。不在筛支撑的项权值为零。

|窗口|$d$|$u_0$|$q_0$ 上限|$T$|$\sigma_{\max}$|
|---|---|---|---|---|---|
|近端 $x=h\ge.817$|$(.40849,.414]$|$[.322,.324]$|$.058$|$.3241$|$.0777$|
|远端 $x>h\ge.87125$|$(.37124,.378]$|$[.266,.271]$|$.078$|$.39994x$|$.09992x$|

记为 $\mathcal V$。本稿的逐点结论为某个固定 $\nu>0$ 时
$$
 \boxed{\quad
 \left|\sum_{p\in I,\ p\ {\rm prime}}\log p
          \sum_{v\in\mathcal V} A_v K_v(N-p)\right|\ll W N^{-\nu}.
 \quad}                                                               \tag{1}
$$
可在上述各行加固定数目的指数线性比较，亦可把 $A_v$ 换成三个素数上各自的任意 $N^{o(1)}$ 权之积。在双线性一步保留了不同模数之间的符号，没有得到逐模绝对值估计。

**新旧区别。** [bridge (3)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md) 用谱大筛和 Hecke 系数矩。本稿在其第二次平方后先保留小平移给出的稀疏频率，再直接用 Weil 界。远端必须同时保留连续驻相和非零频率的平均重数。三自由列也只在两个不同的大素数处用各自的普通 Weil 界。没有把双核的深层相关、Kuznetsov 公式或谱矩当作前提。部分模数可能在先前的条件结果中已经处理过，应按集合取并去重。全部上界离原题的模数上限 $.4945,.498$ 仍有距离。

以下 $e(t)=\exp(2\pi i t),\ e_c(t)=e(t/c)$，$\ll_*$ 允许损失 $N^{O(\epsilon)+o(1)}$，$\epsilon>0$ 在严格余量之后充分小地选定。使用的 [经典 Weil 界，见式 (3.18) 后](https://arxiv.org/pdf/1207.1607#page=9) 是
$$
 |S(a,b;c)|=\left|\sum_{x\bmod c}^{*} e_c(a\bar x+bx)\right|
       \le \tau(c)\sqrt{c(a,b,c)} .
$$

## 2. 正好消去三颗大素数和它们附带的全部小因子

令
$$
 M_v(m)=\prod_{p\mid v}1_{p\nmid m}
         \left(1_{m\equiv N\bmod p}-\frac1{p-1}\right),\quad
 D=N^T,\quad Y=N^{\sigma_{\max}}.
$$
对素数 $m\in I$，$m>v$，逐因子用 $K_p(N-m)=M_p(m)+1/(p(p-1))$。合计改动至多 $WN^{-.020+o(1)}$，因为对 $0<n<N$ 有 $\sum_{v\le N}|K_v(n)|+\sum_{v\le N}|M_v(N-n)|\ll N^{o(1)}$，由展开约数和立即得到。在其余步骤用 $M_v$。

置 $\mathcal B=\{m\in I:\exists ab=m,\ a>D,\ b>D\}$，$\mu^{*3}$ 为三份 Möbius 函数的 Dirichlet 卷积。定义
$$
 T_D(m)=\sum_{d\mid m,\ d\le D}\mu(d),\qquad
 Q_Y(m)=\frac13\sum_{\substack{eabc=m\\e\le Y\\a,b,c\le D}}
                    \mu^{*3}(e).                                     \tag{2}
$$
三个整数有序，允许 1。在两行中 $N^x/D^2>Y$ 留有固定幂余量，故实际上每列至少有固定正幂长度。

对 $m\notin\mathcal B$，除去有一颗 $>m/D^2$ 的素数重复出现的情形，精确有
$$
                   1_{\text{$m$ 为素数}}=T_D(m)+Q_Y(m).              \tag{3}
$$
证明如下。$D^5<m^2$ 有固定幂余量。若 $m$ 有素因子 $p>D$，则 $m/p\le D$，两处和分别为 $1_{m=p},0$。否则称 $>m/D^2$ 的素因子为大，其余为小。任一约数 $a\le D$ 添一颗小因子后，只要仍是约数，便保持 $\le D$。此处先取 $D=\lfloor N^T\rfloor+1/2$，不改变 (2) 或 $\mathcal B$，且 $D,m/D$ 都不是约数。若添入后超过 $D$，新约数严格在 $D,m/D$ 之间，与未落入 $\mathcal B$ 矛盾。

若不足三颗大因子，把至多两颗各自分到两个组，所有小因子依次添入，得 $m\le D^2$，矛盾。任意两颗大因子之积 $>(m/D^2)^2>D$，故必大于 $m/D$，不能出现四颗。恰有三颗，记作 $p_1,p_2,p_3$，余积 $t=m/(p_1p_2p_3)$。将三个两两下界相乘得
$$
                   t<(D^3/m)^{1/2}<Y.
$$
最后一步在近端用 $(3T-.817)/2=.07765$，远端用 $(3T-x)/2=.09991x$。因此所有 $e\mid m,\ e\le Y$ 恰为 $t$ 的约数。每个短约数为 $t$ 的约数乘零颗或一颗大素数。三列各含一颗大素数，余下小因子任意分配。于是
$$
 T_D(m)=-2\,1_{t=1},\qquad
 Q_Y(m)=2\sum_{e\mid t}\mu^{*3}(e)\tau_3(t/e)=2\,1_{t=1}.
$$
这也包含任何小素数重数。被略去的平方因子费用至多
$N^{o(1)}(W/N^{.16}+\sqrt R)$，因为 $m/D^2>N^{.16}$，足够省幂。

现在分别在全窗估计 (2) 两项，再用双线性估计除去 $\mathcal B$。对 $T_D$，按 $d,v$ 固定后，余因子上的 $M_v$ 不是恒零就是均值为零的同余核。展开各素数处的同余、非零和常数，取整误差 $O(N^{o(1)})$，对数用分部求和。总费用 $N^{T+d+o(1)}$，两行均小于 $H$ 固定幂。$Q_Y$ 在第 5 节处理。

## 3. 二列分离与低阶修正

对 $\mathcal B$ 取每个整数一次，采用 [balance §§2–3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/balance.md) 的有限分解。这里给出应用要点。把大于 $N^{.001}$ 的素数按重数取出，积为 $P_b$，余积 $S_b$。选 $P_b$ 的最小约数 $b_0$ 满足 $b_0D<m,\ b_0 S_b>D$。存在性等同于有合适的分解。若 $b_0\le D$，由大到小添小素数，首次超过 $D$ 即停，另侧仍 $>D$，因 $D^2N^{.001}<m$。两侧大素因子个数有固定上界，可以按各侧各自枚举的子积检验最小值。小素因子只查末颗、两侧次序与乘积。

展开 (2) 后，所有乘积比较、排序及互素限制均可分离，代价 $N^{o(1)}$。具体地，有序分解 $z_1\cdots z_k=mn$ 时，依次规定 $x_i=\gcd(z_i,m/(x_1\cdots x_{i-1}))$，$y_i=z_i/x_i$。等价于两侧分别分解 $m,n$，并令 $(y_i,x_j)=1$ 对 $i<j$ 成立。每侧分解数 $N^{o(1)}$，Möbius 再用同位互素条件。互素指示写成 $\mathbb E(\sum_{d\mid a}\mu(d)\varepsilon_d)(\sum_{d\mid b}\varepsilon_d)$，每条限制使用新的一组独立对称符号。比较指示用合并后的有限秩集合上的 Fourier 展开，其系数绝对和 $O(\log N)$。筛权也作这种分离，见第 6 节。先在短长二进盒选好模数分配，再作分离。原有的对数因子可沿两列相加。

所以需要估计任意分离算术权下的 $M_v(mn)$。记 $n\asymp U=N^{a+\zeta}$ 短、$m\asymp M=N^{b+\zeta}$ 长，$a\le b$，$a+b=\rho$，$J=N^a$，$M'=N^b$。允许 $O(1/\log N)$ 的尺度误差。取 $v=c y$，$c\asymp C=N^u,\ y\asymp Y_1=N^y$，下文指数 $y$ 与整数在同一公式中易混时把整数写作 $y_i$。两部分各有独立 $N^{o(1)}$ 权，互素且各自与 $N$ 互素。内侧 $y_i$ 只用 $\ge N^{.020}$ 的素数。

在这一步可把核换成
$$
        1_{mn\equiv N\bmod c}\,1_{(n,y_i)=1}K_{y_i}(N-mn).           \tag{4}
$$
先把 $M_c$ 换成其中的指定余类。差项逐素数展开，若保留指定类的部分为 $c'$，则 $c'<c$，有权 $1/\varphi(c/c')$ 和 $(mn,c/c')=1$。固定 $c/c'$，余式为模 $j=c'y_i$ 的单位类特征展开。因 $M_{y_i}$ 的每个局部特征都是非主，导子 $f$ 包含 $y_i$，有 $N^{.020}\le f\le j\le N^{d-.020}$。系数绝对值 $\le1/\varphi(j)$。再固定 $j/f$ 并将其互素限制分给两列。这两个固定数最后只需各付一次调和和，$f$ 的标签重数 $N^{o(1)}$。

分 $O(N^\zeta)$ 个 $n$ 段，长度 $O(J)$，每段相应 $m$ 在长度 $O(M')$ 内，乘积窗仍用秩比较。两列此时长度为 $J,M'$，对 $f\asymp F$ 的本原特征用 Cauchy 和乘法大筛，每段除以 $JM'$ 的代价
$$
 \ll_* F^{-1}+J^{-1/2}+(M')^{-1/2}+F/(JM')^{1/2}.
$$
因 $d-.020<\rho/2$ 有余量。这里的乘法大筛可直接由本原 Gauss 和展开及剩余类正交得到加法大筛，后者对间距 $\gg F^{-2}$ 的频率，取不交小弧用积分均值和导数的 Parseval 即得 $O(\mathrm{length}+F^2)$。整数段可平移。以上无须模数间的符号。再把 $M_{y_i}$ 换成 (4) 的对应部分，对单位的差是各素数处 $1/(p(p-1))$，非单位沿 $p\mid m$ 处仅付 $1/p$，故按点值合计 $O(WN^{-.020+o(1)})$。保留 $n$ 的单位指示。
## 4. 两次平方后只在稀疏的非零频率上用 Weil 界

### 4.1 充分条件

每份内模数 $y_i$ 按已知位置写作 $f_i z_i$，$z_i$ 为在第二次平方内保留的因子。可以取 $z_i=1$。记 $z_1 z_2\asymp N^t$。仍用 $d=u+y$，给出以下充分条件，各要求严格余量，
$$
 \begin{aligned}
 &u<a,\quad y>0,\qquad E=u+2y-b<t,\\
 &\boxed{\quad
     \tfrac72d+\tfrac32y+\tfrac12 t-2\rho-\tfrac12\zeta
                      +2(a-d)_+<0 .\quad}                            \tag{5}
 \end{aligned}
$$
下面自 (4) 推导。第 4.2 节的变换采用 [bridge §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/bridge.md)，重新写出归一化。第 4.3 节在上谱以前直接完成估计。

### 4.2 两次平方

将硬乘积窗向内平滑，过渡宽 $H N^{-\epsilon}$，按点值和约数上界只损 $O(WN^{-\epsilon+o(1)})$。在 $(c,m)$ 上 Cauchy，去掉这两列的权。内平方相对 $MJ^2/C$ 估计，展开后两份短变量 $n'=n+ck$，$|k|\ll J/C$。$k=0$ 的相对费用 $\ll_* C/J$，因为 $(c,n)$ 固定后 $m$ 属于一个模 $c$ 的余类、长度 $O(M')$，且两份内模数的点值绝对和均为 $N^{o(1)}$。若 $g=(y_1,y_2)>1$，固定 $c,m,n,y_1$ 及 $g\mid y_1$，第二份按 $y_2/g$ 求绝对和至多
$$
 N^{o(1)}(g,N-mn-mck)/g .
$$
用约数展开，$p\mid g$ 且 $p\mid m$ 时不命中，其余素数处 $mc$ 可逆，合计 $k$ 只费 $\ll_*1+J/(Cg)$。故这批相对代价 $\ll_* C/J+N^{-.020}$。余下 $y_1,y_2$ 互素，独立二色染色使每份内模数的素数位置只取自己的颜色，取期望补回原和。每份最多两颗素数。对 $c$ 与内模数间的互素性，也可先分色，或直接用两边位置的原始独立支撑。

对 $m$ 按周期 $cy_1 y_2$ 作 Poisson。$p\mid y_i$ 处的局部系数只在 $p\nmid j$ 有值，等于相应同余指定类的相位，故非零频 $1\le|j|\ll_* N^E$。$E$ 负且有固定余量时只有任意小尾项。设 $A_{12}=0\bmod y_1,\ A_{12}=1\bmod y_2$，组合算术因子为
$$
  1_{(n+ckA_{12},cy_1y_2)=1}
      e_{cy_1y_2}(jN\overline{n+ckA_{12}}),                           \tag{6}
$$
另有 $1_{(j,y_1y_2)=1}$。这是因为 $c$ 处只检查一条同余。连续部分提出 $M'/(cy_1y_2)$ 和
$e(-jX/(cy_1y_2 n))$，$X\asymp N^x$ 为窗右端。令 $mn=X+H w$，则第二窗的位置为 $w+ck(X+Hw)/(Hn)$；其余相位是 $e(-jHw/(cy_1y_2n))$。故余下幅度在 $n/U,c/C,kC/J$ 上固定阶导数 $\ll N^{O(\epsilon)}$，保留 $n,n'$ 的光滑尺度上包。计入 $M'/(CY_1^2)$ 后相对系数是 $1/(U J Y_1^2)$。上述频率范围外分部积分，截点可多让任意足够小的幂以支付平滑损失。

再在 $(c,n,k,f_1,f_2)$ 上 Cauchy，外层计数 $\ll_* UJ N^{2y-t}$。平方内保留 $j,z_1,z_2$。可在全部 $c,n,k$ 上用光滑上包扩大非负的平方。扩展时按 (6) 定义相位，即使 $c$ 与 $y_i$ 有公因子也不在扩展后的内层增加限制。在真实支撑上原本两边的模数任意配对互素。注意此时上述染色和模数侧秩分离须已做完。实相位仍在平方内。

令共轭项的另外两份内模数为 $f_1 z_3,f_2 z_4$，记
$$
 v_1=z_1z_2,\quad v_2=z_3z_4,\quad
 \Delta=(v_1,v_2)\asymp N^\gamma,\quad
 B_i=f_i[z_i,z_{i+2}]\ (i=1,2),\quad B=B_1B_2,\quad Q=2y+t.
$$
则 $(B_1,B_2)=1$，$B\asymp N^{Q-\gamma}$，$B_i\gg N^y$。两份 (6) 的相位可合并到同一个 $n''=n+ckA_0$，$A_0=0\bmod B_1,\ A_0=1\bmod B_2$，模数 $cB$，分子为 $NZ$，其中
$$
                       Z=j_1v_2/\Delta-j_2v_1/\Delta.
$$
$Z=0$ 时每组有 $\ll_*N^{E+\gamma-t}$ 对频率，标签 $(f_1,f_2,z_1,\ldots,z_4)$ 在这一档至多 $N^{Q-\gamma+o(1)}$ 个。再沿 $n$ Poisson 之前，相对第二次平方的总量是对 $c,n,k$ 的归一化平均，乘
$N^{-Q}$ 和标签及频率求和。此处 $N^{-Q}$ 来自
$(UJ N^{2y-t})\cdot (UJ)/(U J Y_1^2)^2$。故 $Z=0$ 至多 $N^{E-t+o(1)}$（含平滑损失）。

### 4.3 非零 $Z$，同时使用三个限制

固定标签与两份频率。对 $n$ Poisson，除以 $U$ 后为
$$
 \sum_{\ell\in\mathbb Z} \frac{S(NZ,\ell;cB)}{cB}
    e_{B_2}(-\ell k\overline{B_1})
 \int b_0(s,c/C,kC/J)
       e\!\left(-\frac{XZ/(Us)+\ell Us}{cB}\right)ds .                \tag{7}
$$
这里 $s$ 在固定紧正区间，$b_0$ 包含全部剩余光滑幅度。下文估计包括 $\ell=0$。

**频率个数。** $|Z|\ll_*N^{E+t-\gamma}$，实相位第一项尺度至多 $N^\zeta$。反复分部积分后只需 $|\ell|\ll_* BC/J$，因 $U\asymp JN^\zeta$。在 (7) 中先将 $k$ 按 $J/C$ 归一后作光滑 Poisson 或离散分部求和。实相位不依赖 $k$，所以必须有
$$
       \|\ell\overline{B_1}/B_2\|_{\mathbb R/\mathbb Z}
                 \ll_* C/J .
$$
令 $\xi=\min(y,a-u)$。取最小代表，得到
$$
 \ell=b_1 B_1+b_2 B_2,\qquad
 |b_1|\ll_* B_2 N^{-\xi},\qquad |b_2|\ll_* B_1 N^{-\xi}.
$$
每个上限均至少为常数级。因此可能的 $\ell$ 至多 $\ll_* N^{Q-\gamma-2\xi}$ 个。只在 $\ell$ 上作这个限制还不够，仍须处理小 $Z$。

**小 $Z$ 的平均重数。** 写 $0<|Z|\asymp N^{E+t-\gamma-z}$，$z\ge0$，允许小幂偏移。二阶导数给 (7) 中积分上界 $\ll_*N^{-(\zeta-z)_+/2}$，因为 $\ell$ 项线性，第一项尺度恰为 $N^{\zeta-z}$。在 $k$ 平均后对此光滑幅度仍成立。按本档计数，所有标签和 $j_1,j_2$ 在不算 $c$ 时合计至多
$$
                       \ll_* N^{Q-\gamma+2E-z}.                       \tag{8}
$$
证明时设 $V=N^{t-\gamma},\ J_0=N^E$。先选 $\Delta$，令 $u_i=v_i/\Delta\asymp V$，互素。若 $V\ge J_0$，固定 $j_1,j_2$，令 $g=(j_1,j_2)$。$Z$ 只能取 $g$ 的非零倍数，故个数 $\ll_* VJ_0 N^{-z}/g$。每个 $Z$ 有 $\ll_* Vg/\max(|j_i|)$ 对 $(u_1,u_2)$。再用 $\sum1/\max(|j_i|)\ll_* J_0$ 即得 $V^2J_0^2N^{-z}$。若 $V<J_0$，固定互素的 $u_1,u_2$，每个 $Z$ 至多 $\ll_* J_0/V$ 对 $(j_1,j_2)$，仍得同界。把 $\Delta$ 的选择、$v_i$ 的约数分解及 $f_i$ 计入即得 (8)。可能出现的非空档 $E\ge-O(\epsilon)$，在零附近可把 $J_0$ 放宽至 1。

**Weil 界的公因子。** $B$ 与 $N$ 互素。每个只出现一次的释放素因子均不整除 $Z$，因为 $j_i$ 与本份模数互素。重合部分由 $\Delta$ 支付。因此
$$
 \frac{|S(NZ,\ell;cB)|}{cB}
    \ll_* \frac{\sqrt{(c,NZ)(f_1f_2,Z)\Delta}}{\sqrt{cB}}.
$$
对 $c,f_1,f_2$ 取绝对上界之后，保留各自长度、去掉其余限制。因 $Z\ne0$ 且不依赖这三者，逐个用
$\sum_{r\asymp R_0}\sqrt{(r,b)}\ll R_0\tau(|b|)$，可保留 (8) 的计数，只另付 $\sqrt\Delta$。这一点也允许 $c$ 与 $B$ 不互素。

合计本档指数，依次是归一化、(8)、稀疏频数、积分、Weil 界，
$$
 \begin{aligned}
 &-Q+(Q-\gamma+2E-z)+(Q-\gamma-2\xi)
  -(\zeta-z)_+/2+\gamma/2-(u+Q-\gamma)/2\\
 &\le 2E+Q/2-u/2-2\xi-\gamma-\zeta/2\\
 &=\tfrac72d+\tfrac32y+\tfrac12t-2\rho
              +2(a-d)_+-\gamma-\zeta/2 .
 \end{aligned}
$$
这证明了 (5)。这里还需按两次 Cauchy 开方把节省折算回原和。

### 4.4 两种分配

若近端 $a<.38$ 或远端 $a<.35$，取 $c=P,\ y_i$ 为两颗普通素数之积，第一份释放全部、另一份不释放。因此 $t=y,\ E-t=d+a-\rho$，近端至多 $-.023$，远端至多 $-.0145$。两行分别有 $a\ge .3241$ 和 $a\ge h-.60006x\ge.27119$，故 $u<a$。其余 $a$ 取 $c=Pr,\ y_i=q$，两份都完全释放。$u\le(d+u_0)/2$，在两行分别至多 $.369,.3245$，且 $E-t=u-b<0$。

由于 $a\le\rho/2$，近端
$-2\rho+2(a-d)_+\le-1.634+.00002$。
远端 $\rho=h-\zeta\ge.87125-\zeta$，直接比较两个分支，得
$-2\rho-\zeta/2+2(a-d)_+\le-1.549375+.00002$。
第一种分配的正项 $\tfrac72d+2y$ 至多 $1.633,1.547$，第二种 $\tfrac72d+\tfrac52y$ 至多 $1.594,1.518$。因而均有固定余量。
## 5. 三个自由变量，只在不同的大素数处分别用普通 Weil 界

本节用于 (2) 的 $Q_Y$。沿用 [Triple §§2–3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) 和 [hyper 附录 C](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/hyper.md) 的局部计算，下面直接在乘积窗的两维积分上提出实相位。改用 $c=qr,\ w(c)=\gamma=d-u_0$。每个 $v,e$ 允许任意 $N^{o(1)}$ 权。二进尺度 $v\asymp N^d,\ c\asymp N^\gamma,\ P\asymp N^{u_0},\ e\asymp N^\sigma$，$0\le\sigma\le\sigma_{\max}$。以下 $e$ 也表示余乘子，指数函数仍写 $e(\cdot)$。

三个自由列尺度为 $U_i$，$N^\sigma U_1U_2U_3\asymp N^x$，每列长 $\gg N^{.087}$。确实下限指数 $x-2T-\sigma_{\max}$ 在近端为至少 $.0911$，远端为 $.10020 x\ge.08729$。远端统一取较弱下限 $N^{.087}$ 即足够。硬端点向内相对光滑 $N^{-\epsilon}$，乘积窗过渡宽 $HN^{-\epsilon}$。单列边界涉及的整数至多 $O((U_i N^{-\epsilon}+1)(W/U_i+1))$，每个整数的表示数仅为 $N^{o(1)}$，$U_i\ll N^{.4}$。故可按点值支付。对数权可放入乘积窗。

### 5.1 变换

若 $(e,v)>1$ 核全零。其余对三列同时 Poisson。频率 $j_i$ 均与 $v$ 互素，否则本地和为零。提出 $U_1U_2U_3/v^2$ 后的局部乘积为
$$
 \mathcal K_v(j_1j_2j_3/e)
   =\prod_{p\mid v}K_p^{(3)}(N\overline{v/p}^{\,3}j_1j_2j_3\bar e),\qquad
 K_p^{(3)}(a)=1_{p\nmid a}
       \left(\frac1p\sum_{r,s\bmod p}^{*}e_p(r+s+a\bar r\bar s)
                         +\frac1{p(p-1)}\right).
$$
沿三列任一列取完整均值即为零。非零频时由同余解出第三列后直接伸缩前两列，三份单位和合计 $(-1)^3$ 给出常数修正。更换 Fourier 符号只改这里的总符号。局部核均值为零，非主乘法特征变换为三份 Gauss 和之积除以 $p$，故
$\sum_{a\bmod p}|K_p^{(3)}(a)|^2=p-p/(p-1)$。

记 $|j_i|U_i/v$ 的最大尺度为 $T_1=N^\lambda$，低于 1 计为 1。原三重积分上分部积分只需 $\lambda\le\zeta+O(\epsilon)$。以乘积坐标 $X'=R+Ww$ 代替第三列，提出 $W/(e U_1U_2U_3)$ 后，剩下两列连续相位为
$$
          -\xi_1 t_1-\xi_2 t_2-
             \frac{\xi_3 X'}{e U_1U_2U_3 t_1 t_2},
             \qquad \xi_i=j_iU_i/v .
$$
$t_1,t_2$ 在正的固定紧区间。大包 $T_1>N^{O(\epsilon)}$ 只需同号且三频尺度相当，否则至少一个对数方向导数有尺度 $T_1$ 的下界，可分部积分；小包直接用平凡界。大包中取唯一正驻点，相位值为
$\mp3(X'|j_1j_2j_3|/e)^{1/3}/v$。
提出该相位后还有 $T_1^{-1}$ 的因子，余下幅度关于各归一化频率的固定阶导数 $\ll_*1$。具体将两变量除以其驻点坐标，余相除以尺度后为 $t_1+t_2+1/(t_1t_2)-3$ 乘一个远离零的光滑系数。驻点 $(1,1)$ 正定，Hessian 对角为 2、非对角为 1。用二次化或在距驻点 $T_1^{-1/2}$ 以内直接计面积，外部逐环分部积分得该界。对参数求导只带出 $O(T_1\,\mathrm{dist}^2)$ 的幂，可用更多阶分部积分补回。频率包的划分可分别用 $|j_i|U_i/N^d$ 的固定光滑截止，低包可放宽到 $N^{O(\epsilon)}$ 代价。

将幅度沿三个归一化频率 Fourier 分离，系数绝对和损 $N^{O(\epsilon)}$。先固定 $w$，合并 $n=|j_1j_2j_3|$ 的表示，系数 $b_n\ll_*1$ 与 $P,c,e$ 无关。大包 $n\asymp B_0=N^{3(d+\lambda)-x+\sigma}$，小包 $n\ll_* B_0$，取 $\lambda=0$ 并去掉显式相位。于是原和除以 $W$ 只需估计
$$
 \frac{N^{D_0}}{N^{d+\sigma} B_0}
   \sum_{c,P,e}a_{c,P,e}\sum_n b_n
    \mathcal K_{cP}(\pm n/e)
              e\!\left(\mp\frac{3(X'n/e)^{1/3}}{cP}\right),\qquad
 D_0=2(d+\lambda)-x+\sigma .                                         \tag{9}
$$
归一化可由 $B_0/(N^d T_1)=N^{D_0}$ 检查。无频率时直接为零。

### 5.2 分离小模数，再区分大素数是否相等

固定 $c$，按 $t=\bar e\,\bar P^3\bmod c$ 分组。核分为
$\mathcal K_c(\pm nt)\mathcal K_P(\pm n\bar e\bar c^3)$。因 $u_0>\gamma$，每一固定 $e,t$ 只有 $\ll_*N^{u_0-\gamma}$ 个可能的 $P$，由立方根个数得。对 $c,n,t$ 作 Cauchy，把 $b_n$ 与 $\mathcal K_c$ 留在外面，后者在 $t$ 上的平方和 $\le c$。给 $n$ 平方加长度 $B_0$ 的非负光滑上包。去掉 $N^{2D_0}$ 后，归一化平方至多
$$
 \frac{N^\gamma}{N^{d+u_0+2\sigma}}
 \sum_{c}\sum_{\substack{P,e,P',e'\\ eP^3\equiv e'(P')^3\bmod c}}
 \left|\frac1{B_0}\sum_n \psi(n/B_0)
      \mathcal K_P(\pm n\bar e\bar c^3)
      \overline{\mathcal K_{P'}(\pm n\overline{e'}\bar c^3)}
      e\big(\Theta(n/B_0)^{1/3}\big)\right|                            \tag{10}
$$
乘允许的损失，其中 $|\Theta|\ll T_1$。小包 $\Theta=0$，光滑上包可含零。本节无需对合数大因子取点值界。

若 $P=P'$，直接按完整周期的二矩和 Cauchy，内均值 $\ll_*1+N^{u_0}/B_0$。给定 $e$ 后，$e'$ 至多 $O(1+N^{\sigma-\gamma})$ 个。故恢复 $N^{2D_0}$ 后的指数为
$$
       2D_0-u_0+(\gamma-\sigma)_+
             +(u_0-3(d+\lambda)+x-\sigma)_+ .                         \tag{11}
$$

若 $P\ne P'$，沿 $n$ 完成到模 $PP'$。单个素数模的零扭曲为零；非零加法扭曲 $k$ 时有
$$
 \sum_{a\bmod p}K_p^{(3)}(a)e_p(ka)
       = \sum_{r\bmod p}^{*} e_p(r-\bar k\bar r)-1/p-1/(p(p-1)).
$$
这由对 $a$ 先求和直接得到，故至多 $O(\sqrt p)$。于是任一非零频率的完整和至多 $O(\sqrt{PP'})$。令 $V=1+|\Theta|$，对实权函数的 Fourier 变换，在 $|k| B_0/(PP')\ll V$ 的范围用二阶导数，每项 $O(V^{-1/2})$，更远用任意阶分部积分，合计非零频率至多 $O((PP'/B_0)\sqrt V)$。低包同样成立。计入 $1/(PP')$ 后内均值 $\ll_*N^{u_0+\lambda/2}/B_0$。由每个 $t$ 的计数，标签总数 $\ll_* N^{d+u_0+2\sigma-\gamma}$，正抵消归一化。恢复 $N^{2D_0}$ 后指数为
$$
              2D_0+u_0+\lambda/2-3(d+\lambda)+x-\sigma
                    = d+1.5\lambda-x+\sigma+u_0 .                    \tag{12}
$$
两处严格负即得所需节省。

在近端，(12) 至多 $.414-.817+.0777+.324=-.0013$。远端至多 $.378+.271+.59992x-1.5h\le-.057955$。(11) 用 $2D_0+(\gamma-\sigma)_+=4(d+\lambda)-2x+\max(2\sigma,\sigma+\gamma)$。其末正部为零时，两行上限分别不超过 $-.130$ 和 $-.026$。末正部打开时为 $d+\lambda-x+\max(\sigma,\gamma)$，两行均有大幅余量。故 $Q_Y$ 的和省固定幂。

## 6. 接回真实系数

对 $A_v$ 展开 $n=vj$ 后固定 $j\le N^{\delta-d}$，外付 $1/j$。删去不平方自由或不与 $N$ 互素的 $j$。因 $P$ 已是标记，其余位置均为普通因子。将 $q,r$ 插入 $j$ 的降序素数表，要求位置不重合，每种位置取法唯一，合计 $O((1+\omega(j))^2)$ 种。各个偶前缀检验只含 $P,q,r$ 的固定乘积和由 $j$ 决定的阈值。按是否已经插入 $q,r$ 分段，末素数在 $j$ 内时同段所有检验只取最严的一个阈值；末素数为 $q,r$ 时另查。行上限同理，只检验最大的普通因子。若需避免 $q,r$ 分居不同列时三方比较，可在选定二列分配后将同侧乘积先合为一个变量，再作两侧秩比较，或将个别乘积用离散 Fourier 比较其对数。对后者，可在整数比较 $a\le b$ 的 $a,b$ 间留半整数；大小均 $N^{O(1)}$，以步长 $N^{-C}$ 近似各对数，取 $C$ 足够大，严格符号保持，Fourier 代价对数级。三处 $\gcd$ 条件由本侧处理。跨侧不同素数的任意配对互素性由独立随机染色实施，按角色限定颜色后取期望，代价至多固定常数。这样的扩展不再需要在第二次平方后的全体 $c$ 上保留素性。

按线性组合先在原始素数权上处理 $K_v$ 到 $M_v$ 的差，再对 (2) 及 $\mathcal B$ 逐项应用上述结论，最后按 $1/j$ 求和即得 (1)。所有严格指数余量可同时容纳二进分盒和平滑损失。例子取近端三颗指数 $(.323,.048,.041)$ 或远端 $(.269,.056,.050)$，各留极小固定邻域。它们均满足 $w(P)+3w(q)<\delta<d+3w(r)$。按 [direct §1.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md)，再插入一颗不小于 $r$ 的普通素数必在第四位失败，尾部只余上筛，$A_v<0$ 且有正的归一化调和质量。这两个例子只说明所选区域非空。

**界限。** (1) 直接控制的是全体素数和。它没有要求全体素数基线预先良好，也没有对 $N$ 取平均。大标记超过 $T-\zeta$ 后，二列中的 $u<a$ 会失效；更高总模数、不同因数型及整题的反射扣款尚未解决。
