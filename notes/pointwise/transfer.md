# 三个自由因子的逐点估计与一族四次椭圆曲线

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待独立审核

[原跨模稿](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) · [三列 Poisson 变换](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) · [有限检查](transfer_check.py)

## 1. 结果和适用范围

给定任一充分大偶数 $N$，取近端窗口 $I=(\lfloor H/4\rfloor,\lfloor H/2\rfloor]$，$H\asymp N^x$，首先取 $x=.817$。对平方自由奇数 $q$ 且 $(q,N)=1$，令
$$
 M_q(m)=\prod_{p\mid q}1_{p\nmid m}
      \left(1_{m\equiv N\bmod p}-\frac1{p-1}\right).
$$
这里和下文涉及素数的乘积仅遍历素数。$W_i$ 为 [Triple (T1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) 中的光滑紧支权，$U_1U_2U_3\asymp H$。本稿针对
$$
 \sum_{q\in\mathcal Q}
 \left|\sum_{n_1n_2n_3\in I}
       M_q(n_1n_2n_3)\prod_{i=1}^3 W_i(n_i/U_i)\right|
                   \ll HN^{-\nu}                                      \tag{1}
$$
给出新的充分条件，$\nu>0$ 固定。使用三列变换、[原跨模稿 §3.1–3.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 的公共素数相关界及下述椭圆曲线输入。可任意截取所列模数，允许各模数独立的相位。不对 $N$ 平均。硬端点可先向内光滑至厚度 $H N^{-\epsilon}$，由 $m<N$ 时 $\sum_{q\le N}|M_q(m)|\ll N^{o(1)}$ 和约数界支付；同样可以在各自由变量处光滑化硬截断，要求每列长度有固定正幂。

**一个实际分母族。** 取九个不同素因子的降序指数在下列中心各自的 $10^{-6}$ 邻域内，指数以 $N$ 为底。
$$
 .253120,\ .043700,\ .030300,\ .030000,\ .028000,\
 .026000,\ .025300,\ .019350,\ .019330 .
$$
乘积指数中心为 $.475100$。这族满足 (1)。此前 [cross §8](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 给出的另一个实例中心为 $.47350$。两族支撑不同。本稿不声称覆盖中间全部模数，也未估计三颗**真素数**的对应和。

这些分母出现在原单标记 Rosser 权中。第一颗是标记，其余八颗是普通筛素数，所有偶前缀乘末素数平方的指数均小于 $.4945$，最小余量 $.000020$。任一额外素数插到末素数之前后，第十个位置的前缀测试必失败，因原总指数加三倍最小指数大于 $.4945$。故允许的新增素数仅可作更小的后缀。原权 $c_q=-1/2$，投影权 $A_q=\sum_{q\mid n}c_n q/n$ 为 $-1/2$ 乘余级别的上 Rosser 筛均值，其绝对值 $\gg\mathfrak S(N)/\log N$，见 [direct §1.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/direct.md) 相同的首败前缀论证。每一段有固定正素数调和质量，排除整除 $N$ 的素数不影响极限。可检查 $7d-4x>.0576$，所以这族即使允许任意实数分解，也超出了 [Triple (T4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md)。

**最重要的新输入。** 下文第 2 节的四 Kloosterman 相关中，在每颗不同斜率的简单素数上，二维平均由 $O(p^{-1/2})$ 变为 $O(p^{-1})$。第 5 节在同一计数中处理复合模数上的所有斜率。只替换局部估计而沿用原格点的边界损失，尚不足以得到 (1)。

## 2. 由四个二阶 Kloosterman 和得到非常 $j$ 的曲线族

写 $\psi(s)=\exp(2\pi i s/p)$，
$$
 K(v)=p^{-1/2}\sum_{z\in\mathbb F_p^\times}\psi(z+v/z).
$$
此处允许 $v=0$，有 $K(0)=-1/\sqrt p$，并且 $K$ 实值。给定不同的 $\lambda,\lambda'\in\mathbb F_p^\times$，$p>3$，定义
$$
 A_\lambda(t)=\lambda-t,\quad
 B_\lambda(t)=\frac{1-t/\lambda}{t^2},\quad
 U_\lambda(x,t)=K(xA_\lambda(t))K(xB_\lambda(t)).
$$
则有一致界
$$
 \boxed{\quad
 \left|\frac1{p^2}\sum_{x,t\in\mathbb F_p^\times}
           U_\lambda(x,t)\overline{U_{\lambda'}(x,t)}\right|
                   \ll \frac1p .\quad}                               \tag{2}
$$
删去 $O(1)$ 个 $t$ 或把每个非零点上的 $K$ 换成 $K-1/(\sqrt p(p-1))$ 不影响结论，后者用 Weil 界即可。$\lambda=\lambda'$ 时只采用绝对常数界。

### 2.1 逐个 $t$ 的精确计算

先取 $a,b,c,d$ 非零，$a\ne b,\ c\ne d$。令 $\chi$ 为二次特征，$\chi(0)=0$，设
$$
 P_{a,b}(v)=(v-a-b)^2-4ab .
$$
对 $x\ne0$ 有
$$
 K(ax)K(bx)=p^{-1/2}\sum_{s\ne0}K\big(x(1+s)(a+b/s)\big).
$$
确实，在两个原始定义中把第二个变量取为第一个变量乘 $s$。若 $s\ne-1$，把第一个变量再乘 $1+s$；若 $s=-1$，原项正好等于 $-1/p$。映射 $s\mapsto(1+s)(a+b/s)$ 在 $v$ 的原像数为 $n_{a,b}(v)=1+\chi(P_{a,b}(v))$。特别地，在零点有两项。直接正交得
$$
 \sum_{x\bmod p}K(vx)K(wx)=
 \begin{cases}
 p\,1_{v=w}-1,&vw\ne0,\\
 0,&\text{恰一项为零},\\
 1,&v=w=0 .
 \end{cases}
$$
乘开两份，去掉 $x=0$，利用 $\sum_{v\ne0}n_{a,b}(v)=p-3$，得
$$
 \boxed{\quad
 \sum_{x\ne0}K(ax)K(bx)K(cx)K(dx)
 =\sum_{v\bmod p}\chi(P_{a,b}(v)P_{c,d}(v))
        -1-3/p-1/p^2 .\quad}                                        \tag{3}
$$
这一步并未把一般四次和逐个 $t$ 界成常数。

### 2.2 为什么可以再在 $t$ 上消去

取 $a=A_\lambda(t), b=B_\lambda(t), c=A_{\lambda'}(t), d=B_{\lambda'}(t)$。不符合 §2.1 条件的 $t$ 只有有界多个。将 $v$ 换成 $t^2 v$ 的坐标后，两个判别式的四个根在代数闭包内为
$$
 u_\pm=(\lambda-t)(t\pm s)^2,\qquad
 v_\pm=(\lambda'-t)(t\pm r)^2,\qquad
 s^2=1/\lambda,\quad r^2=1/\lambda'.
$$
两对内的根各自不同。跨对的两个三次多项式也不可能相同，否则单根、二重根或三重根结构强制 $\lambda=\lambda'$。故去掉有界多个 $t$ 后得到一族光滑首一四次曲线
$$
 E_t:\quad w^2=P_{a,b}(v)P_{c,d}(v).
$$
在无穷远有两个有理点，选其一为原点。其 $j$ 非常数。事实上交比
$$
  \frac{(u_+-v_+)(u_--v_-)}{(u_+-u_-)(v_+-v_-)}
$$
的分母在 $t=\lambda,\lambda'$ 都为零。要使分子在这两处同时为零，须有 $\lambda^2\lambda'=1$ 和 $(\lambda')^2\lambda=1$，与两者不同矛盾。因此交比至少有一处极点，Legendre 的 $j$ 函数也有极点。

用 [Fisher，Equidistribution theorems，第 5 节](https://www.numdam.org/article/AST_1995__228__69_0.pdf#page=11) 所述的 Deligne 估计，取函数域 $\mathbb F_p(t)$、$n=r_{\rm degree}=1$，得到
$$
 \left|\sum_{t\ {\rm good}}(p+1-\#E_t(\mathbb F_p))\right|\ll p .
$$
这里基曲线亏格零，坏纤维的几何个数按固定次数有统一上界，$p>3$ 时 Swan 项为零。再删有限多个好点也只花 $O(\sqrt p)$。式 (3) 中的特征和等于 $-1-(p+1-\#E_t)$。坏点逐点使用有界的四个 Kloosterman 和之积，总代价 $O(p)$，从而得到 (2)。这是在特征 $p$ 的函数域上逐个参数应用的估计，不依赖先固定有理数族后让 $p$ 趋向无穷。

## 3. 模数选择和两次平方

用大写 $B,C,U,Y$ 记尺度，$b,c,u,y$ 记整数。这里 $B$ 不指预算。按二进层取
$$
 q=b c u y,\quad b\asymp B,\quad c\asymp C,\quad u\asymp U,\quad y\asymp Y .
$$
允许 $u$ 为任意平方自由因子。要求 $q$ 平方自由，且每颗素数 $\ge N^{p_*}$。在第 1 节的例子中，$y,u,b$ 取最大的三颗，$c$ 为其余六颗的积。令
$$
 Q=BCUY=N^d,\quad V=UY,\quad N^s=V/B,\quad
 M=Q^3/N^x,\qquad R=CV^2/M=N^{x-2d+s},\quad
 D_1=(3d+s-2x)/2.
$$
此处和下文的等式忽略有界比例。用 $\ll_*$ 容许任意小固定幂损失，所有严格不等式要求固定余量。充分条件为
$$
 \begin{gathered}
 U\gg B,\quad Y\gg B R/U,\quad R\gg1,\quad B C U\ll Y,
 \qquad C U\sqrt{B R/U}\ll Y,\qquad B\sqrt C\ll R,\\
 4d-2x<s,\qquad
 N^{2D_1}\ll\min\left(N^{3p_*},\ R/(B U),\ C^{1/4}U^{1/2}\right).
 \tag{4}
 \end{gathered}
$$
这里 $\ll,\gg$ 作为条件时均要求有固定幂余量。为简洁只陈述 $D_1>0$。若 $D_1<0$ 可直接用首次完成。

依 [cross §2.1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md)，沿用其 $\mathcal K_q,L_w,F_p$ 及傅里叶归一化，取 $P_0=\pm N$。用 [Triple (T7)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) 的小频包 $T=1$，对 $(b,c,n,w\bmod b)$ 平方，$w=uy$，以 $v$ 表示第二份 $w$。此处 $n$ 为三份变换频率的乘积，长 $\ll_*M$。在 $n$ 上补光滑上包作 Poisson。首个零频费用为 $\ll_*N^{4d-2x} B/V$。一般非零频的平凡平均费用
$$
       N^{4d-2x}\sqrt{CV^2}/M=N^{D_1}.
$$
若 $g_0=(w,v)>1$，则频长降到 $\ll_*R/g_0$，周期降到 $CV^2/g_0$ 的量级。按 [Triple (T8)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/Triple.md) 累加扭曲公因子平方根只损约数幂。对固定 $w,g_0$，还要求 $v\equiv w\bmod b$，占比 $\ll_* 1/g_0+B/V$。故 $g_0>1$ 时费用至多 $\ll_* N^{D_1}(N^{-3p_*/2}+B/V)$，有幂余量。若 $g_0=1$，频率 $i$ 被 $wv$ 处素因子整除则对应核为零。若 $p\mid(c,i)$，按 cross 式 (4) 后的无扭曲公式，归一局部核为 $O(p^{-1/2}(1+p1_{w^3=v^3\bmod p}))$。对 $v$ 的平均费用为 $O(p^{-1/2})$，因为 $bp\le b c\ll V$；累加 $p\mid i$ 及其余扭曲公因子，再付 $O_*(1/p)$。于是只留 $i$ 与 $cwv$ 互素的情形。

固定 $b,c,u$，只须将 [cross (6)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 的归一平均 $\mathcal B$ 估至 $|\mathcal B|^2\ll_* N^{-2D_1-\nu_1}$。其求和变量为 $v,y,i$，$v\asymp V,\ y\asymp Y,\ 0<|i|\ll_*R$，约束 $v\equiv uy\bmod b$，核为
$$
 L_{uy}\!\left(-\frac{P_0 v}{b^3 c^2 i}\right)
 L_v\!\left(\frac{P_0 u y}{b^3 c^2 i}\right)
 \prod_{p\mid c} F_p\!\left(\frac{D_p v}{(u y)^2 i},
                            \frac{D_p u y}{v^2 i}\right),
 \qquad D_p=\frac{P_0}{b^3(c/p)^2}.
$$
另有平滑权和任意逐行有界的 $y$ 权、$v$ 权，归一因子 $B/(Y V R)$。余下单位条件与 cross 相同。先对 $(v,i/y\bmod v)$ 作 Cauchy，非单位标签处把 $L_v$ 延拓为零，平方内补齐所有标签，再把 $v$ 支撑补成光滑上包，见 cross §8.1。第二份 $y,i$ 写成 $z,j$。展开后系数为
$$
            O_*\big(B^2/(Y^2 R^2)\big),\qquad v\mid y j-z i.
$$
保留 $(i,cuy)=(j,cuz)=1$ 和 $(v,bcuyz)=1$，不再要求 $(ij,v)=1$。若 $y j=z i$，因已约分必有 $y=z,i=j$，代价 $\ll_* BU/R$。以下令
$$
        g=(y,z),\quad y=g a,\ z=g a',\quad
        h v=a j-a'i\ne0 .                                            \tag{5}
$$

## 4. 染色分离、斜率格与短条

在二进层令
$$
 g\asymp G,\quad Y_0=Y/G,\quad \max(|i|,|j|)\asymp T=R/L,\qquad
 |h|\asymp H_0=T/(U G J),\qquad L,J\ge1,
$$
允许 $\ll_*$ 中的小幂伸缩。由 $h\ne0$ 知 $G\ll_*R/U$，故 $Y_0\gg B$。固定 $h$，必有 $(h,a a')=1$，反过来在已保留 $(i,a)=(j,a')=1$ 后，(5) 自动保证 $(v,a a')=1$。$a\equiv a'\bmod b$，又 $v\equiv ug a\bmod b$。用
$$
 A=b|h|,\qquad
 a'\equiv\theta a\bmod A,\quad \theta\equiv1\bmod b,\qquad
 j\equiv \theta i+ug h\bmod A .                                    \tag{6}
$$
两式等价于 (5) 的整数性及原来的剩余类条件。$(\theta,A)=1$。这里不要求 $b$ 与 $h$ 互素。

为去掉交叉互素条件 $(i,a)=1$，把每颗素数独立等概率染成红、蓝，要求 $i$ 的所有素因子为红、$a$ 的为蓝，乘 $2^{\omega(|i|)+\omega(a)}$ 再取期望，恰得原条件。对 $j,a'$ 另用独立染色。代价 $\ll_*1$，此后只用有界行权与列权。所有局部相位均先在原互素支撑上按 (5) 改写。固定染色不受行求和的余类扩张影响，因为行权在扩张前已由 Cauchy 移出。本步避免再按相应的 Möbius 约数分层。

定义整数
$$
 k=(j-i-ug h)/b,\qquad k\equiv ((\theta-1)/b)i\bmod |h| .
$$
先删 $k=0$。确实 $a\ne a'$，否则二者互素且相等，只能等于 1，违背 $Y_0\gg B$。此时 $h\mid (a-a')i$，故固定行及 $i$ 后只有约数个 $h$，进而 $j,v$ 确定。行数 $\ll Y_0^2/B$，再计 $O(G)$ 个 $g$ 和 $O(T)$ 个 $i$，总费用 $\ll_* B/(G R L)$。这里用的是 $k=0$ 这一项本身的绝对估计。

沿用 [cross (14)–(16)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 的行投影。把每个 $\theta$ 的行盒分成 $O(J^2)$ 个长、宽 $\ll Y_0/J$ 的小方盒，中心 $(a_0,a'_0)$。候选列在短条
$$
       |a_0 j-a'_0 i|\ll Y_0 T/J.
$$
因 $(6)$，总数 $\ll M_*$，其中
$$
 M_*=T(1+T/(A J))\asymp T U G/B .
$$
把 $v=(a j-a'i)/h$ 代入平滑权，对归一行盒的导数只付 $\ll_*1$，因为 $T Y_0/(|h| V J)\ll1$。故可将平滑权按行坐标 Fourier 分离，总代价 $\ll_*1$。任何一份原筛模数权现在只影响行，不再影响列。

为说明行投影费用，令 $Z_0$ 为与 $A$ 互素的模数，$\ell_\theta$ 为格 $a'\equiv\theta a\bmod A$ 的最短非零向量长度，用上确界范数。一个小方盒内，行落在模 $Z_0$ 给定有序对下的数目至多
$$
 \ll \frac{Y_0^2}{J^2 A Z_0^2}\Delta_\theta,\qquad
 \Delta_\theta=1+\frac{A J Z_0}{Y_0\ell_\theta}
                         +\frac{A J^2 Z_0^2}{Y_0^2}.
$$
这是最短向量计数，因为两点的差属于 $Z_0$ 乘原格。以 $|h|$ 为分母对 $\theta$ 作平均，缺失类补零。按原稿 (14)，
$\mathbb E_\theta \ell_\theta^{-1}\ll_* 1/|h|+1/\sqrt A$；可直接枚举长度 $\le M_0\ll\sqrt A$ 的非零格向量，先用 $a'\equiv a\bmod b$，再付 $(a,h)$ 种 $\theta$，得到 $\#\{\theta:\ell_\theta\le M_0\}\ll_*M_0(1+M_0/B)$。于是
$$
 \frac{\sqrt{\mathbb E_\theta\Delta_\theta}}{J}
 \ll_* \frac1J+\frac{\sqrt A\, Z_0}{Y_0}
                       +\sqrt{\frac{B Z_0}{J Y_0}}.                  \tag{7}
$$

## 5. 公共素数与简单素数同时落入坏类的费用

置 $f_c=(h,c), f_u=(h,u), c'=c/f_c, u'=u/f_u, Z_0=c'u'$。于是 $(Z_0,A)=1$。固定行盒，令 $t=a'/a$ 为局部变量。

### 5.1 行、列各留哪些因子

* 在 $p\mid a$ 上，$v/i\equiv-a'/h\bmod p$。在 $p\mid a'$ 上，$v/j\equiv a/h\bmod p$。这些核均可并入行权。
* 对 $p\mid g f_c f_u$，因 $i,j$ 在 $p$ 处均为单位，给出 $j/i\bmod p^{1+\operatorname{ord}_p h}$ 即可在行确定后算出 $v/i,\ v/j\bmod p$。模 $p^{\operatorname{ord}_p h}$ 的部分在 (6) 已给定，故仅付 $p$ 个标签。这也涵盖 $p\nmid v$ 的要求。在 $p\mid f_c$ 处另给 $i\bmod p$，即可算出 $F_p$ 的两个输入。标签共至多 $g f_c^2 f_u$ 种，均只由列和已固定参数决定。注意 $p\mid u$ 的核只用比值。
* $p\mid c'$ 时留下 [cross (9)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 所列的两份 $F_p$，遇非单位则作零延拓。具体地令 $V_0=(j-ti)/h$，其两份输入分别为
$$
 \left(\frac{D V_0}{a i},\frac{D (ug)^3}{a i V_0^2}\right),\qquad
 \left(\frac{D V_0}{a j t^2},\frac{D (ug)^3 t}{a j V_0^2}\right),
 \qquad D=D_p/(u g)^2.
$$
由原稿第 3 节的局部论证，固定第一列 $(i,j)$ 后，除模 $p$ 有界个有序对 $(i',j')$ 外，两列的归一行平均内积是 $O(p^{-1/2})$。此处保留该稿的层论前提。
* 对每颗 $p\mid u'$，$L_{uy}$ 与 $L_{uz}$ 两个局部二阶核的输入为
$$
   x(\lambda-t),\qquad x(1-t/\lambda)/t^2,\qquad
   x=-P_0/(b^3c^2g^2(u/p)^2h a),\quad\lambda=j/i.
$$
因 $x$ 在单位上作双射，式 (2) 给出两列的归一行平均内积 $O(1/p)$，唯一须排除的情形为 $i j'\equiv j i'\bmod p$。若 $v$ 不为单位，恰有 $t=\lambda$；局部延拓不改变此估计。

### 5.2 有序对与斜率同时受限时的计数

在同标签的列集合 $\mathcal I$ 中固定 $(i,j)$。设 $m\mid c'$ 的每颗素因子都落入上文 $F_p$ 的例外点。于是至多 $N^{o(1)}$ 种选择下第二列 $(i',j')$ 在模 $m$ 被固定。它在模 $f_c$ 也被固定，因同标签给出 $i'\bmod f_c$ 以及 $j'/i'\bmod f_c$。令 $D=m f_c$。单独计第一坐标，再按短条和 (6) 计第二坐标，候选数
$$
       \ll_* (1+T/D)(1+T/(A J))=M_*\,O_*(1/D+1/T).                 \tag{8}
$$
更强地，设 $n\mid u'$ 且 $i j'\equiv j i'\bmod n$，包括 $n=1$，则有
$$
           \boxed{\qquad \ll_* 1+\frac{M_*}{D n} .\qquad}           \tag{9}
$$

令 $\lambda=j/i\bmod n,\ n_1=(n,\lambda-1),\ n_0=n/n_1$。由 $(b,n)=1$，
$$
 k'=(j'-i'-ug h)/b\equiv ((\lambda-1)/b)i'\bmod n .
$$
所以 $n_1\mid k'$；固定 $k'$ 后 $i'$ 在模 $n_0$ 只取一个类。令 $\ell$ 是由 (6) 与 $f_c$ 上的固定标签给出的剩余类，使
$$
       k'\equiv\ell\, i'\pmod{|h| f_c}.
$$
确实 (6) 给出模 $|h|$ 的条件；若 $p\mid f_c$，则 $p\nmid b$，在 $p^{1+\operatorname{ord}_p h}$ 上用 $j'/i'$ 的标签和 $u g h/i'$。后项只需 $i'\bmod p$。令 $d_0=(\ell,|h| f_c)$，则 $n_1 d_0\mid k'$。$k'$ 还在模 $D$ 落入一个固定类。写 $s_0=|a'_0/a_0-1|+1/J$。短条给 $|k'|\ll T s_0/B$，用到 $|u g h|\ll T/J$。固定 $k'$ 后 $i'$ 的区间长度 $\ll T/(J s_0)$，并且在模 $m n_0 |h| f_c/d_0$ 只取一个类，因为 $m,n_0,|h| f_c$ 两两互素。故候选数至多
$$
 \#\{k'\}
     + O\left(\#\{k'\}\frac{T d_0}{J s_0\,m n_0 |h| f_c}\right).
$$
首项按 $n_1 D$ 取类，至多 $O(1+T s_0/(B n_1 D))$，由 $n_0\le u\ll UG$ 足够。第二项用 $k'\ne0$，以 $O(T s_0/(B n_1 d_0))$ 代替其计数，便得 (9)。如果不先拆出 $k'=0$，这一步会出现额外的边界项。

### 5.3 费用合计

令 $K_{ij}$ 为第 5.1 节留下的局部列函数的乘积。以行剩余类 $(a,a')\bmod Z_0$ 作归一均值。平方展开，按例外点的素数之积 $m$ 与斜率相同的素数之积 $n$ 分组，用 (9) 乘 $\sqrt m\,n$，得
$$
 \mathbb E\left|\sum_{(i,j)\in\mathcal I}\gamma_{ij}K_{ij}\right|^2
 \ll_*
 (c')^{-1/2}(u')^{-1}|\mathcal I| M_*\,P,\qquad
 P=\frac1{f_c}+\frac{u'\sqrt{c'}}{M_*}.            \tag{10}
$$
其中 $|\gamma_{ij}|\ll_*1$。这里由 $n\le u',\ m\le c'$ 即可。

在每个盒里先按标签 Cauchy，移除已知行权，用行投影和 (10) 完成剩余类，最后使用 $\sum|\mathcal I|\ll M_*$。按 $O(J^2)$ 个方盒及至多 $|h|$ 个 $\theta$ 汇总，非负模方和至多
$$
 \ll_* G f_c^2 f_u \frac{Y_0^2}{B}
             (c')^{-1/2}(u')^{-1} M_*^2 P\,\mathbb E_\theta\Delta_\theta .
$$
实际行数至多 $O(Y_0^2/B)$。再用 Cauchy 得到线性和。按 $O(G)$ 个 $g$ 和 $O(H_0/(f_c f_u))$ 个 $h$ 相加，乘回 $B^2/(Y^2 R^2)$，这一档对 $|\mathcal B|^2$ 的贡献至多
$$
    \ll_* \frac{C^{-1/4} U^{-1/2}}{\sqrt G L^2 J}
                f_c^{1/4}\sqrt{P\,\mathbb E_\theta\Delta_\theta}.
$$
这里 $G$ 的幂来自 $Y_0=Y/G$、行标签、$H_0=T/(U G J)$ 以及 $M_*\asymp T U G/B$。$f_u$ 的费用恰抵消。由 (7) 和 (4)，
$$
 \begin{aligned}
  J^{-1}\sqrt{\mathbb E_\theta\Delta_\theta}
   &\ll_*1+\sqrt G\,\frac{\sqrt{B R/U}\ C U}{Y}
                    +\sqrt G\,\sqrt{B C U/Y}\ll_*\sqrt G ,\\
  f_c^{1/4}\sqrt P
   &\ll 1+C^{1/4}\sqrt{B/T}
                  \ll 1+\sqrt L .
 \end{aligned}
$$
固定 $f_c,f_u$ 的个数至多约数损失。连同第二次平方的对角和 $k=0$ 支，得到
$$
  \boxed{\quad |\mathcal B|^2\ll_* B U/R+C^{-1/4}U^{-1/2}.\quad}     \tag{11}
$$
条件 (4) 使得 $N^{D_1}|\mathcal B|$ 省固定幂；回到首次 Cauchy，连同第 3 节的其余项得到 (1)。

## 6. 范围、文献与复算

上述例子有 $s=.26652,\ d=.47510,\ \log_N R=.13332$。在中心点，$2D_1=.05782$。新式 (11) 两项的节省分别为 $.05932$ 和 $.058845$。若把 $u$ 处的 (2) 换回原有的 $O(p^{-1/2})$，即使忽略所有边界损失，后一项的节省也只有 $.04792$，无法闭合这一格。对中心各放宽百万分之一，[程序](transfer_check.py) 检验 512 个顶点，最小的首对角余量为 $.000085$，反复素因子余量为 $.000145$，(11) 两项余量至少 $.001453,.000999$。各条件在该盒内线性。光滑化参数必须取得比这些固定余量小得多。

在非空修正因子至少 $N^{.019329}$ 的本族，可按 [hyper 附录 E.1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/hyper.md) 换回整数中心核，参见 cross 第 1 节。这里不把它误用于任意含小素数的模数。若在三列外另固定 $e$，以 $X/e$ 作为乘积尺度且保持近端窗口相对宽度，则可按 [cross §8.3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/cross.md) 换底为 $N^\vartheta$，各指数盒和 $p_*$ 一同乘 $\vartheta$，要求 $x-\log_N e\ge .817\vartheta$。本稿没有证明把三列均换成真素数后仍有 (1)。

本轮另审查了 [Aquila 12 月 12 日中点窗稿，定理 1](https://hexagonmath.org/pdf/2612.01320v1#page=1) 和 [Li 的多重权稿 v2](https://arxiv.org/pdf/2611.29075#page=2)。前者窗口指数为 $.955285$，后者关于大模数的结果使用固定剩余类。两者都不能直接处理这里的短窗和变动大目标。第 2 节使用的是经典函数域 Deligne 界，未把新预印本的极限指数直接移植到本题。

运行 `python -I -B -X utf8 transfer_check.py`。用整系数在分圆环中验证 4590 个 Kloosterman 四次积等式，含 226 个有限根碰撞，另查 810 个交比极点条件和 3224 个同余及伸缩恒等式。脚本不核验层论、解析渐近或逐偶数下界。
