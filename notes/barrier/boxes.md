# 最小素因子标记下，两组乘积区间的消去

2026 年 12 月 15 日 · 独立推导，适用于[逐窗口比较](uniform.md)中的指定余类

## 1　结论和适用范围

取充分大的偶数 $N$ 和原题中任一合法窗口。沿用 [uniform.md §1](uniform.md) 中的 $I=(l,R], W=R-l, Z=\log N,\ H=N^h,\ R=N^x,\ L=\lfloor N^\ell\rfloor,\ D=\lfloor N^\delta\rfloor$。有 $W\asymp H,\ l\asymp R,\ l\ge(R-1)/2,\ N-m\asymp N$（$m\in I$）。近端 $R\le H$，$h\ge.817,\ x\le h,\ x=h+O(1/Z),\ (\ell,\delta)=(.40849,.4945)$。远端 $R>H$，$.87125\le h<x\le1,\ (\ell,\delta)=(.37124,.498)$。考虑
$$
 F(m)=\sum_{\substack{L<v\le D,\ v\ {\rm squarefree}\\ (v,N)=1}}
 a_v\prod_{p\mid v,\ p\ {\rm prime}}(1_{p\mid N-m}-1/p),\qquad |a_v|\le1+\log D .
$$
取 $P=R^{1/3},\ Y=P/4$。同[分离权 §5](separated.md)，令 $\phi(d)=\Phi(d/Y)$，其中 $0\le\Phi\le1$，在 $[0,1]$ 为 1，在 $[2,\infty)$ 为 0，$u=1-\phi$。写
$$
 H_0=\log Z,\qquad z=N^{1/H_0^2},\qquad \theta=H_0^2/Z,\qquad
 w(n)=\prod_{p\mid n,\ p\ {\rm prime}}\omega_p,\quad
 \omega_p=\begin{cases}0&p\le z,\\1-p^{-\theta}&p>z.\end{cases}
$$
每颗素数只取一次。

**本文只选一颗标记。** 若 $m$ 有素因子 $\le P$，令 $p_*(m)$ 为其中最小者。对 $d\mid m$，有标记且 $p_*\mid d$ 时置 $J_m(d)=\phi(d/p_*)$，其余情况一律置零。定义
$$
 K_*(a,b)=1+J_{ab}(a)-J_{ab}(b),\qquad
 \mathcal B(\mathcal A)=\sum_{\substack{ab\in I\\ a\in\mathcal A}}
 \mu(a)w(a)w(b)u(a)u(b) K_*(a,b)\log(ab)F(ab).
$$
取有序正整数对，允许 $(a,b)>1$。$0\le K_*\le2$。这与 [separated.md (13)](separated.md) 中对所有标记平均的权不同。两种权加总后都可比较真素数，**不允许互换其受限部分和**。

下面的闭区间以 $R$ 为底给出指数。一个 $a$ 入选当且仅当它在所列区间中，且有一个**合数约数** $g\mid a$ 在同一行的约数区间中。若有多个，定义 $g(a)$ 为数值最小的合格约数，每个 $a$ 只计一次。

|集合|$\log_R a$|$\log_R g$|窗口限制|
|---|---|---|---|
|$\mathcal A_1$|$[.397,.435]$|$[.125,.127]$|全部合法窗口|
|$\mathcal A_2$|$[.499,.501]$|$[.166,.168]$|$h\ge.87,\ x\le h+.001$|

对每个固定 $A>0$，在各自行的适用范围内，
$$
 \mathcal B(\mathcal A_i)\ll_A W/Z^A . \tag{1}
$$
因此令 $\mathcal E$ 为当前窗口适用各行的并集，得到
$$
 \boxed{\displaystyle
 \sum_{p\in I,\ p\ {\rm prime}}(\log p)F(p)
 =\tfrac12\mathcal B(\mathbb N_{>0}\setminus\mathcal E)+O_A(W/Z^A).} \tag{2}
$$
这里仅去掉 $\mu$ 所在一侧符合条件的有序分解。交换两侧一般会改变系数。第二行经过平方根附近，但不包含全部平衡分解，也未处理远端 $x=1+o(1),\ h=.87125+o(1)$ 时的平方根区间。未得其余部分的带符号下界。

## 2　先证明最小标记的独立恒等式

令 $H_\phi(m)=\sum_{d\mid m}\mu(d)\phi(d)$。对平方自由 $m\in I$ 有
$$
 \frac12\sum_{ab=m}\mu(a)u(a)u(b)K_*(a,b)=1_{m\ {\rm prime}}-H_\phi(m). \tag{3}
$$
确实，$m>4Y^2$ 故 $\phi(a)\phi(b)=0$。由 $\mu(a)=\mu(m)\mu(b)$ 及 $\sum_{a\mid m}\mu(a)=0$，不带标记的基项为
$$
 \sum_{ab=m}\mu(a)u(a)u(b)=-(1+\mu(m))H_\phi(m).
$$
若有标记，写 $p=p_*(m),\ n=m/p$。有 $n>l/P>4Y^2$。标记差项换序后为
$$
 \begin{aligned}
 &(1-\mu(m))\sum_{ab=m,\ p\mid a}\mu(a)u(a)u(b)\phi(a/p)\\
 &\quad=-(1-\mu(m))\sum_{d\mid n}\mu(d)(\phi(d)-\phi(pd))
 =-(1-\mu(m))H_\phi(m).
 \end{aligned}
$$
这里 $d=a/p$，$\phi(d)\phi(n/d)=0$，并且 $\phi(pd)\ne0$ 推出 $d<2Y/p\le Y$。平方自由性保证 $p\nmid n$。此时 $m$ 只能是合数。若没有标记，则所有素因子都大于 $P$，三颗乘积超过 $R$。无标记半素数满足 $\mu(m)=1$，仅基项就等于 $-2H_\phi$。窗口素数满足 $H_\phi=1$，基项为零。合并即为 (3)。

## 3　平方因子和短展开

按约数展开有 $|F(m)|\ll Z^2\tau(N-m)$。对固定 $i,j$ 有
$$
 \sum_{m\in I}\tau(m)^i\tau(N-m)^j\ll_{i,j} W Z^{O_{i,j}(1)}. \tag{4}
$$
可用 Cauchy 及 [Shiu 的模 1 估计](https://arxiv.org/pdf/2508.17217#page=2)。也可直接将 $n\le N$ 的素因子按重数计，先剥离 $>N^{.1}$ 的至多十颗，其余按序贪心装成乘积 $\le N^{.1}$ 的至多 21 组。任意相邻两组之积超过 $N^{.1}$。取约数个数最多的一组，有 $\tau(n)^k\ll_k\sum_{d\mid n,\ d\le N^{.1}}\tau(d)^{21k}$。逐个 $d$ 计 $O(W/d)$ 个倍数，最后用 $\sum_{d\le N}\tau(d)^j/d\le\prod_{p\le N}(1+O_j(1/p))\ll_j Z^{O_j(1)}$。

对 $m=ab$ 平方自由时 $w(a)w(b)=w(m)$。若 $m$ 不平方自由而 $w(a)w(b)$ 或 $w(m)$ 非零，则 $m$ 含某个 $p>z$ 的平方。此类数至多 $O(W/z+\sqrt R)$，乘回约数和系数后由 (4) 和 Cauchy 仍为 $O_A(W/Z^A)$。这同时处理 $a,b$ 有公因子的代价。窗口素数上 $1-w(p)\le\exp(-.81 H_0^2)$。因此 (3) 乘回对数和 $F$ 后，只需证明 $w(m)H_\phi(m)$ 项可忽略，就能先得到不删任何区间的 (2)。

下文固定 $\epsilon=.0001$，按
$$
 w(n)=\sum_{c\mid n}z_c,\qquad z_c=\mu^2(c)\prod_{p\mid c}(\omega_p-1)
$$
展开。因 $|\omega_p-1|\le e p^{-\theta}$，有
$$
 \sum_{\substack{c\mid n\\c>N^\epsilon}}|z_c|
 \le e^{-\epsilon H_0^2}(1+e)^{\omega(n)}
 \le e^{-\epsilon H_0^2}\tau(n)^2, \tag{5}
$$
其中 $\omega(n)$ 是不同素因子数。由 (4)，在 $w(m)H_\phi(m)$ 或 $\mathcal B$ 中的 $w(b)$ 使用此截断，总误差都是 $O_A(W/Z^A)$。

在 $w(m)H_\phi(m)$ 中按最小公倍数合并，步长 $d\le2YN^\epsilon<L$，系数及重数为 $N^{o(1)}$。每个 $v>L$ 平方自由，沿 $d\mid m$ 的完整均值为零，因为 $\sum_{s\mid v,\,(s,d)=1}\mu(v/s)=\mu(v)1_{v\mid d}=0$。展开同余、计边界并对对数分部求和，余项总计 $\ll N^{o(1)}DYN^\epsilon$，指数减去 $h$ 至多 $.498+1/3+.0001-.87125<-.039$（远端），近端至多 $.4945+.0001-2(.817)/3<-.05$。这证得未删区间的 (2)。

## 4　为什么所选区间不再限制另一侧

当 $a\in\mathcal A_i$，因 $g$ 为合数，$p_*(ab)\le P^-(g)\le\sqrt g$。第一行有 $p_*\le R^{.0635}$，而 $\min(a,b)\gg R^{.397}$。第二行有 $p_*\le R^{.084}$，而 $\min(a,b)\gg R^{.499}$。两行都有
$$
 \min(a,b)>2Yp_*,\qquad u(a)=u(b)=K_*(a,b)=1.
$$
即使 $b$ 含更小的素数，这些关系也不变。故可以对 $w(b)$ 单独用 (5)。余下的和为
$$
 \sum_{m\in I}(\log m)F(m)\sum_{g,d:\ d\mid m}\beta_{g,d},\quad
 \beta_{g,d}=\sum_{\substack{a\in\mathcal A_i,\ g(a)=g\\
                    c\le N^\epsilon,\ ac=d}}\mu(a)w(a)z_c . \tag{6}
$$
这里 $g\mid d$ 且 $|\beta_{g,d}|\le\tau(d)$。$c$ 是 $b$ 的约数，步长是乘积 $ac$，不用最小公倍数。不要求 $(c,g)=1$、$(a,c)=1$ 或 $d$ 平方自由。每个 $d$ 至多属于 $\tau(d)$ 个 $g$。约数选择只依赖 $a$，使 (6) 的系数不依赖 $m$。

## 5　按公因子分组的逆元估计

本节给出 (6) 的估计。写 $\ll_*$ 表示允许乘 $N^{o(1)}$。对 $g\asymp G,d\asymp U$ 作二进分段，设 $\rho=\log_N G,\ u_0=\log_N U$。对窗口两端在长度 $WN^{-\epsilon}$ 内做光滑过渡。先用 $F$ 的点值界及 (6) 每个 $m$ 的约数重数界，费用 $\ll_*WN^{-\epsilon}$。记含 $\log m$ 的光滑权为 $\psi$，支撑在 $[l,R]$，导数满足 $\psi^{(j)}\ll_j Z(N^\epsilon/W)^j$。

展开
$$
 F(m)=\sum_{\substack{s\mid N-m\\s\le D}}b_s,\qquad
 b_s=\sum_{\substack{L<v\le D\\s\mid v}} a_v\mu(v/s)s/v,
$$
不允许的 $a_v$ 补零。于是 $|b_s|\ll Z^2$，且 $(s,N)=1$ 才有贡献。条件 $d\mid m$ 使 $(s,d)=1$。零频先按 $v$ 合并，同第 3 节的均值公式，但这里 $d$ 可能大于 $L$。用 $\sum_{g\mid d}|\beta_{g,d}|\le\tau(d)^2$ 得总费用
$$
 \ll_* W\sum_{v>L}\frac1{v^2}\sum_{j\le N/v}1/j\ll_* W/L .
$$
非零频按 $s\asymp V$ 分段。令 $e(t)=\exp(2\pi \mathrm i t)$，$e_Q(t)=e(t/Q)$。对步长 $d$ 和模数 $s$ 用一维 Poisson 与逆元互反，每个非零频 $j$ 对应
$$
 \frac1{ds}\int\psi(t)
 e\!\left(-\frac{jN\bar s}d+\frac{j(N-t)}{ds}\right)dt .
$$
分部积分后只需 $1\le |j|\ll UVN^{2\epsilon}/W$，尾部可小于任意固定负幂。该范围非空时有 $U\gg W/(DN^{2\epsilon})$。

固定 $j,t$，把 $U/d,V/s$ 分别吸入系数。记
$$
 \Sigma=\sum_{g\asymp G}\sum_{s\asymp V}\frac{Vb_s}s
 \sum_{\substack{d\asymp U\\(d,s)=1}}\frac{U\beta_{g,d}}d
 e\!\left(-\frac{jN\bar s}d+\frac{j(N-t)}{ds}\right).
$$
令
$$
 J=\left\lceil 1+\frac{|j|N}{UV}\right\rceil\ll N^{1-h+2\epsilon}.
$$
把 $d$ 轴分成 $J$ 个等宽箱。对每个 $g$、箱和 $s$ 的外层用一次 Cauchy，$s$ 系数的平方和连同 $g$ 和箱的重数至多 $\ll_* GJV$。内层平方展开时保留同一 $g$ 同一箱中的 $d,d'$，$s$ 可扩至整个二进段，只保留 $(s,[d,d'])=1$。两个连续相位之差
$$
 \frac{j(N-t)}{s}(1/d-1/d')
$$
在该段上总变差 $O(1)$。故由分部求和只需控制子段上的逆元和。写
$$
 d=g k x_1,\quad d'=g k x_2,\quad (x_1,x_2)=1,\qquad
 Q=[d,d']=g k x_1x_2,\qquad A_0=jN(x_1-x_2).
$$
取 $k=(d,d')/g$。相位为 $e_Q(A_0\bar s)$。对 $d=d'$ 直接计 $O(V)$。对不同 $d,d'$ 模 $Q$ 完成，用 Ramanujan 和及 [Weil 的合数模界，Pascadi 引理 2.4](https://arxiv.org/pdf/2611.34917#page=7)，得到
$$
 \left|\sum_{\substack{s\in\text{子段}\\(s,Q)=1}} e_Q(A_0\bar s)\right|
 \ll_*\ V\frac{(Q,A_0)}Q+\sqrt{Q(Q,A_0)} . \tag{7}
$$
这里对非零加法频率只多付一份调和和，使用的是允许合数模、非单位参数的界。具体地，长度 $O(V)$ 的子段在零频给出系数 $O(V/Q)$，对应的 Ramanujan 和至多 $(Q,A_0)$。非零频用代表元 $0<|b|\le Q/2$，系数 $O(1/|b|)$，完整和至多 $\tau(Q)\sqrt{Q(Q,A_0,b)}$。

**完整均值及对角。** 设 $r=d/(d,jN)$。分数 $jN/d-jN/d'$ 约分后的分母至少为 $r/(r,d')$。所以
$$
 \sum_{d,d'\asymp U}\frac{(Q,A_0)}Q
 \le \sum_{d\asymp U}\frac1r\sum_{d'\asymp U}(r,d')
 \ll_* U .
$$
末步用 $\sum_{d\asymp U}(d,jN)\ll U\tau(|j|N)$。每个 $(d,d')$ 只会重复至多 $\tau(d)$ 个 $g$，故 (7) 第一项总和与 $d=d'$ 的直接计数合计 $\ll_* VU$。

**不同步长的非零完成频率。** 此处需要保留 $g$ 的平均，直接用 $(Q,A_0)\le(d,d')(d,jN)(d',jN)$ 会丢掉改进。由 $(x_1x_2,x_1-x_2)=1$ 和 $Q=dd'/(gk)$ 得
$$
 Q(Q,A_0)\le \frac{dd'}g\,(g,jN(x_1-x_2))(x_1,jN)(x_2,jN). \tag{8}
$$
没有假定 $g,k,x_1x_2$ 两两互素。对给定 $k,x_1\ne x_2$，用
$$
 \sum_{g\asymp G}\sqrt{(g,jN(x_1-x_2))}\ll_* G
$$
即可。确实，非零参数的绝对值至多是 $N$ 的固定幂，用其约数和放宽该和。放大 $g$ 的取值范围前，先保留同箱所需条件
$$
 x_i\ll U/(Gk),\qquad 0<|x_1-x_2|\ll U/(GkJ).
$$
固定 $x_1$ 后，$x_2$ 至多 $O(U/(GkJ))$ 个，不再有 $+1$，因为排除了相等。用几何平均不超过算术平均及 $\sum_{n\le M}(n,jN)\le M\tau(|j|N)$，可得
$$
 \sum_{\substack{g,\ \text{箱}\\ d\ne d'\ \text{同箱}\\g\mid d,\ g\mid d'}}
 \sqrt{Q(Q,A_0)}
 \ll_* \frac U{\sqrt G}\,G\sum_{k\ge1}\frac{U^2}{G^2 k^2 J}
 \ll_* \frac{U^3}{G^{3/2}J}.
$$
任意固定 $g,k,x_1,x_2$ 至多对应一个箱。于是
$$
 |\Sigma|^2\ll_* GJV\left(VU+\frac{U^3}{G^{3/2}J}\right).
$$
乘回积分和 $1/(UV)$，再按非零 $j$ 个数求和，除以 $W$ 后每盒费用至多
$$
 \ll_* \frac{UV}{W}N^{2\epsilon}
 \left(\sqrt{\frac{GN^{1-h+2\epsilon}}U}
       +\sqrt{\frac U{V\sqrt G}}\right). \tag{9}
$$
第一项因分组多付 $\sqrt G$，第二项节省 $G^{1/4}$。

## 6　参数与检验

将 (9) 两项分别平方，取 $V\ll N^\delta$，得到指数上界
$$
 E_1=u_0+\rho+2\delta+1-3h+6\epsilon,\qquad
 E_2=3u_0+\delta-2h-\rho/2+4\epsilon.
$$
若 $a$ 的指数上端为 $a_+$，$g$ 的上下端为 $g_-,g_+$，代入 $u_0\le a_+ x+\epsilon+O(1/Z)$，第一式用 $\rho\le g_+ x+O(1/Z)$，第二式用 $\rho\ge g_- x+O(1/Z)$。表内省略 $O(1/Z)$。

|情形|取上界用的 $(h,x,\delta)$|$E_1$|$E_2$|
|---|---|---:|---:|
|第一行近端|$(.817,.817,.4945)$|$-.002146$|$-.1236775$|
|第一行远端|$(.87125,1,.498)$|$-.05505$|$-.0013$|
|第二行两端一起|$(.87,.871,.498)$|$-.030601$|$-.00448$|

第一行近端先取 $x\le h$，第二行先放宽为 $x\le h+.001,\ \delta\le.498$，代入后两式都随 $h$ 递减。非零频有固定幂节省。加回过渡段和零频，(6) 为 $O(WN^{-.00005})$。由于 (5)，原来的 (1) 只取任意固定次对数节省。

**并非空支撑。** 在两行中分别取三颗不同素数的指数落入
$$
 (.060,.0601),\ (.0655,.0656),\ (.290,.291)
 \qquad\text{或}\qquad
 (.080,.0801),\ (.087,.0871),\ (.333,.3331).
$$
令 $a$ 是三颗的乘积，头两颗之积是合格约数。另取 $b$ 为 $I/a$ 中的素数。其上端的 $R$ 指数至少 $.499$，区间相对长度 $W/R\gg R^{-.12875}$。因为 $.4(.499)>.12875$，可按 [uniform.md §6](uniform.md) 所用的 [Timofeev 短区间定理的模 1 情形](https://arxiv.org/pdf/1405.6592#page=1) 得这样的 $b$ 有 $\gg W/(a\log R)$ 个。若长度超过左端，先仅取右半段。带内四颗素数均有 $w(p)=1+o(1)$，$\mu(a)=-1$。按三个固定指数段的 Mertens 倒数和，这一子集在不乘 $F$ 时，系数绝对值乘 $\log(ab)$ 的总和 $\gg W$。这里仅说明 (1) 所估的有序分解有实际质量，未断言任意进一步筛选后的子集仍满足 (1)。

[boxes_check.py](boxes_check.py) 独立用有理数枚举 (3) 的 7459 个有限构型，用 1200 个整数检验 (6) 的约数合并，另检查 2 万组 (8) 和约分分母不等式，并核对参数表的有理端点。脚本不代替渐近估计，也不验证任何真实素数分布结论。
