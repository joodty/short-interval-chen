# 备选三列平方的精确调和矩

这是 [far_box.md](far_box.md) 的独立附录。主稿采用的一列单素数修正在当前盒上费用更小。本引理不参与其费用表，也没有把两套方案加到一起。它记录了当三列精确反演所需的余积过长时，可以如何保持正性并计算损失。证明只需 Möbius 函数、Euler 乘积、$\zeta$ 在 1 的极点与 Fourier 反演。

## 1. 三列的联合平方

设 $Z=\log N,\ U>0$ 固定。取实函数 $F$ 在 $[0,\infty)$ 上光滑，可向负轴光滑紧支延拓，$F(0)=1$，$u\ge U$ 时 $F(u)=0$。定义
$$
 L(a,b,c)=\sum_{d_1\mid a,\ d_2\mid b,\ d_3\mid c}
       \mu(d_1)\mu(d_2)\mu(d_3)
       F(\log_N(d_1d_2d_3)),\qquad
 w_N(t)=\sum_{abc=t}L(a,b,c)^2 .
$$
各列的约数分别求和，允许不同列含相同素因子。$w_N(t)\ge0,\ w_N(1)=1$。平方打开后只需余积
$e=[d_1,d'_1][d_2,d'_2][d_3,d'_3]\le N^{2U}$。

设 $S>U$，固定整数 $m\ge2$。则
$$
\begin{aligned}
 &\lim_{N\to\infty}\sum_{t\ge1}\frac{w_N(t)}t(S-\log_N t)_+^m \\
 &\quad=\frac{m!}{2}
 \sum_{\substack{0\le i,j\le3\\n=i+j,\ m+n\ge3}}
 \frac{\binom3i\binom3j(-1)^n}{(m+n-3)!}
 \int_0^U v^2(S-v)^{m+n-3} F^{(i)}(v)F^{(j)}(v)\,dv .              \tag{1}
\end{aligned}
$$
公式已包含 $t=1$ 的 $S^m$。只算非平凡余积时须减去它。

## 2. 证明

记 $\nu_N=\sum_{t\ge1}w_N(t)t^{-1}\delta_{\log_N t}$。对固定实数 $s>0$ 计算 Laplace 变换。令 $F(v)=\int_{\mathbb R}\widehat F(u)e^{-iuv}\,du$，归一化常数并入 $\widehat F$。分别对平方的两份 $F$ 展开，以 $u,u'$ 为 Fourier 变量。开出 $a,b,c$ 上的约数后，Euler 乘积为
$$
 D_N(s,u,u')=\zeta(1+s/Z)^3
 \prod_{\ell\ {\rm prime}}\left(
 1-\ell^{-1-(s+iu)/Z}-\ell^{-1-(s+iu')/Z}
       +\ell^{-1-(s+iu+iu')/Z}
 \right)^3 .
$$
这里的立方来自三列独立的局部约数选择。提出与各一阶项对应的 $\zeta$ 因子后，剩余乘积局部为 $1+O(\ell^{-2})$，常数一致，每个因子逐点趋于 1。因此
$$
 D_N(s,u,u')\ \longrightarrow\
 \left(\frac{(s+iu)(s+iu')}{s(s+iu+iu')}\right)^3.
$$
为了换极限，分子位置的两个 $\zeta$ 各为 $O_s(Z)$，两个倒数位置满足
$$
 |\zeta(1+(s+iu)/Z)|^{-1}\ll_s (1+|u|)^2/Z.
$$
在 $|u|\le cZ$ 用极点展开并取足够小的 $c$，其余用 $|\zeta|^{-1}\le\zeta(1+s/Z)$。故有固定多项式主控，足以配合 $\widehat F$ 的快速衰减。再用
$(s+iu+iu')^{-3}=\frac12\int_0^\infty v^2 e^{-(s+iu+iu')v}dv$，得到
$$
 \int e^{-s\theta}d\nu_N(\theta)\longrightarrow
 A(s)=\frac{1}{2s^3}\int_0^U v^2 e^{-sv}
                ((s-\partial_v)^3 F(v))^2\,dv.                      \tag{2}
$$

这里无须假定极限测度有密度。$s=1$ 给出每个紧区间上 $\nu_N$ 的一致有界性，可取任意模糊收敛子列。对 $s>0$ 再用 $s/2$ 时的质量上界制服尾部，故所有子列极限都具备 (2)。唯一性可把 $e^{-\theta}d\nu(\theta)$ 推到 $[0,1]$ 上的 $e^{-\theta}$ 坐标，然后用多项式稠密。于是每个紧支连续权的积分都收敛。

现在 $\int(S-\theta)_+^m d\nu(\theta)$ 关于 $S$ 的 Laplace 变换是 $m!A(s)/s^{m+1}$。展开 (2)，令 $n=i+j$，每项除去 $e^{-sv}$ 后为 $s^{2-m-n}$ 的固定倍数。当 $m+n\ge3$ 时，反演得到 $(S-v)_+^{m+n-3}/(m+n-3)!$。唯一的 $m+n=2$ 项为 $S^2 F(S)^2$，在 $S>U$ 消失。两侧在该区间连续，因此逐点得到 (1)。

## 3. 一组有理系数

取 $z=U/S\le1/2$，
$$
 f(w)=(60w^3-108w^4+81w^5-23w^6)/10,\qquad F(v)=f((1-v/U)_+).
$$
这里按从左侧截去 $U$ 附近任意小邻域的光滑逼近理解。对每个固定光滑逼近先取 $N\to\infty$，再取逼近极限。因 $f$ 在 0 有三重零点，前三阶导数可一致有界且几乎处处收敛，(1) 的右侧可直接通过极限。实用时可固定一个充分接近的光滑权，另付任意小常数。

用 $m=2$，扣去 $t=1$ 并除以 $S^2$，得
$$
 J(z)=-\frac{1554411}{5005000}z^2+\frac{215217}{125125}z
 -\frac{112657}{28875}
 +\frac{174637}{38500z}-\frac{29417}{14000z^2}
 +\frac{30631}{52500z^3}.
$$
例如 $J(1/2)<2.216$。这些有理数由 (1) 令 $v=Uu$ 并使用
$\int_0^1u^a(1-u)^b du=a!b!/(a+b+1)!$ 得到。可执行 [far_square.py](far_square.py) 复算。

## 4. 与分解的关系

在主稿的 $\mathcal B$ 以外，若有三颗大素因子，余积为 $t$，每个短的大因子子积都可添入全部小因子。把主稿三列换成
$$
 Q(m)=\frac13\sum_{abc=m,\ L_0<a,b,c<D}L(a,b,c)^2
$$
并取 $N^U<L_0$。每列必须有一颗大因子且仅有一颗，$L$ 的约数只来自小因子，故 $Q(m)=2w_N(t)$。与 $T_D=-2\,1_{t=1}$ 合并，余下的合数权为 $2(w_N(t)-1_{t=1})\ge0$。四颗、五颗时按同样的三分数，分别得到 $6w_N(t)$ 和 $6\,1_{t=1}+30w_N(t)$。

三颗时以 $N$ 为底，设 $\theta=\log_N t$，三颗指数 $\alpha_i$ 满足 $\sum\alpha_i=x-\theta+O(1/Z)$、$\alpha_i\le T-\theta$。令 $b_i=T-\theta-\alpha_i$，则 $b_i\ge0,\ \sum b_i=2(\sigma-\theta)+O(1/Z)$，其中 $\sigma=(3T-x)/2$。略去第三坐标的面积为 $2(\sigma-\theta)_+^2+o(1)$。因此在计入 $1/\prod\alpha_i$ 的上包时，(1) 的二次权恰是所需的调和矩。实际采用此分解时，还须独立核验三列解析估计对展开后的全部 $e\le N^{2U}$ 有效。此附录只证明上述调和矩与组合计数。
