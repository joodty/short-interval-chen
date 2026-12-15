# 把插入、超光滑尾和三列修正合到同一个真素数和

2026 年 12 月 15 日 · joodty 与 GPT · 纸面推导 · [复算](range_check.py)

这份稿把 [prefixes](prefixes.md) 接入 [triple_projection](triple_projection.md) 的非负截断，允许在两颗普通素数之前或之间插入更多素数。再把 [leaf](leaf.md) 与 [positive_insertion](positive_insertion.md) 的两次三列修正放在**同一份合数权**上。在各篇写明的解析估计成立的前提下，对每个充分大的偶数和每个远端原题窗得到以下区域上界。未使用项目的 Hecke 谱矩。所有上游变换仍应独立审查。

## 1. 已经合在一起的区域

用 [margin §1](margin.md) 的符号。以下 $R>H,\ h\ge.87125,\ \delta=.498$，$T(\mathcal A)$ 表示只取 $\mathcal A$ 中分母的原 $T$。对 $v=Pqr$，三颗素数 $P>q>r$ 均不除 $2N$，指数依次为 $p,q_0,r_0$，$d=p+q_0+r_0$，以 $N$ 为底。令
$$
 \begin{gathered}
 u=.271+.0001j,\quad 0\le j<445,\qquad u\le p<u'=u+.0001,\\
 s=u+.129,\quad \sigma_*=(3s-1)/2+.00005,\quad \lambda_*=.12875,\quad
 z=(.498-d)/r_0 .
 \end{gathered}
$$
$d_u$ 是以下五个数的最小值向下取到六位小数：
$$
 \begin{aligned}
 &(1.5493+2u)/5.5,\quad(2u+1.4849-\sigma_*)/5,\quad
 (2-3\lambda_*-\sigma_*-u'-.00011)/3,\\
 &(4-6\lambda_*-4\sigma_*-3u'-.00022)/4,\quad
 (4-7\lambda_*-3\sigma_*-u'-(\lambda_*-\sigma_*)_+-.00022)/6.
 \end{aligned}
$$
取
$$
 .37124<d\le d_u,\quad p+3q_0\le.498,\quad p+q_0\le.37110,\quad z\le Z_* .
$$
令 $\theta=.000002,\ \beta_*=\theta/24$。集合 $\mathcal A(Z_*)$ 对每个上述 $v$ 收入全部 $ve\le\lfloor N^{.498}\rfloor$，$P^+(e)<N^{\beta_*}$，含 $e=1$，仍限与 $2N$ 互素的平方自由数。$r_0\ge(.498-d_u)/9>.012$，故拆分唯一。这里的 $z$ 是剩余层级与最小因子的对数比，**不是**原题的窗口指数。

|$Z_*$ 的选择|$-T(\mathcal A)/B$ 上界|
|---|---:|
|全部取 3|.001479|
|全部取 4|.010807|
|全部取 4.3|.015210|
|全部取 4.5|.018298|
|全部取 5|.025706|
|全部取 9|.070698|
|按 $p$ 的四段取 $9,5,4.3,4$|.015108|

四段切点为 $.271,.290,.300,.3075,.3155$，左闭右开。各行分别使用，不得相加。特别是最后一行加上 [positive_all](positive_all.md) 中标记在 $[.2465,.271)$ 的整组及另外指定的无标记光滑组，只多付 $o(B)$。这些集合按标记互斥。若采用最后一行和 [layers](layers.md)，远端只要再证剩余所有分母的和 $\ge-.00199B$ 就够。这仍是一个未证的整体要求，也可以只用表中较小的区域，把较大的余量留给别的项。

例子：$p=.29406,\ q_0=.0560,\ r_0=.0260$，$d=.37606$。此时 $z=4.69$，$p+3q_0<.498$，$p+q_0<.37110$，$d<d_u$。附近的小开盒在最后一行内，不在 $z\le4$ 的行内。这个例子能取到实际的非零系数。

## 2. 为什么小素数投影仍可保持非负

与 [triple_projection §2](triple_projection.md) 相比，现在不能把插入位置都当成尾部。令 $Y=N^{\beta_*}$，$Q$ 为 $<Y$ 且不整除 $2N$ 的素数集。对固定 $v$ 取所有 $P^-(j)\ge Y$ 且 $c_{vj}\ne0$ 的 $j$，包括空积，记
$$
   b_j=-2c_{vj},\qquad E_j=\lfloor N^\delta/(vj)\rfloor+1,\quad
   R_0=\lfloor N^\theta\rfloor+1 .
$$
$b_j=(-1)^{\omega(j)}$。加在 $vj$ 后的 $Q$ 内小因子按剩余级别 $E_j$ 筛。若 $b_j=1$ 用上筛，若 $b_j=-1$ 用下筛。后一情形中最末位受检，故 $E_j>Y^2$。令
$$
   H_v(t)=\sum_j (b_j/j) f^{\pm}_{E_j}(t;Q),\qquad
   \widehat H_v(t)=\sum_j (b_j/j)f^{\pm}_{\min(E_j,R_0)}(t;Q).
$$
展开原 $A_{ve}$，对 $Q$ 内的约数求和，仍得
$$
      \sum_e A_{ve}K_{ve}(t)=-\tfrac12 K_v(t)H_v(t).
$$
用每一行上、下筛与同一个完全避开指示 $J_Q$ 比较，得到
$$
   \widehat H_v(t)\ge J_Q(t)\sum_j b_j/j\ \ge0 .
$$
末步恰是 [prefixes (2)](prefixes.md) 的删去 $Y$ 以下尾素数版。**这里既需要下界保证符号，也需要另一条上界控制主项。**

按照 [triple_projection §§2–3](triple_projection.md) 截断。固定 $j$ 的插入位置按 [positive §6](positive.md) 的有界秩比较处理；位置高低及是否重合仍须检查，不能再默认 $j$ 与 $q,r$ 自动互素。所有 $\ge Y$ 的素因子数有固定上界。$E_j>R_0$ 时才有截断差，原 Dickman 估价不变，因为 $\sum_{P^-(j)\ge Y,\ j\le N^{.127}}1/j\le.127/\beta_*+o(1)$，且
$$
 \sum_v1/v\le\tfrac12\log(.316/.271)\log^2(.076/.012)+o(1)<1 .
$$
将 $H_v$ 的 $Q$ 内命中率取 $1/(a-1)$，而外部 $j$ 的 $1/a$ 也改为 $1/(a-1)$，只损 $O(Z^{O(1)}/Y)$。由 [prefixes (1)](prefixes.md)，以 $\mathbb E_*$ 表示该局部单位模型，$S=\mathfrak S(N)$，有
$$
 \tfrac12\mathbb E_*\widehat H_v
    \le \frac S Z\left(2 B_*(r_0,.498-d)
       +\frac{.127}{\beta_*}\frac4\theta\rho_{\rm D}(23)+o(1)\right),
 \quad
 B_*(r,H_0)=
 \begin{cases}
  1/H_0 & H_0\le3r,\\
  .15/r+.55/H_0 &3r<H_0\le4r,\\
  .2875/r & H_0>4r.
 \end{cases}                                                        \tag{1}
$$
这里 $\rho_{\rm D}$ 为 Dickman 函数。确实，$V_r(1/\varphi)=(2e^{-\gamma}+o(1))S/(r_0Z)$。在 $3\le z\le4$，$zF(z)/(2e^\gamma)\le1+.15(z-3)$，因导数 $\log(z-2)/(z-1)$ 递增且积分小于 $.15$。在 $z\ge4$ 有 $F(z)/(2e^\gamma)\le.2875$。可直接用微分递推：$f(s)/(2e^\gamma)=\log(s-1)/s<.2875$ 于 $3\le s\le4$，而 $4\le s\le5$ 再用 $(\log3+(s-4)/3)/s<.2875$，其后两函数按单位区间归纳。$B_*$ 在两个变量上均非增。

## 3. 合数余项与投影转移

按 [positive_extension §5](positive_extension.md) 和 [positive_insertion §§3–5](positive_insertion.md) 采用三列修正并扣 $11Q_3^\circ/7$。对 $u<.3075$ 的部分，额外使用 [leaf](leaf.md) 的减项及有限条件，只对其通过的小格启用。两项分别在四三角、五一长边、六、七与四共心、五无长边上有贡献，互不重合。因而合并后的剩余合数权逐点非负。全部按 [margin §3](margin.md) 的分组用真素数密度计算。四共心的 64 段凸上界在 $s\le3/7$ 也可用；此时 $g=(7s-3)_+=0$，旧五无长边和四共心之外的所有体积项为零。

[三列、二列与真约数的转移](triple_projection.md) 中有几处要单查。普通因子的下限改用 $.012$，在 [positive §4](positive.md) 中所有由共用一颗普通素数得到的省幂改为 $.012$，仍为固定正数。真约数所需上限改为 $.37110+\theta<.37124$，乘法大筛和真素数的短区间分布仍留余量。第二份二列分配用 $q_0\le(.498-u)/3$，不能对整个表直接代入 $.076$。记 $w=d_u+\theta$，有限检验包括
$$
 \begin{gathered}
 s+w<.87125,\quad w+.35<.7425,\quad w+u'+2\theta<.70,\\
 5.5d_u-2u+3.5\theta<1.549355,\quad 3.5w+2.5(.498-u)/3<1.549355,\\
 5w+\sigma_*<2u+1.485,\quad 3w+u'+\sigma_*<2-3\lambda_*,\\
 4(w+\sigma_*)+6\lambda_*+3u'<4,\quad
 6w+3\sigma_*+u'+7\lambda_*+(\lambda_*-\sigma_*)_+<4 .
 \end{gathered}
$$
这使用 [positive_insertion §3](positive_insertion.md) 的零频改进。三列不带大标记的情形检查 $3(w-u+\lambda_*)+\sigma_*<1$。三列减项另按 [leaf (5)](leaf.md) 检查。合数几何总费用均 $<1$，故按 [triple_projection (4)、(5)](triple_projection.md) 的小量界，截断及局部期望的总附加项小于 $10^{-18}B+o(B)$。


**短筛带来的小因子须单独展开。** 这里给出也适用于 [triple_projection §4](triple_projection.md) 的细节。在二列的完整模数 $va$ 中，$a\le N^\theta$ 并不保证每颗素因子都有固定正幂。先单独作
$
 M_a(m)=\sum_{a'\mid a}\frac{\mu(a/a')}{\varphi(a/a')}
        1_{m\equiv N\bmod a'} 1_{(m,a/a')=1}.
$
固定 $a/a'$，将互素限制分别加在两条整数列上，$a'$ 始终连在外块的指定类里。只对 $P$ 或 $Pr$ 所对应的外核做 [positive §3](positive.md) 的指定类替换。替换若删去一颗大因子，新导子仍含内块，指数至少 $.012$，而总指数至多 $p+q_0+\theta\le.371102$，小于 $.37125$，可直接用该处乘法大筛。这里不能只用 $d-.012$，也不能假设只丢掉 $a$ 中一颗小素数就有此余量。固定的 $a/a'$ 最后只付一次调和和。主项的外块增量至多 $\theta$，仍按以上两种分配验算。对真约数先保留整个中心化核 $M_{ba}$，其非主导子也至少含一颗固定的大因子。

另在 $\lambda\le.005$ 的旧非对角分支，明写 $w+u'+.0075<.87125(1-\sigma_*)$，以便按 $x=.87125$ 的不利端点检验。使用三列额外减项时改用其本身的 $\sigma$。另一支 $\sigma'-\gamma\le.01$ 沿 $\lambda=x-h$ 取端点，仍按 $x=1$。这两处亦由程序检查。

## 4. 数值复算与边界

[整数程序](range_check.py) 检查 445 个 $p$ 档和 118407 个 $(p,d)$ 格。在 $p\in[u,u'),\ d\in(d_-,d_+]$ 上取 $y=d_- -u',\ Y_1=d_+-u,\ H_0=.498-d_+$，只需计算
$$
    \frac{2}{u}\int_{\max(H_0/Z_*,\,y-(.498-u)/3,\,d_--.37110)}^{Y_1/2}
                     \frac{B_*(r,H_0)}{r(y-r)}\,dr .
$$
这里 $Y_1/2<y$。在 $H_0/4,H_0/3$ 处分段。两个原函数分别是
$\log(r/(y-r))/y$ 和 $-1/(yr)+\log(r/(y-r))/y^2$，对应 $1/(r(y-r))$ 和 $1/(r^2(y-r))$。对数比大于 1，用 $\operatorname{arctanh}$ 前五项及几何尾给出上界。乘回格宽及同一格的合数费用即可。结果表中 $4.5,5,9$ 的整行上界已经超出 [layers](layers.md) 的可用余量。这只表明该次非负舍项的上界太大，不能认定真素数和本身存在这么大的偏差。
