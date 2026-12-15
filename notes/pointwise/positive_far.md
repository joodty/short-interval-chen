# 越过主标记门槛后的单侧预算，三大因子全消，只留四颗或五颗

2026 年 12 月 15 日 · joodty 与 GPT · 纸面研究，待独立复核

[双线性与三列证明](positive.md) · [参数和积分证书](positive_far_check.py) · [原始筛权](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md)

## 1. 逐目标下界

取 [positive §1](positive.md) 的所有远端窗口 $x>h\ge.87125$，任意充分大的偶数 $N$。仍记 $I=(l,R]$，$W=|I|$，$Z=\log N$，$B=\mathfrak S(N) W/Z$，$\zeta=x-h$，$\rho=2h-x$。取所有满足下面条件的实际 $v=Pqr$，$P>q>r$ 为三颗奇素数，与 $N$ 互素。用 $p_0,q_0,r_0,d$ 分别表示 $P,q,r,v$ 的 $\log_N$。每档取
$$
 \begin{aligned}
  &u=.271+.0001j,\qquad 0\le j<284,\qquad u\le p_0<u+.0001,\\
  &s=u+.129,\quad \sigma_*=(3s-1)/2+.00005,\quad
      T=s x,\quad \sigma_{\max}=\sigma_* x,\\
  &d_u=10^{-6}\left\lfloor10^6
      \min\left\{\frac{1.5493+2u}{5.5},\
                  \frac{2u+1.4849-\sigma_*}{5},\
                  \frac{3.09865-3\sigma_*}{7}\right\}\right\rfloor,\\
  &.37124<d\le d_u,\qquad p_0+3q_0\le .498<d+3r_0 .
 \end{aligned}                                                        \tag{1}
$$
上限 $d_u$ 约在 $.3802$ 到 $.38729$ 之间，随标记而变。该族记为 $\mathcal U$。得到的**单侧**估计为
$$
 \boxed{\quad
   \sum_{p\in I,\ p\ {\rm prime}}\log p
           \sum_{v\in\mathcal U} A_v K_v(N-p)>-.001143 B .
 \quad}                                                               \tag{2}
$$
这是其中一组原始高模数的负向费用。允许按固定个数的附加线性指数比较取子族。不要把同一模数和其他估计重复计价。其余分母仍须处理。

|标记指数半开区间|该组 $d_u$ 最大值|单独估计时的负向费用上限，单位为 $B$|
|---|---:|---:|
|$[.271,.2815)$|.384018|.00004123|
|$[.2815,.287)$|.386018|.00018892|
|$[.287,.293)$|.387290|.00052281|
|$[.293,.2994)$|.385642|.00038946|

旧式 $T<2x/5$ 迫使远端最短窗中 $u<T-\zeta<.27125$。这里让 $T$ 继续越过 $2x/5$，用真实合数上的正权和筛系数的负号，付出显式缺量。推导沿用 [positive](positive.md) 的普通 Weil 界、初等大筛、Poisson 求和和驻相，新增用到已知的短区间素数定理和线性筛均值界。不采用项目中尚待检查的谱估计。

## 2. 合数的精确支撑

采用 [positive (2)](positive.md) 的 $T_D,Q_Y$，$D=\lfloor N^T\rfloor+1/2$，$Y=N^{\sigma_{\max}}$。令 $\mathcal B=\{m\in I:\exists ab=m,\ a,b>D\}$。新权
$$
       \mathcal T(m)=1_{m\notin\mathcal B}(T_D(m)+Q_Y(m)).
$$
本段只看 $\mathcal B$ 以外。除去有 $p^2\mid m,\ p>m/D^2$ 的整数，精确有
$$
 \boxed{\qquad \mathcal T(m)=1_{m\ {\rm prime}}+C(m),\qquad
     C(m)=6\,1_{\mathcal C_4}(m)+36\,1_{\mathcal C_5}(m).\qquad}       \tag{3}
$$
$\mathcal C_j$ 是 $I$ 内 $j$ 颗不同素数的乘积，均要求 $m\notin\mathcal B$，每颗素数在 $(m/D^2,D)$ 中。$\mathcal C_4$ 形如一颗最大素数和三颗较小素数，较小者两两乘积均 $<D$，最大者与其余每颗相乘均 $>m/D$。$\mathcal C_5$ 的任意两颗乘积均 $<D$。在 $\mathcal B$ 内 (3) 也成立，因为素数与两合数类皆不在其中。被舍去的整数费用为 $N^{o(1)}(W/N^{.12}+\sqrt R)$，可用点值和约数界支付。事实上 $x(1-2s)>.124$。

为证 (3)，沿用 [positive §2](positive.md) 定义大因子为 $>m/D^2$ 的素因子，其余为小。若最大因子超过 $D$，已得到素数指示。否则至少有三颗大的，任一短约数可添全部小因子仍保持 $<D$。因为 $s\le.4283<3/7$，任意三颗大因子的积 $>(m/D^2)^3>D$，必大于 $m/D$，故至多五颗。设小因子之积为 $t$。

* 三颗大因子时，每一对的补积是一颗大因子乘 $t$，仍为短约数。因此三对均长，$t<(D^3/m)^{1/2}$。
* 四颗时，六对中恰有三对长。两对长必有公共素数。若三条边构成三角形，三颗的乘积 $>(m/D)^{3/2}$，第四颗就 $<(D^3/m)^{1/2}<m/D^2$，矛盾。故为共同中心，且中心只能是最大素数。最大素数乘 $t$ 仍短，其余三对乘 $t$ 也短，给 $m<D^{5/2}t^{-3/2}$。
* 五颗时，每对的补集含三颗大因子，所以每对乘 $t$ 都短。乘十式给 $m^4t^6<D^{10}$。

由此各情形都有 $t<Y<m/D^2$，因为 $(5s-2)/3<(3s-1)/2<\sigma_*<1-2s$，各端均留出固定余量。大因子中有 $j$ 颗时，$T_D$ 只取短子集，再乘 $\sum_{a\mid t}\mu(a)$。在 $Q_Y$ 中 $e$ 遍历 $t$ 的约数。不能出现一列只含小因子，否则可把它与剩下的 $e$ 都并入另一列，仍短，导致两列乘积 $m<D^2$。大因子的三分确定后，余下小因子任意分配。因此也乘
$\sum_{e\mid t}\mu^{*3}(e)\tau_3(t/e)=1_{t=1}$。当 $t=1$，三种情形的 $T_D$ 依次是 $-2,0,6$。三分在 $Q_Y$ 中给 $2,6,30$，因为无序合格三分各有 $1,3,15$ 个。于是得到 (3)，包括所有有重复小素因子的整数。

## 3. 在全模数和每个非平凡真约数上估计 $\mathcal T$

对 $b\mid v,\ b>1$，套用 $\mathcal T$ 的同一份参数 $T,Y$。按 $b$ 含有 $P,q,r$ 的哪些位置分为七种。所需的主张是
$$
 \sum_{v\in\mathcal U}\frac{-A_v}{\varphi(v/b)}
          \sum_{m\in I}(\log m)\mathcal T(m) M_b(m)\ll WN^{-\nu}.      \tag{4}
$$
每个 $b$ 只指一类固定选择，$M_b(m)=\prod_{\ell\mid b}1_{\ell\nmid m}
(1_{m\equiv N\bmod\ell}-1/(\ell-1))$。按 $b$ 聚合后权的绝对值 $N^{o(1)}$，因为补因子只付调和和。只有 $b=v$ 的双线性一项需要分离模数权。其余三列均允许模数与余积有任意联合权，真约数上的二列可带任意模数权。

**一列与二列。** 都有 $T+d\le.4283+.38729<.87125$，因此一列用完全均值即可。对 $\mathcal B$，每个真约数 $w(b)\le d-r_0<.3523<\rho/2$（这里 $w=\log_N$），用 [positive §3](positive.md) 的乘法大筛。$b=v$ 时，若 $a<.35$，取外模数 $P$、内模数 $qr$，释放一份，$a\ge T-\zeta\ge .87125+s-1=u+.00025$。$E-t=d+a-\rho<0$。否则外模数 $Pr$、内模数 $q$，释放两份，$w(Pr)\le(d+p_0)/2<.35$。两项 [positive (5)](positive.md) 的正项分别以 $5.5d-2p_0\le1.5493$ 和 $3.5d+2.5q_0<1.547$ 上包。这里 $r_0>.035,\ q_0<.076$。因此 (5) 中的严格上限 $1.549375-.00002$ 足够。

**三列。** 各列最短指数 $(1-2s-\sigma_*)x>.0007$。若 $b$ 不含 $P$，则 $w(b)\le.38729-.271$，原三列 Poisson 后频率乘积的指数至多 $3(w(b)+\zeta)-x+\sigma_*x<0$，故无非零频率。若含 $P$，置 $b=cP,\ d'=w(b),\ \gamma=w(c)=d'-p_0$，可取 $c=1$。对 [positive (9)](positive.md) 的包设 $0\le\lambda\le\zeta$，$0\le\sigma\le\sigma_*x$。仍允许二进常数和足够小的光滑损失。

在按 $c$ 处立方剩余类分组的同时，额外把
$$
             \frac{N^{p_0+\sigma/3}}{P e^{1/3}}
$$
分成长度 $N^{-\eta}$ 的盒，$0\le\eta\le\lambda$。在此式中 $p_0$ 取当前二进档指数，$e$ 是余乘子。先对盒作 Cauchy，归一化平方多 $N^\eta$。相同盒内的实相位差 $\Theta\ll N^{\lambda-\eta}$。固定 $e'$ 及立方剩余类，$P'$ 限于一段 $O(N^{p_0-\eta})$，若 $p_0-\eta>\gamma$ 留出固定余量，则候选数 $\ll_*N^{p_0-\eta-\gamma}$，正好抵消盒损失。故不同 $P,P'$ 的原费用 [positive (12)](positive.md) 降低 $\eta/2$。

相同 $P$ 的细节不能只作平凡估计。记 $B_0=N^{3(d'+\lambda)-x+\sigma}$。若 $B_0\ge N^{p_0+\lambda-\eta+\epsilon_0}$（任意预先给定的微小 $\epsilon_0>0$），沿 $n$ 完成后只有零频，其他频率用实相位分部积分。乘法特征正交给
$$
 \frac1P\sum_{n\bmod P}K_P^{(3)}(a n)
       \overline{K_P^{(3)}(a'n)}=1_{a=a'\bmod P}-1/(P-1)
$$
对单位 $a,a'$ 成立。这里 $a=a'$ 恰为 $e=e'$，因为 $N^\sigma\ll P N^{-\epsilon_0}$。故给定 $e$ 后，按 $e'$ 总费用有界，归一化平方指数是
$$
             4(d'+\lambda)-2x+\sigma-(p_0-\gamma-\eta).             \tag{5}
$$
若 $B_0$ 较小，直接按 [positive (11)](positive.md) 加 $\eta$。当该式末正部为零时，由 $3d'+2\lambda-x+\sigma\le p_0-\eta+\epsilon_0$，费用至多 $-d'+2\epsilon_0$。末正部打开时则为
$d'+\lambda-x+\max(\gamma,\sigma)+\eta<-.20$，由 $x-2\zeta=\rho\ge.7425$。故只须同时保证 (5) 及不同素数项严格负。

写 $a_*=4(d'+\lambda)-2x+\sigma,\ b_*=2x-3(d'+\lambda)-2\sigma$，$s_*=2p_0-d'$。上述要求等价于选 $0\le\eta\le\lambda$ 使
$$
                     \max(0,a_*)<s_*-\eta<b_* .                       \tag{6}
$$
由 (1)，$a_*<s_*$ 只需 $5d+\sigma_*<2u+1.485$，$a_*<b_*$ 只需 $7d+3\sigma_*<3.09875$。又 $s_*-\lambda<b_*$ 只需 $p_0+d+\sigma_*<.87125$。$s_*>0,\ b_*>0$ 从表内各档直接成立。各不等式有固定余量，故 (6) 可选，允许 $\lambda=0$。越小的 $d'$ 只会放宽这几项比较。这样得到 (4)，包括本节中没有提取公共小模数的 $c=1$ 情形。

## 4. 利用系数方向，把粗合数费用变为无同余条件的总量

记 $\delta=.498$，$D_0=\lfloor N^\delta\rfloor$。这里的 $D_0$ 专指原筛层。由[原权定义](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/README.md)，$P$ 为唯一标记，$q_0<.076$，$p_0+3q_0<.498$（由 (1) 中 $r_0>(.498-d)/3$ 及 $2d-p_0\le.498$ 也可直接推出严格不等式）。故 $q,r$ 已过该行截点。再接一颗 $\ge r$ 的素数必在第四位失败。设 $E=\lfloor D_0/v\rfloor+1$，因 $r^3\ge E$，后续全部只能是 $<E^{1/3}$、不除 $N$ 的素数，正好接一份上 Rosser 权，
$$
         -A_v=\tfrac12\sum_j\lambda_E^+(j)/j \ \ge0.
$$
这里 $\lambda_E^+$ 取降序排列的平方自由 $j$，每个奇数长度的前缀积乘该位平方严格小于 $E$ 时取 $\mu(j)$，否则为零。非负性来自上筛逐点非负，在各素数处以概率 $1/p$ 独立地取平均。

使用[一维线性筛均值界，Suzuki 引理 14.7](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97) 的 $F(3)=2e^{\gamma_E}/3$，$\gamma_E$ 为欧拉常数。去掉 $p\mid N$ 后所需一维筛积上界仍一致，因为去掉素数只会减小逆积。由 Mertens，
$$
 0\le -A_v
 \le(1+o(1))\,\frac{2}{(\delta-d)Z}
        \prod_{\substack{p\mid N\\p>2}}\frac{p}{p-1}
 \le \left(\frac2{.66}+o(1)\right)\frac{\mathfrak S(N)}{(\delta-d)Z}.
                                                                    \tag{7}
$$
第二步用 $p/(p-1)\le(p-1)/(p-2)$ 和 $C_0=\prod_{p>2}(1-1/(p-1)^2)>.66$。注意 $1/p$ 与标准筛序列中的 $1/(p-1)$ 不同，$1/C_0$ 不能漏。

在 (4) 对每个 $b\ne v$ 把 $\mathcal T$ 换成 $1_{\rm prime}$ 时，仍为 $o(B)$。理由是 $w(b)<.3523<h-x/2$，可用 [Timofeev 短区间定理，见 Koukoulopoulos (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 的宽裕范围，对任意 $A>0$ 有
$$
 \sum_{k\le N^{.3523}}\max_{(a,k)=1}
 \left|\sum_{\substack{p\in I \\p\equiv a\bmod k}}\log p-W/\varphi(k)\right|
       \ll_A W/Z^A .
$$
实际 $h>.6x$。对 $p\in I$，展开 $M_b(p)$ 为
$\sum_{k\mid b}1_{k\mid N-p}\mu(b/k)/\varphi(b/k)$，主项因 $b>1$ 消去。对固定 $k$ 收集权，至多多一个 $\sum_{j\le N}1/\varphi(j)\ll Z$ 和固定个数的标签选择，故成立。由 (3)–(4)，同一结论对 $C(m)$ 也成立。

现在回到 $b=v$。由 [positive §2](positive.md) 的 $K_v$ 替换及 (3)–(4)，
$$
 T(\mathcal U)=\sum_{v\in\mathcal U}(-A_v)
                  \sum_{m\in I}C(m)(\log m)M_v(m)+o(B).
$$
使用
$$
 1_{v\mid N-m}=\sum_{b\mid v}\frac{M_b(m)\,1_{(m,v/b)=1}}{\varphi(v/b)} .
$$
去掉互素指示的费用可忽略。按 $m$ 固定，$v/b$ 与 $m$ 共有一颗 $\ge N^{.035}$ 的素数，补因子的倒数和 $\ll N^{-.035+o(1)}$，而 $\sum_b|M_b(m)|\ll N^{o(1)}$。非平凡真约数项已处理，$C(m)$ 与 $-A_v$ 均非负，遂得
$$
 T(\mathcal U)
 \ge-\sum_{u}\sum_{\substack{v\in\mathcal U\\u\le p_0<u+.0001}}
     \frac{-A_v}{\varphi(v)}
       \sum_{m\in I} C(m)\log m +o(B).                              \tag{8}
$$
这里 $C(m)$ 依赖 $u$，但不依赖档内具体的 $v$。

## 5. 四颗与五颗的体积

写 $L=1-2s$，$k=5s-2$，$z=s/2$。用 $N^x$ 为底数描述素因子指数，令
$$
 \begin{aligned}
 M_4(s)&=\frac{k^3}{12}\frac14
      \left(\frac{1}{(1-3z)z^3}
          +\frac3{s L^2(3s-1)}\right),\\
 M_5(s)&=\frac{k^4}{480}\frac1{32}
      \left(\frac{27}{Lz^4}+
            \frac5{(L+2k/3)(L+k/3)^4}\right).
 \end{aligned}
$$
则
$$
        \frac1W\sum_{m\in I}C(m)\log m
             \le M_4(s)+5.616 M_5(s)+o(1).                           \tag{9}
$$

**从素数到积分。** 四颗的情形固定三颗叶子，设其积为 $r'$，最后一颗中心素数指数 $\alpha\ge1-3s/2-o(1)>.357$，因为各叶对指数和至多 $s$。在区间 $I/r'$ 中对中心素数用上述短区间定理的 $k=1$ 情形，理由是 $\zeta/x\le.12875<.4\cdot .357$。故其余三个变量的主项为 $W/r'$ 乘 $(1+o(1))/\alpha$。

五颗情形固定前四颗，取最后一颗最大，$\alpha\ge1/5-o(1)$。使用素数个数的初等上界 $(2+o(1))(W/r')/\log(W/r')$，相对上述主项多付的系数至多 $2/(1-.12875/.2)+o(1)<5.616$。为完整起见，置 $U'=W/r'$，$z'=\sqrt{U'}/\log^2 U'$，
$G=\sum_{r\le z'}\mu^2(r)/\varphi(r)\ge\sum_{n\le z'}1/n$，后者按不同素因子的乘积归组。取
$\lambda_d/d=\sum_{d\mid r,\ r\le z'}\mu(r/d)\mu(r)/(\varphi(r)G)$。
则 $\lambda_1=1,\ |\lambda_d|\le d/\varphi(d)\ll\log z'$ 对平方自由 $d$ 成立，其他为零。平方展开 $\sum_{n\in I/r'}(\sum_{d\mid n}\lambda_d)^2$，主项是 $U'/G$，因 $1/[d,e]=\sum_{j\mid d,e}\varphi(j)/(de)$，余项 $O((z')^2\log^2 z')=o(U'/\log U')$。最后一颗素数大于 $z'$，故得该界。

将余下的各颗素数倒数和用 Mertens 换成 $da_i/a_i$，最后一颗指数为 $1-\sum a_i+O(1/Z)$。各支撑的界面按 $o(1)$ 放宽不会影响极限，因为各坐标有固定正下界且分界是有限个超平面。因此要积的函数为 $1/\prod a_i$，在指数和为 1 的平面上略最后一个坐标的 Lebesgue 测度。四颗时叶子次序除以 $3!$，正抵消系数 6。五颗时按升序积分等于在全对称区域除以 $5!$，计入 36 后系数为 $.3$。

**四颗的区域。** 三个叶子坐标 $a_i$ 满足 $a_j+a_k\le s$，中心坐标至多 $s$。令 $t_i=s-a_j-a_k$，$V=\sum t_i$，则 $t_i\ge0,\ V\le k$，
$$
       a_i=(s-V)/2+t_i,\qquad a_4=1-3s/2+V/2 .
$$
Jacobian 的绝对值为 $1/2$，故体积 $k^3/12$。在这个单纯形上，函数 $1/\prod a_i$ 凸，可用各顶点的重心插值作上界。平均值不超过四个顶点函数值的平均，即得 $M_4$。

**五颗的区域。** 写 $a_i=L+k z_i$。$k=0$ 时体积为零。其余情形有 $z_i\ge0,\ \sum z_i=2,\ z_i+z_j\le1$。最大值不超过 $1/2$ 的部分令 $w_i=1/2-z_i$，为 $\sum w_i=1/2$ 的单纯形，体积 $1/384$，顶点形如 $(0,1/2,1/2,1/2,1/2)$ 的排列。每个固定最大值位置另有一个单纯形，底为最大值等于 $1/2$ 的面，尖点形如 $(2/3,1/3,1/3,1/3,1/3)$。固定最大值 $z_{\max}=t$ 后，四个缺量 $1-t-z_i$ 非负、和为 $2-3t$，故该单纯形体积为
$\int_{1/2}^{2/3}(2-3t)^3\,dt/6=1/1152$。总量 $1/144$。同样用凸性与重心插值，两种顶点的平均权分别为 $27/32,5/32$。还原 $k^4$，计入系数 $.3$ 即得 $M_5$。

## 6. 最后积分与适用边界

(7)–(9) 接上 Mertens。对每档，定义 $P'=p_0,\ y=d-P',\ r_*=(.498-d)/3$，归一化的调和系数上界为
$$
   \frac2{.66}\int_u^{u+.0001}\int_{.37124}^{d_u}
      \frac{1}{P'(.498-d)}
        \int_{y/2}^{y-r_*}\frac{dq_0}{q_0(y-q_0)}
              \,dd\,dP' +o(1) .
$$
空内区间取零。因为 $v$ 每颗素数均 $\ge N^{.035}$，这里 $1/\varphi(v)$ 可换为 $(1+o(1))/v$。内积为 $(2/y)\operatorname{artanh}(1-2r_*/y)$，正区间内 $\operatorname{artanh}(z)\le z+z^3/(3(1-z^2))$。[复算脚本](positive_far_check.py) 取每档 $P'$ 不再细分，$d$ 步长 $.00005$，每个分子分母分别取给上界的一端，以整数及有理数向上取整。再乘相应的 (9) 并合计，上界为 $.001142403+o(1)$，故得 (2)。

这个数是整组的最坏负向费用上界，并未算出真实偏差。与其他证书同时使用时，可在该组先去重，按剩余部分重新计算费用，或者取此整组上界。即使这一项全部解决，依然需要上界以外的大量高模数及其他因数型的统一估计，不能判断原题已成立。
