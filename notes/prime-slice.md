# 一个超过平方根水平的三素数模数族

**joodty · v1.1.0**　[阅读指南](../RESULTS.zh.md) · [验证范围](../FORMALIZATION.md) · [MIT](../LICENSE)

> 本文为待复核的阶段研究。旧结论的分析输入与 GRH 相关依赖见[原稿说明](../PAPER.zh.md)。文中的“项目模块”沿用原环境的名称，省略 ShortIntervalChen 前缀。可独立使用的公开模块附源码链接。没有整题验收结论。

2026 年 12 月 14 日，研究稿。对应任务 L-goldbach-cut-7c10a347ab9f2a189f5c090a。本稿是供复核的解析推导。若干有限恒等式、全范围分块分类和有理指数已通过 Lean。**下面的素数分布估计尚未在 Lean 中完整证明，也没有提交 Jenkins。**

## 1. 得到什么

令 $N$ 为充分大的偶数，$A=0,\ N^{0.817}\le H\le N$，素数窗口 $(L,R]=(\lfloor H/4\rfloor,\lfloor H/2\rfloor]$。写 $w(n)=\log n/\log N$。令 $\mathcal Q$ 是所有与 $N$ 互素且满足下列条件的模数 $q=prs$ 构成的集合或其任意子集，三个因子均为素数：

$$
0.2998\le w(p)\le0.3002,\qquad
 0.0618\le w(r)\le0.0622,\qquad
 0.0471\le w(s)\le0.0476.
$$

有 $0.4087\le w(q)\le0.4100$。这些区间有正的固定宽度。标记 $p$ 超过 $N^{0.1}$，有 $r>s$，且 $p r^3\le N^{0.4868}$，因而兼容实际的上筛首位测试。这里允许删去任意一些模数。

令

$$
M_q(n)=1_{(n,q)=1}\prod_{v\mid q,\ v\ {\rm prime}}
\left(1_{v\mid N-n}-\frac1{v-1}\right).
$$

本稿主张存在固定 $\delta>0$（按下文预算可保守取 $10^{-6}$），一致地有

$$
\sum_{q\in\mathcal Q}\left|\sum_{\substack{L<\ell\le R\\\ell\ {\rm prime}}}
 (\log\ell) M_q(\ell)\right|\ll H N^{-\delta}.\tag{1}
$$

等价地，允许任意系数 $|\lambda_q|\le1$，形成 $F(n)=\sum_{q\in\mathcal Q}\lambda_q M_q(n)$，对 $F$ 做素数加权估计。特别地，可对每个模数分别选择相位。这是**本原中心化误差**的估计。与最短长度 $H\asymp N^{0.817}$ 对应的平方根水平为 $N^{0.4085}$。本稿只涉及一类具体模数，不能据此宣称完整的 Chen 下界。

完整的普通 AP 偏差还会出现真因子对应的项，若使用文末的补充论证，也能在原点窗口里处理这些项。全体模数和较远的移动窗口仍须另证。

## 2. 五阶分解的全范围分类

因 $|F(n)|\le N^{o(1)}$ 对 $1\le n<N$ 一致成立，可先换成 von Mangoldt 权，素数幂代价 $\ll\sqrt H N^{o(1)}$。点值界来自对 $q=ab$ 展开 $1_{a\mid N-n}/\varphi(b)$，再对 $a\mid N-n$ 用约数界，对 $b$ 用调和和。每个 $q$ 的因子个数固定，且三段互不相交。

取 $Z=\lfloor R^{1/5}\rfloor$，$V=\mu 1_{[1,Z]}$，$\mathbf1$ 为恒 1 的算术函数，$B=\delta_1-\mathbf1*V$，星号表示 Dirichlet 卷积。在 $n\le R$ 时 $B^{*5}*\Lambda$ 的值为零。于是

$$
\Lambda=\sum_{j=1}^5(-1)^{j-1}\binom5j V^{*j}*\mathbf1^{*(j-1)}*\log
$$

在该范围逐点成立。[Heath](../lean/ShortIntervalChenAsterHeath.lean) 的 fifth_sum 已验证这条恒等式。

对至多十个变量作平滑二进分割，$V$ 的硬截断保留在相应系数上。各变量尺度乘积与 $H$ 相差至多固定常数，令 $h$ 为其底 $N$ 对数。有 $h\ge0.81699$ 且 $h\le1+o(1)$。极小变量可按尺度 1 归入第一层。写 $\tau=0.302,\ g=h-2\tau\ge0.21299$。所有 $V$ 因子的指数至多 $0.2+o(1)$。按下列三种情形处理。

1. 一个因子的指数超过 $h-\tau$。它只带平滑权，可能再乘一个对数。固定其余因子后是 Type I。
2. 有一组因子的指数和在 $[\tau,h-\tau]$ 中。按这组与补集形成 Type II，两侧任意系数都至多 $N^{o(1)}$。
3. 其余情况恰有三个因子的指数大于 $g$，都只带平滑权或对数。设它们的指数为 $u\le v\le w$，其余之和为 $\sigma$，则

$$
u+v+w+\sigma=h,\quad 2\sigma<3\tau-h,\quad w+\sigma<\tau.
$$

第三种的证明很短。若某一组指数和小于 $\tau$，加入一个不超过 $g$ 的因子后仍小于 $\tau$，因为不允许落进长度为 $g$ 的闭区间。故每个大因子与所有小因子合在一起仍小于 $\tau$，大因子数至少为 3。又 $4g>h$，所以恰为 3。把三个严格不等式相加即得 $2\sigma<3\tau-h$。这一分类已由 [Trichotomy](../lean/ShortIntervalChenAsterTrichotomy.lean) 的 trichotomy 验证。

Type I 中固定的其他变量乘积至多 $N^{\tau+o(1)}$。若该乘积不与 $q$ 互素则整行消失。否则用 $q=ab$ 展开 $M_q$，每项为 $\mu(b)/\varphi(b)$ 乘一个模 $a$ 同余和一个与 $b$ 互素的条件。对互素条件容斥，单位长度的总主项是 $\sum_{b\mid q}\mu(b)/q=0$，区间端点误差 $O(\tau(q)^2)$，这里 $\tau(q)$ 为约数个数。对光滑权作分部求和，总代价至多 $N^{0.410+0.302+o(1)}$。

## 3. Type II 用两次不同的分组

先将 $p,r,s$ 各自按二进区间分层，固定三者的尺度后才作 Cauchy 和 Poisson。可在每一非空层选实际素数作为尺度代表。层内至多常数倍的变化只改动 $O(1/\log N)$ 的指数，分层数为对数的固定次幂。

写较短侧长 $N^a$，长侧长 $N^b$，$a+b=h,\ 0.302\le a\le b$，沿用[主记录 §7](rectangle.md) 的 $L_{\rm short}=N^a,\ M=N^b$。在本节 $p_0,r_0,s_0$ 表示三素数的指数，$d=p_0+r_0+s_0$。每个尺度区间再分固定比例的小盒，使有贡献的盒子在长边向外稍扩张后仍避开乘积 $N$。硬窗口用主记录 §7.7 的有限 Fourier 分离。只损对数。

### 3.1 短边指数至少 0.349

取 $X$ 为 $ps$ 的尺度，$Y$ 为 $r$ 的尺度，$x=p_0+s_0,\ y=r_0$。这时 $x\le0.3478$，使用主记录 §7 的四标签估计即可。包括非对称长宽的全部余量在 §3.3 核算。

### 3.2 短边指数在 0.302 与 0.349 之间

取 $X$ 为 $p$ 的尺度，$Y$ 为 $rs$ 的尺度，$x=p_0,\ y=r_0+s_0$。按主记录 §7.2–7.3，第一次 Cauchy 后保留同余模数 $c\asymp P=X/t$。先删 $n=n'$ 和第一对 $y_1,y_2$ 有公共素因子的项。因为 $y_1,y_2$ 的素因子都大于 $N^{0.047}$，可取任何充分小的固定 $\eta>0$，删去的正是所有 $(y_1,y_2)>1$ 的情形，代价相对上界 $N^{o(1)}(N^{-\eta}+P/L_{\rm short})$。沿长边作 Poisson，非零频率 $h_1$ 至多 $O(N^\eta H_t)$ 个，$H_t=PY^2/M$。其与 $y_1 y_2$ 互素。

现在固定 $y_1$ 和 $y_2$ 中的 $s$ 因子，记 $y_2=s_2 r_2$。把 $y_1,s_2$ 连同 $c,n,n'$ 留在第二次 Cauchy 的外层，内层只对 $r_2$ 及频率取和。令 $T$ 为 $r_2$ 的尺度，则 $y_1,s_2$ 的外层选择数 $O(Y^2/T)$，内层归一化模数权变成 $1/T$。第二次展开的另一份为 $y_4=s_2 r_4$ 和 $h_2$，而 $y_1$ 沿用。更明确地说，令 $S_t$ 为主记录 §7.3 在第一次平方展开后留下的非对角和。外层 $(c,n,n',y_1,s_2)$ 的选择数为 $O(L_{\rm short}^2Y^2/T)$，所以
$
\frac{|S_t|^2}{(ML_{\rm short}^2/P)^2}
\ll \frac{1}{L_{\rm short}^2 Y^2T}
\sum_{c,n\equiv n'(c),y_1,s_2}\psi_n\psi_{n'}
\left|\sum_{r_2,h_1}w K\right|^2,
$
其中权和局部和沿用主记录 §7.3，内和只含 $y_1$ 与 $y_2$ 互素的项。判退化的整数为

$$
Z_0=h_1r_4-h_2 r_2.
$$

当 $Z_0=0$，由 $(h_i,r_{2i})=1$ 可知 $r_2=r_4$ 且 $h_1=h_2$。归一化损失为 $N^{O(\eta)}H_t/T$。

当 $Z_0\ne0$，对 $n,n'$ 分别按 $cy_1$ 和 $c\operatorname{lcm}(y_2,y_4)$ 完成，保留 $n\equiv n'\bmod c$。$c$ 上的逆元相位模各素因子同时按 $Z_0$ 判断。在 $y_1$ 处的两相位相减，在 $s_2$ 处也相减，去掉单位因子后的非零判据还是 $Z_0$。每个常数交叉项含 $1/(\ell-1)$，在模素数 $\ell$ 的和上只损常数。若 $r_2\ne r_4$，两处各自给平方根节省。若相等，直接放弃这两处节省，损 $O(T)$，由选择数少 $T$ 倍抵消。余下的退化因子为 $\sqrt{(c y_1 s_2,Z_0)}$。固定 $r_2,r_4,h_1,h_2$ 后，对 $c,y_1,s_2$ 分别用约数计数平均，代价 $N^{o(1)}$。沿用主记录的完全和估计，双完成后的相对代价为

$$
N^{O(\eta)+o(1)}
 H_t^2\,\frac{(1+PY/L_{\rm short})(1+PYT/L_{\rm short})}{\sqrt P\,Y\sqrt T}.
$$

在 $t=p$ 的分支 $c=1$，也直接适用。所有代价随 $P$ 单调递增，非零频率集合为空时只需支付快速衰减尾部。

### 3.3 统一余量

两种分组都有 $x+y=d$。在 §3.1 取 $(t_1,t_2)=(r_0,r_0)$，在 §3.2 取 $(0,r_0)$。三项代价的指数上界分别为

$$
\begin{aligned}
 &x-a,\\
 &x+2y-b-t_1-t_2,\\
 &2(x+2y-b)+(x+y+t_1-a)_++(x+y+t_2-a)_+
       -x/2-y-(t_1+t_2)/2.
\end{aligned}
$$

只要 $h=a+b\ge 0.81699$，在上述素数带和相应边长条件下，三项都至多 $-0.001$。例如中间块最紧的第三式化为 $(7d+3y+r_0-4h)/2$，其中 $7d+3y+r_0\le3.2616$。这部分已由 [Triple](../lean/ShortIntervalChenAsterTriple.lean) 的 all_type_two、price_mono 以有理数验证。选 $\eta$ 充分小，容许两次开平方和调和损失，仍得某个固定幂次节省。

## 4. Type III 的三个平滑因子

### 4.1 三维 Poisson

以 $HN^{-\epsilon}$ 为尺度平滑素数窗口两端。已分解的每一项在 $n$ 上有约数型点值界，因此总损失 $\ll H N^{-\epsilon+o(1)}$。对平滑后窗口关于 $n/H$ 作 Mellin 反演，截断到 $|t|\le N^{2\epsilon}$；高次分部积分给任意幂的尾部节省，所用 Mellin 权绝对积分至多 $N^{O(\epsilon)}$。这样可分离三个大变量的权。只在这一类上做平滑即可。

固定小因子的值，积记为 $c$，选择数 $\le N^{\sigma+o(1)}$。若 $(c,q)>1$ 则无贡献。三个大因子的尺度记 $U_i=N^{u_i}$，其中 $(u_1,u_2,u_3)=(u,v,w)$。权是固定光滑分割函数乘一个 Mellin 相位，至多再乘一个对数。三维 Poisson 提出 $U_1U_2U_3/q^3$，每维频率限制到 $|h_i|\le H_i=N^{d-u_i+4\epsilon}$。由于 $d\ge0.4087$ 且 $w<0.302$，三个频率范围都趋于无穷。区间外的总误差用任意高阶分部积分处理。

对素数 $v_0\mid q$，下面临时写 $p=v_0$。若任意一个频率模 $p$ 为零，沿该变量先求和即为零。三频率均非零时，局部未归一化和为

$$
p\left(\mathrm{Kl}_{3,p}(\kappa_p h_1h_2h_3)+\frac{1}{p(p-1)}\right),\quad
\mathrm{Kl}_{3,p}(z)=p^{-1}\sum_{x,y\ne0}e_p(x+y+z/(xy)).
$$

这里 $\kappa_p=N\bar c\,\overline{q/p}^{\,3}\bmod p$，整体符号按 傅里叶变换约定 同时调整。公式来自在单位群上固定第三变量的命中值，对前两变量作非零伸缩，三份未命中单位和各为 $-1$。[Local](../lean/ShortIntervalChenAsterLocal.lean) 以有限域加法特征验证了零频消失和这一公式，文件中的 kl3 是未除以 $p$ 的和。以 $K(r)$ 表示所有归一化局部括号的积，非单位 $r$ 处定义为零。三维完整和即 $q K(h_1 h_2 h_3)$。

### 4.2 乘法相关和

对 $p\nmid ab$，考虑 $K_p(ar)\overline{K_p(br)}$ 在 $r$ 上的完全加法 Fourier 和。非零线性扭曲由 [Fouvry、Kowalski、Michel，Corollary 3.4](https://people.math.ethz.ch/~kowalski/sums-of-products.pdf) 给 $O(\sqrt p)$。取奇秩 3、两项、线性伸缩 $r\mapsto ar,br$，第二项取共轭。该推论对非零加法扭曲不要求两个伸缩不同。掩码的常数修正损失 $O(1)$，例如用定义直接得 $|\mathrm{Kl}_{3,p}|\le p$，再乘 $1/(p(p-1))$ 求和即可。

零扭曲时直接计算。对非主乘法特征，归一化局部函数的乘法 Fourier 变换为高斯和的三次方除以 $p$，绝对值 $\sqrt p$。主特征变换被常数修正恰好消掉。因此相关和为 $p\,1_{a=b\bmod p}-p/(p-1)$。也可直接对定义作两次正交计算。[Unitary](../lean/ShortIntervalChenAsterUnitary.lean) 和 [KlThree](../lean/ShortIntervalChenAsterKlThree.lean) 已由 Lean 证明这一精确相关式，center3_corr 的未归一化版本两边都多一个 $p^2$。

CRT 后，对于 $l,l'$ 均与 $q$ 互素，任意长度 $O(B)$ 的整数区间有

$$
\left|\sum_r K(rl)\overline{K(rl')}\right|
\ll N^{o(1)}\sqrt{(q,l-l')}\left(B/\sqrt q+\sqrt q\right).
$$

这里用通常的区间 Fourier 完成。当 $l=l'$ 时分别处理零频和非零频。零频总贡献 $O(B)$，非零加法频率 $k$ 的完全和至多 $O(\sqrt{q}\sqrt{(q,k)})$。由于 $\sum_{1\le k\le q}\sqrt{(q,k)}/k\le \tau(q)(1+\log q)$，区间和为 $O(B+\sqrt q \tau(q)\log q)$。下文 $B$ 的指数至少 $2\cdot0.4087-2\cdot0.302=0.2134>0.205$，故对角项为 $O(B)$。

### 4.3 汇总损失

取 $r=h_1h_2,\ l=h_3$，写 $B=H_1H_2,\ T=H_3$。零频已消失。按 $r$ 合并的系数模至多 $N^{o(1)}$，由约数界可知。$l$ 系数与之分离。对 $r$ 做 Cauchy，补到所有 $|r|\le B$。非对角用

$$
\sum_{0<|k|\le2T}\sqrt{(q,k)}\ll T N^{o(1)},
$$

可由对每个 $z\mid q$ 数长为 $2T$ 的非零倍数直接得到。于是频率总和的模至多

$$
BT\,N^{o(1)}(T^{-1/2}+q^{-1/4}+q^{1/4}B^{-1/2}).
$$

乘回 $U_1U_2U_3/q^2$，对模数和冻结小变量求和，除以 $H$，未计括号前代价为 $N^{2d-h+\sigma+O(\epsilon)+o(1)}$。因此三项分别需要

$$
2d-h+\sigma <
 \min\left(\frac{d-w}2,\frac d4,\frac{2d-u-v}2-\frac d4\right).
$$

[Triple](../lean/ShortIntervalChenAsterTriple.lean) 的 all_type_three 对整个家族和所有合法 $u,v,w,\sigma$ 验证了右边至少多出 $0.0024$。例如第三项减去左边至少是 $2h/3-5d/4-2\sigma/3\ge h-\tau-5d/4\ge0.00249$。固定 $\epsilon$ 充分小，所有截断、平滑和二进分割的代价均可吸收。结合前三种情形，即得 (1) 的纸面推导。

## 5. 从本原偏差回到普通的同余条件

真因子 $1<d_0<q,\ d_0\mid q$ 满足 $N^{0.0471}\le d_0\le N^{0.3624}$。对所有窗口内素数 $\ell$，有 $\ell>q$，因而

$$
1_{\ell\equiv N\bmod q}-\frac1{\varphi(q)}
=\sum_{\substack{d_0\mid q\\d_0>1}}
  \frac{M_{d_0}(\ell)}{\varphi(q/d_0)}.
$$

固定 $d_0$ 后，汇总系数为 $a_{d_0}=\sum_{q\in\mathcal Q,d_0\mid q,d_0<q}\lambda_q/\varphi(q/d_0)$，权的绝对值总和至多 $\sum_{e\le N}1/\varphi(e)=N^{o(1)}$。真因子按尺度各自用上述点值界去除素数幂，再用[主记录 §8](rectangle.md) 的立方根 Vaughan 分解。单变量部分代价 $\ll H^{1/3}N^{0.3624+o(1)}$。在双线性部分，按 $d_0\asymp D_0$ 分层，置两边尺度为 $U,V$，均 $\gg H^{1/3}$ 且 $UV\asymp H$，再按主记录 §7.7 去耦乘积窗口。用主记录 §5.1 所述本原特征展开，Cauchy 和两边[乘法大筛](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Parkcitylectures.pdf#page=49)，除以 $H$ 后至多

$$
N^{o(1)}\frac{\sqrt{(U+D_0^2)(V+D_0^2)}}{D_0\sqrt{UV}}
\ll N^{o(1)}(D_0^{-1}+U^{-1/2}+V^{-1/2}+D_0/\sqrt H).
$$

各项都有固定幂次节省。因此 (1) 还给出

$$
\sum_{q\in\mathcal Q}
\left|\sum_{\substack{L<\ell\le R\\\ell\ {\rm prime}\\\ell\equiv N\bmod q}}\log\ell
-\frac{1}{\varphi(q)}
 \sum_{\substack{L<\ell\le R\\\ell\ {\rm prime}}}\log\ell\right|
\ll H N^{-\delta'}
$$

对某个 $\delta'>0$ 成立。若把总素数对数和改为 $R-L$，用 $\sum_{q\in\mathcal Q}1/\varphi(q)\le8\sum_{q\le N}1/q\ll\log N$，再按经典素数定理可得任意固定次的对数节省。本稿不以此主张幂次版本的素数定理。

例如在第一组区间里取 $\eta=10^{-4}$。Type II 归一化二次矩最坏的损失为 $8\eta$，仍可省 $0.0002$，第一步大公因子部分省 $\eta$，两次开方后可留 $0.00005$。Type III 取 $\epsilon=10^{-5}$，Mellin 权和三次截频最多损 $14\epsilon$，另有边界节省 $\epsilon$。故保守取 $10^{-6}$ 足够，常数及充分大门槛不在此数值化。

本稿没有证明原题在任意合法偶数和窗口下的正下界。还需要控制其余模数形状、更高的分布层和移动窗口。所列外部解析工具均为纸面输入，没有将它们以公理方式添加到 Lean。

## 6. 一块连续的可用区域

保留 $\tau=0.302$，把 §3 的分界点改成 $a_0=p_0+s_0+0.0001$。以下各字母仅表示三个素数的底 $N$ 指数，省略下标 0。令 $d=p+r+s$，如满足

$$
\begin{gathered}
0.2\le p\le0.3019,\quad 0.001\le s,\quad s+0.0001\le r\le0.1,\quad p+3r\le0.4999,\\
0.4086\le d\le0.4119,\quad 2d+s-r\le0.81679,\\
7d+3(r+s)+r\le3.26776,\qquad 7d+5r\le3.26776 ,
\end{gathered}
$$

则 §3.3 的两组估计在各自范围上都有 $0.0001$ 余量，§4.3 的三个比较也都有 $0.0001$ 余量。Type I 仍有 $d+\tau<0.714$。在 §5 改用真因子的统一上界 $d-s=p+r\le0.4019$，下界 $0.001$。取例如 $\eta=10^{-5},\epsilon=10^{-6}$，仍得 (1) 和 §5 的普通偏差对某个固定正幂成立。边界按每层选一个实际三元组为代表，固定倍数的变化吸收到常数里。

[成员和余量](../lean/ShortIntervalChenAsterCone.lean) 由 Lean 的 two、three、range_one、range_two 验证。除 §1 外，另一个满足条件的闭盒是

$$
p\in[0.30186,0.30190],\qquad
r\in[0.05830,0.05840],\qquad
s\in[0.05116,0.05120].
$$

其总指数在 $[0.41132,0.41150]$。该文件的 ceiling 还证明这组充分条件强制 $d<0.41165$。这个上限只描述当前的分组，不能解释成素数分布的极限，更不代表已覆盖所有 $d\le0.41150$ 的模数。
