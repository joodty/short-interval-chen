# 同一单标记权的逐点余量与反射上界

2026 年 12 月 15 日 · joodty 与 GPT · 待独立复核的纸面论证

## 1. 先看结论

用[原题和窗口](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/README.technical.md)以及 [projection §1](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的完整单标记系数。记 $m\in I=(l,R]$，$n=N-m$，$W=R-l$，$h=\log_N H$，$x=\log_N\max(H,R)$，$Z=\log N$，$S=\mathfrak S(N)$，$B=SW/Z$。记 $C$ 为符合原题的素数个数。令
$$
 D=\lfloor N^\delta\rfloor,\quad L=\lfloor N^\ell\rfloor,\quad
 A_v=\sum_{v\mid j}c_jv/j,\quad K_v(n)=\prod_{p\mid v}(1_{p\mid n}-1/p),\quad
 T=\sum_{m\in I,\ m\ {\rm prime}}\log m
                      \sum_{L<v\le D}A_v K_v(N-m).
$$
下文 $v$ 限于与 $2N$ 互素的平方自由数。$p$ 表示素数。两个窗口用相同的标记范围 $\alpha=.095,\beta=.346$。

|情形|$\delta$|$\ell$|反射半径指数 $d$|只重算主项的净余量|再扣回平方权损失后|
|---|---:|---:|---:|---:|---:|
|$R\le H$|.4945|.40849|$.31699x/(2\cdot.817)$|$>.01322$|$>.01486$|
|$R>H$|.498|.37124|$.37124x/2$|$>.01367$|$>.01539$|

具体地，使用下列经典分布、线性筛与大筛输入，推得
$$
       Z C\ge T+(M-o(1))B,\qquad
       M=.01486\text{ 或 }.01539.                                      \tag{1}
$$
因此对全部充分大的 $N$，**分别证出 $T\ge-.0144B$ 和 $T\ge-.0149B$ 即足以得到 $C\ge10^{-4}SH/Z^2$**。这里 $W/H=1/4+O(1/H)$。不要求预先指定 $10^{-4}$ 时，可再略微放宽。这里没有证明 $T$ 满足所需下界。早期 $-.0047B$ 是充分判据，不能把新旧判据的差记成对 $T$ 实际值的改善。先前人工删素信号 $<-.0096B$ 只给出了一个方向的界，也不能据此判定它落在新预算内。

[复算](margin_check.py) 只检验明确的不等式和数值积分。本文不使用项目中的谱估计、未验证的几乎处处界、或未证的高模数素数分布。解析输入的适用性和组合仍需独立核查。[分层版](layers.md) 保留同一组原始系数，进一步改进第 4 至 6 节。

**为什么新旧数字相差这么多。** 本机早期推导的 HourNearSigned 和 HourFarSigned 在直筛分别只保留了 $2.192272,2.289982$，HourNarrowTransfer 给反射扣款 $2.18635,2.28473$。两者相减为 $.005922,.005252$，再扣小误差、给真项留正下界，HourPure 取共同值 $.0047$。这次大部分增加来自重算直筛积分。只有表中最后两列之间的变化来自合数必占的平方权。这些旧常数仅用于解释对比，下面不需要旧推导作为数值输入。

## 2. 从筛权到同一个 $T$

取[原定义](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/README.md)中的 $z=\lceil(D+1)^{\alpha/\delta}\rceil$，近端把 $.498$ 换成 $\delta$。无标记行是级别 $D+1$ 的下 Rosser 筛，带标记 $z\le P\le N^\beta$ 的行是 $-1/2$ 乘级别 $\lfloor D/P\rfloor+1$ 的上筛。首颗内部素数还须过立方检验，原截点 $z_P$ 保持不变。各行的筛因子与 $2N$ 互素。单个 $c_j$ 的绝对值至多 1。

在 $m$ 是窗内素数的情形，小于等于 $D$ 又整除 $N$ 的素数不可能整除 $n$。令 $i(n)$ 数标记区间内的不同素因子。由上下筛的方向，
$$
      G(n)=\sum_{j\mid n}c_j
            \le 1_{P^-(n)\ge z}(1-i(n)/2).
$$
即使在 $P\nmid n$ 时该行也按零计。对粗糙的 $n$，含素数平方者加权总成本至多 $O((WN^{-\alpha}+\sqrt N)Z)=o(B)$。若 $n$ 平方自由且粗糙，正分要求 $i\le1$。因为 $3\beta>1,\ \alpha+3\beta>1$，正分只可能来自真项或恰有一颗标记的三素数项。令
$$
     a(m)=\frac14\sum_{\substack{N-m=pqr\\p\ge N^\alpha,\ p\le N^\beta\\
                                   q,r>N^\beta}}1,\qquad 0\le a(m)\le\frac12, \tag{2}
$$
其中 $(q,r)$ 有序。它在要扣除的三素数项上为 $1/2$。重复因子的情形已另行计费。于是
$$
    Z C \ge \sum_{m\in I,\ m\ \mathrm{prime}}(\log m)(G(n)-a(m))-o(B).
$$

对平方自由数 $j$ 展开 $1_{j\mid n}=\sum_{v\mid j}(v/j)K_v(n)$。在单位剩余类均匀模型中，$K_v$ 的均值是 $1/(v\varphi(v))$。对 $v\le L$ 用 [Timofeev 短区间平均定理，见 Koukoulopoulos (1.1)](https://arxiv.org/pdf/1405.6592#page=1)。起点 $l\asymp N^x$，$W\asymp H$，若 $W>l$ 去掉末点即可。两端分别有 $h-x/2\ge .4085,.37125$，故 $L$ 留固定幂余量。由 $|A_v|\le1+\log D$，把 $K_v$ 按约数 $b\mid v$ 展开，余项的系数绝对值加总到每个 $b$ 至多 $O(Z^2)$，因 $\sum_{b\mid v,\ v\le L} b/v\ll Z$。高层的模型均值尾按 $1/(v\varphi(v))$ 绝对可和并省幂。因此
$$
    \sum_{m\in I,\ m\ {\rm prime}}(\log m)G(n)
              =T+W\sum_j c_j/\varphi(j)+o(B).
$$
由[线性筛的模型和与积分演算](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md#L457-L520)，把其参数换为本篇的数，设 $P_0=\delta/\alpha-1$，得
$$
 W\sum_j c_j/\varphi(j)\ge (\mathcal G-o(1))B,\qquad
 \mathcal G=\frac{2}{\delta}\left[\log\frac{P_0(\delta-\beta)}\beta
 -\int_3^{P_0}\frac{\log(v-2)}{v-1}\log\frac{v(P_0+1-v)}{P_0}\,dv\right]. \tag{3}
$$
这里 $4<\delta/\alpha<6,\ P_0<5,\ 1<(\delta-\beta)/\alpha<3$。内部上筛的截点指数为 $\min(\alpha,(\delta-\log_N P)/3)+o(1)$，取整改变参数 $o(1)$。$sF(s)$ 在 $1\le s\le3$ 恒定，故与引用中的积分一致。采用精确整数前缀时以 $D+1/2$ 或 $\lfloor D/P\rfloor+1/2$ 为模型级别即可。所有内层筛积都为 $(2e^{-\gamma}+o(1))S/\log z'$，其中 $z'$ 是对应截点。

## 3. 两个方向需要的短窗分布

下文两次用到同一项分布事实。令 $y\asymp N^\mu$ 在长 $W$ 的区间内，$y$ 是有界数目颗素数的乘积，各素因子指数有固定正下界。先对每颗素数限制独立的指数区间。假设可留出一颗素数，其余分成两组，**每一组**的乘积指数都比 $\mu-h$ 大固定量。则对与 $2N$ 互素的平方自由模数 $q\le N^\rho$，$\rho<h-\mu/2$ 且留有固定余量，有
$$
 \sum_q 3^{\omega(q)}
 \left|\sum_{y\equiv N\bmod q} b(y)-\frac{\sum_y b(y)}{\varphi(q)}\right|
     \ll_A W/Z^A.                                                    \tag{4}
$$
这里 $b$ 计上述有序分解，允许固定倍数。分组只须在所用二进盒上成立。总质量主项按普通素数密度的乘积计算。下面给出所需证明细节，尤其不能把短窗里的最后一颗素数直接按长窗密度替换。

* 先用[离散乘法投影](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloReflection.md#L266-L290)。固定 $y$，所有 $q$ 上从非单位因子产生的额外项之和至多 $\tau(N-y)(\prod_{p\mid y}(1+1/(p-1))-1)$，省固定幂。故只须估各本原导子投影绝对值之和，允许多花 $O(Z)$ 因子。加权版由平凡 $O(W/\varphi(q))$、Cauchy 与 $\sum 9^{\omega(q)}/\varphi(q)\ll Z^{18}$ 得到，先任取更高的对数节省。
* [对数编码与大筛](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloReflection.md#L75-L123) 取 $U=\lceil N^{\mu-h}Z^K\rceil$，模长取足够大的常数乘 $U$。$K$ 比所需省下的对数幂大固定量，可吸收全部二进盒。端点误差只涉及 $O(W/Z^K+1)$ 个整数。对每个整数按本原投影逐素数展开，全部投影绝对值和 $\ll Z^{O(1)}\tau(N-y)$，在这样的短段按约数对计数至多 $O(Z^{O(1)}(W/Z^K+\sqrt N))$。二进盒内对一组尺度为 $Y_i$ 的乘积，归一化和的均方（对频率和导子 $\le Q$ 的本原特征求和）为 $O(1+UQ^2/Y_i)$。同码乘积在 $O(1+Y_i/U)$ 的短段内，表示数有界，故原来的 Parseval 与乘法大筛证明仍适用。
* 对 $Q/2<q\le Q,\ Q>Z^F$，把留出的素数并入一组后作 Cauchy。按 $W$ 归一，费用至多
$$
     O\left(Z^{O(1)}
      \left(\frac1Q+\sqrt{\frac U{Y_1}}+\sqrt{\frac U{Y_2}}
                          +\frac{UQ}{N^{\mu/2}}\right)\right).
$$
指数条件逐一成立，$F$ 可取足够大。
* 低导子时只对预留素数作[连续插值和小模数扭曲素数定理](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloReflection.md#L125-L190)。所需扭曲频率小于 $N^{.20}$，因 $\mu-h\le.183$。所用无零区见 [Thorner–Zaman (2.4)](https://arxiv.org/pdf/2108.10878#page=5)。低高度另用经典无零区和 Siegel 界排除可能的实零，充分大门槛可非有效。先固定 $K$，再选 $F$，最后取足够高的低导子替换精度。原证明中预留素数的幂下界可换成任何固定正数。替换误差省任意固定对数幂，其余两组的归一化均方为 $O(1)$，故可以加总。只剩模一的积分。还原后，先对预留素数积分，其他素数用倒数和。固定指数盒的边界可由内外矩形逼近，取极限所得密度为 $W/Z$ 乘
$$
                 \prod_{j\ne 0}\frac{du_j}{u_j}
                   \frac1{\mu-\sum_{j\ne0}u_j},
$$
其中 $u_0$ 是预留素数的指数。这里 $y\asymp N^\mu$ 的误差使总指数只变 $O(1/Z)$。若预留素数指数碰到盒边界，用宽度趋零的外层条带控制即可。对下文非矩形区域，只先在固定外盒上应用 (4) 和上筛，做完主项再令盒宽趋零。无需声称任意斜切区域也满足 (4) 的任意对数幂误差。

应用于 (2) 时 $\mu=1$，预留 $p$，另两颗指数 $>.346$，而 $2d<h-.5$ 一致成立。于是 (4) 给出 [selberg (1)](selberg.md)，且
$$
       \sum_{m\in I}a(m)=(I_0+o(1))W/Z,\quad
       I_0=\frac12\int_\alpha^{1-2\beta}
              \frac{\log((1-u-\beta)/\beta)}{u(1-u)}\,du.            \tag{5}
$$
(2) 的系数 $1/4$ 乘另两颗有序素数的积分 $2\log((1-u-\beta)/\beta)/(1-u)$，得到 (5)。

## 4. 找到一定占用平方权的合数

取 $D_*=N^d$，$u=x/d$，有 $5.15<u<5.39$。在本节和第 5 节，**素因子的指数改以 $D_*$ 为底**。只用 [selberg §2](selberg.md) 的平方上界与单因子近似，按其中的最优系数令 $L_*(m)=\sum_{j\mid m,\ j\le D_*}\lambda_j$，两边归一化得到
$$
 \mathcal U=2I_0/d,\qquad
 \frac{Z^2}{SW\mathcal U}\sum_{m\in I}a(m)L_*(m)^2\le1+o(1).          \tag{6}
$$
待上界的素数都有 $L_*=1$。只在以下选出合数时抛掉 $(m,N)>1$ 及大素数平方，损失 $o(1)$。当 $t<1/2$ 时，余因子的粗糙性已排除 $p^2$；其余重复素数至少为 $D_*^{1/2}$，用 [selberg §2](selberg.md) 的平方尾即可。下称“质量”均指把 $a(m)$ 乘 $Z^2/(SW\mathcal U)$ 后的质量。

选择 $m$ 的最小素因子 $p$，指数 $t\in[.01,.65]$。要求 $m/p$ 没有指数低于 $v=\max(t,1-t)$ 的素因子。每个 $m$ 只选一次，且必为合数。用 (4) 在 $p\mid m$ 后的剩余级别 $D_*^{2-t}$ 上作线性下筛，$(2-t)/v\in(2,3]$，故选中质量对 $dt/t$ 具有以下积分下界：
$$
             A(t)=\frac{2}{2-t}\log\frac{2-t-v}{v}.                  \tag{7}
$$
确切含义是对任意固定非负分段连续权积分，允许 $o(1)$ 误差。这使用 $sf(s)=2e^\gamma\log(s-1)$、筛积 $2e^{-\gamma}S/(vdZ)$ 和素数倒数和。固定一颗或下文两颗宏观素因子后，筛法误差按模数合并至多重复有界次。已固定素因子从筛积删去的相对误差为 $o(1)$。排除 $p\mid N$ 等大因子不会改变主项。若小素因子与 $N$ 有共同因子，可在全序列先删 $(m,N)>1$，由 $n$ 粗糙和约数界可知 (4) 仍成立。

从 $m/p$ 取出全部 $\le D_*$ 的素因子，共 $j$ 颗，指数为 $1-z_i$，$0\le z_i\le1-v$。任意两颗小素因子的乘积至少为 $D_*$，等号即使出现也只贡献 $o(1)$ 的系数。因此
$$
                L_*(m)=s+o(1),\qquad s=t-\sum_{i=1}^j z_i.
$$
取分段常数 $0\le r=r(t)\le\min(.1,t)$，用
$$
                         s^2\ge r^2-(r^2-s^2)_+ .
$$
(7) 提供 $r^2 A(t)$。现在只需控制 $|s|<r$ 的费用。$j=0$ 时没有费用。$j\ge6$ 时小因子积指数 $j+s>u$。$j=5$ 时余积指数 $u-5-s+O(1/Z)$ 严格在 0 和 1 之间，余积既不可能为 1，也不可能全由 $>D_*$ 的素数组成。

当 $j=1$ 时，另一颗指数为 $1-t+s$。在两颗都固定后用剩余级别 $D_*^{1-s}$ 作上筛，截点取 $D_*^{(1-s)/3}$，已选余积自动合格。归一化后，费用对 $dt/t$ 至多
$$
           \int_{(2t-1)_+}^{r}
               \frac{2(r^2-s^2)}{(1-t+s)(1-s)}\,ds,                 \tag{8}
$$
空区间取零。常数 2 来自 $4I_0/(d\mathcal U)$。

## 5. 反过来筛掉 $N-m$ 上的小素因子

还需 $j=2,3,4$。取出上述 $1+j$ 颗后，剩余 $m$ 因子的乘积指数为 $w=u-j-s+O(1/Z)>1$。先把它按大于 $D_*$ 的素因子个数展开。有序排列除以阶乘，在无平方时不重计。把 (4) 用在 $y=m$ 上，$\mu=x$，预留最小素因子 $p$。一组是 $j$ 颗中等因子（合计指数至少 1），另一组是所有大因子。换回 $N$ 底，两组均至少 $d$，且 $d>x-h$ 有固定余量。取 $\rho=3\alpha=.285<h-x/2$。在 $N-m$ 上只筛掉小于 $N^\alpha$ 且不整除 $2N$ 的素因子，且用 $a(m)\le1/2$。线性上筛给出含权乘子至多
$$
                           (2+o(1))S/(\rho Z).
$$
原序列的无权密度由第 3 节给出。余积所有可能的分解合并后为
$$
      \frac{W}{dZ}\,\omega(u-j-s)\frac{dt}t
                         \frac1{j!}\prod_{i=1}^j\frac{dz_i}{1-z_i}.
$$
这里 $\omega$ 为 Buchstab 函数。具体地，对 $k$ 颗指数 $\ge1$ 的大素数把 $k$ 重卷积 $1_{y\ge1}/y$ 除以 $k!$ 后相加。将和乘以自变量，利用 $k$ 个位置的对称性即得 $w\omega(w)=1+\int_1^{w-1}\omega(y)\,dy$，积分上限不足 1 时取零。$w\ge1$ 有 $\omega\le1$，而 $w\ge2$ 有 $\omega\le3/5$。后者在 $[2,3]$ 由 $(1+\log(w-1))/w$ 得出，其后按单位区间归纳。因此 $j=2,3,4$ 可分别取 $b_j=3/5,3/5,1$。

对 $\sum z_i$ 的密度，先卷积两颗余因子。令 $H_*=1-v\le1/2$，两重密度在 $0\le y\le H_*$ 为 $-2\log(1-y)/(2-y)$，在 $H_*\le y\le2H_*$ 为 $2\log((1+H_*-y)/(1-H_*))/(2-y)$。前段递增，后段递减。因此其余 $j-2$ 个积分只需乘各自的总量，得到上界
$$
               M_j(v)=\frac{2\log(1/v)}{1+v}\,\log(1/v)^{j-2}.
$$
把 $(r^2-s^2)_+$ 对 $s$ 积分，换回 (6) 的质量单位，总费用对 $dt/t$ 至多
$$
      r^3 C(v),\qquad
      C(v)=\frac{4}{3\rho I_0}\sum_{j=2}^4\frac{b_j M_j(v)}{j!}.      \tag{9}
$$
这一步用到了 (2) 的支撑、上界以及真正整数 $m$ 的因子分解。若只知道 (6)，一般序列在 $s=0$ 附近可能过度集中。

## 6. 常数复核

[整数区间程序](margin_check.py) 用 $1/2000$ 分格。对 $[a,b]$ 取 $v_0=\max(a,1-b)$，$\lambda=\max(0,2a-1)$。在 (7) 用 $2/(2-a)$，对数真数在 $.5$ 左、右分别下取 $1/(1-a)$ 与 $2(1-b)/b$，所得下界记为 $A_0$。在 (8) 用分母下界 $(1-b+\lambda)(1-\lambda)$，这是因为 $s\in[\lambda,r]$ 且 $r\le.1$，$s\le a$，函数 $(1-b+s)(1-s)$ 凹，右端若较小还须检查。左半段 $\lambda=0$ 且 $s\le b$ 即够，右半段 $b\ge.5$，在 $[0,.1]$ 上递增。令 $B_0=2/((1-b+\lambda)(1-\lambda))$，再以 $I_0>.21196$ 代入 (9) 的 $C(v_0)$ 取上界 $C_1$。每格可保证的增益至少为
$$
  \frac{b-a}{b}\max_{r}\left( A_0r^2-C_1r^3
       -1_{r>\lambda}B_0(2r^3/3-\lambda r^2+\lambda^3/3)\right).
$$
最大值只在 $0,2A_0/(3C_1+2B_0),2A_0/(3C_1),\lambda$ 分别与 $a,.1$ 取小后比较。总计严格大于 $.0007527$。故 (6) 至少有这一比例被合数占用。乘回素数对数 $\log m=xZ+O(1)$，反射扣款按 $B$ 归一至多 $(1-.0007527)2xI_0/d+o(1)$。

(3)、(5) 各分 8192 段用复合梯形公式。对 (3) 的三个因子 $\log(v-2),1/(v-1),\log(v(P_0+1-v)/P_0)$，函数及前两阶导数绝对值可取上界 1，其中第三个因子的二阶导数改用 $1+1/9$。故乘积的二阶导数界 10 足够。(5) 的被积函数写为 $(1/u+1/(1-u))\log((1-u-\beta)/\beta)/2$，对两因子可分别取 $(13,114,2340)$ 与 $(1,3,9)$，故二阶导数界 3000 足够。对数用 $2\operatorname{arctanh}((y-1)/(y+1))$ 前 64 项和几何尾界，所有比较都用整数或有理数，打印小数仅供阅读。最终
$$
  I_0\in(.21196227,.21196235),\qquad
  \mathcal G>2.198442\ \text{或}\ 2.2975035.
$$
这给出第 1 节的两行。没有把多标记稿的其他价格或另一些分母族的调和比例加入 (1)。
