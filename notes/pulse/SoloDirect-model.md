# 一个孤立目标的检验模型

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

**2026 年 12 月 14 日 · 本地解析稿**

这份补充稿只检验一种推理。对单个固定目标，能否靠非负性和低模数分布，推出[直筛稿](SoloDirect.md)中的高层有符号余项也小？下文构造一类具体的整数权。即使低层达到平方根范围，且整行标记误差也有幂次节省，另一行所需的消去仍会失败。

权随目标改变，不要求落在素数上，未对它施加真实素数所需的额外双线性条件。不能据此断言原题有反例，也不能据此排除所有单目标方法。本文没有使用程序搜索或浮点优化。

## 1. 精确结论

令 $X$ 充分大，$H=\lceil (2X)^{0.817}\rceil$，$A=0$，$I=(\lfloor H/4\rfloor,\lfloor H/2\rfloor]$，$W=|I|$。取 $X\le N\le 2X$，$N=2P$，$P$ 为奇素数。这里所有窗口均符合直筛稿条件。采用其中的 $\alpha=0.095,\ \beta=181/600,\ D=0.477,\ z=N^\alpha$ 及 Rosser 权 $\lambda^\pm$。定义
$$
 E_q^*(N)=\sum_{\substack{n\in I\\ n\equiv N\bmod q}}a_N(n)-\frac W{\varphi(q)}
 \quad ((q,N)=1) .
$$
有绝对常数 $c>0$。除 $o(X/\log X)$ 个上述 $N$ 外，对每个 $N$ 均可选非负权 $a_N(n)\ll\log\log X$，只支撑在奇数上，满足
$$
 \sum_{\substack{q\le X^{0.4085}\\(q,N)=1}} |E_q^*(N)|\ll W X^{-0.004},\qquad
 \sum_{\substack{z\le\ell\le N^\beta\\ \ell\ \mathrm{prime}}}
 \sum_{j:\lambda_j^+(N^D/\ell,z)\ne0}|E_{\ell j}^*(N)|
 \ll W X^{-0.004}. \tag{1}
$$
但
$$
 \sum_q\lambda_q^-(N^D,z) E_q^*(N)\le -c\,W/\log X. \tag{2}
$$
低层甚至可到 $\sqrt H$。这里的分布只针对 $n\equiv N\bmod q$，没有对其余可逆剩余类作保证。$q=1$ 已保证总质量为 $W+O(WX^{-0.004})$。所有隐常数均独立于 $X,N$。

## 2. 构造与整体思路

取五个中心
$$
 (t_1,t_2,t_3,t_4,t_5)=(0.0942,0.0932,0.0922,0.065,0.0645),\qquad w=0.00005.
$$
令 $\mathcal P_i$ 收集指数 $\log_X l\in(t_i-w,t_i+w)$ 的素数。记 $\mathcal Q$ 为每层各取一素数的乘积。任意 $Q=p_1\cdots p_5\in\mathcal Q$ 都满足
$$
 0.40885<\log_X Q<0.40935,\qquad
 \log_X(p_1p_2p_3p_4^3)<0.47490 .
$$
于是 $Q$ 严格高于 $\sqrt H$，五个位置通过下筛的第 2、4 处检验。第 6 处非常重要，详见第 4 节。

对奇数 $m$ 令
$$
 B(m)=2C_2\prod_{\substack{l\mid m\\l>2\ \mathrm{prime}}}\frac{l-1}{l-2},
 \qquad C_2=\prod_{l>2\ \mathrm{prime}}\left(1-(l-1)^{-2}\right).
$$
偶数上置零。取
$$
 G(m)=\prod_{i=1}^5\sum_{l\in\mathcal P_i}\left(1_{l\mid m}-\frac1l\right),\qquad
 a_N(n)=B(N-n)(1+\epsilon G(N-n)).
$$
在 $1\le m\le 2X$ 上，$G(m)$ 一致有界。每层至多有常数个素数整除 $m$，而 Mertens 公式使每层倒数和有界。固定一个足够小的绝对常数 $\epsilon>0$，使括号在 $[1/2,3/2]$ 内。$B(m)\ll\log\log X$ 由 Mertens 公式得到，可在 $\log X$ 处分割素因子，大于该界的因子个数至多 $O(\log X/\log\log X)$。由于 $N$ 为偶数，权在偶数 $n$ 上为零。

定义
$$
 U(q)=\prod_{i=1}^5\sum_{\substack{l\in\mathcal P_i\\l\mid q}}(1-1/l)
     =\sum_{\substack{Q\in\mathcal Q\\Q\mid q}}\frac{\varphi(Q)}Q.
$$
下节证明更强的分布模型，对绝大多数上述目标
$$
 \sum_{\substack{q\le (2X)^D\\q\ \mathrm{odd}}}
 \left|E_q^*(N)-\frac{\epsilon W}{\varphi(q)}U(q)\right|\ll W X^{-0.004}. \tag{3}
$$
这容许非平方自由的 $q$。因为 $P>(2X)^D$，此处所有奇模数均与 $N$ 互素。所有 $q\le\sqrt H$ 都使 $U(q)=0$。若 $q=\ell j$ 含标记，$\ell\ge z$ 不属于五层中任何一层，故 $U(q)\ne0$ 需要 $q\ge zX^{0.40885}>(2X)^D$，矛盾。标记表示唯一，所以 (3) 蕴涵 (1)。

## 3. 真实整数窗口中的均方

为消除 $N$ 的端点效应，取所有整数 $X\le M\le2X$，考察
$$
 S_q(M)=\sum_{\substack{n\in I\\q\mid M-n}}B(M-n)(1+\epsilon G(M-n)).
$$
只在最后回到 $M=N=2P$。记 $h(v)$ 支撑在奇的平方自由数上，$h(v)=\prod_{l\mid v}(l-2)^{-1}$，空积为 1。则
$$
 B(m)=2C_2(1-1_{2\mid m})\sum_{v\mid m}h(v),\qquad h(v)\le v^{-1+o(1)} .
$$
截断 $v\le V=X^{0.01}$，对 $m\le2X$ 损失至多 $X^{-0.01+o(1)}$，因为 $\tau(m)=X^{o(1)}$ 作上界已足够。对全部 $q$ 的总损失为 $WX^{-0.01+o(1)}$。以下的 $q$ 总取奇数。

展开奇偶指示后，每对 $q,v$ 只出现 $d=[q,v]$ 和 $2[q,v]$ 两个步长。约束 $m=M-n=dk$ 给 $k$ 一个长度为 $K=W/d$ 的实区间。这里
$$
 d\ll X^{0.487},\qquad K\gg X^{0.330}.
$$
五层中的所有素数都大于 $V$，故 $l\mid d$ 当且仅当 $l\mid q$。对每层写成
$$
 \sum_{\substack{l\in\mathcal P_i\\l\mid q}}(1-1/l)
 +\sum_{\substack{l\in\mathcal P_i\\l\nmid q}}(1_{l\mid k}-1/l).
$$
展开五层乘积可得有限 Fourier 多项式
$$
 G(dk)=U(q)+\sum_R\frac{c_R}R\sum_{a\bmod R}^{*} e(ak/R),\qquad |c_R|\ll 1 .
$$
其中 $R$ 由非空若干层各选一个不整除 $q$ 的素数相乘，且 $R\le X^{0.40935}$，星号代表可逆类。每个 $R$ 唯一确定所选层和素因子，完全剩余类展开及中国剩余定理给出该式。

固定 $d$，再固定 $M$ 的模 $d$ 类。$k$ 的窗口含 $K'=\lfloor K\rfloor$ 或 $\lceil K\rceil$ 个连续整数，长度固定，随 $M$ 每增加 $d$ 平移一格，窗口起点遍历 $\asymp X/d$ 个连续整数。将 $R$ 按 $Y\le R<2Y$ 分组，约分后的频率间隔至少 $(4Y^2)^{-1}$。由加法大筛，非恒定部分在该组的窗口和的均方至多
$$
 \ll(1+Y^2d/X)
 \sum_{R\asymp Y}\frac1{R^2}
 \sum_{a\bmod R}^{*}\left|\sum_{j=1}^{K'}e(aj/R)\right|^2
 \ll (1+Y^2d/X)\min(K,Y). \tag{4}
$$
最后一步可将 $K'$ 按 $R$ 取余，再对所有 $a$ 用正交性。第一步也可直接使用[直筛稿第 3 节](SoloDirect.md)的分离频率估计及其对偶。均方相对于 $K^2$ 至多
$$
 \ll (1+X^{2\cdot0.40935+0.487-1})X^{-0.330}
 \ll X^{-0.02430}.
$$
因此对全部 $M$ 平均，非恒定部分窗口和的平均绝对值为 $O(KX^{-0.01215}\log X)$，已含全部二进分组。常数部分 $K'$ 换成 $K$ 的损失为 $O(1)$。将所有 $q,v$ 的误差以绝对值求和，只需
$$
 \sum_{q\le (2X)^D}\sum_{v\le V}\frac{h(v)}{[q,v]}
 \le \sum_{q\le (2X)^D}\frac1q\sum_{v\le V}h(v)=X^{o(1)} .
$$
恢复常数项的 $v>V$ 只损失 $WX^{-0.01+o(1)}$，例如先用
$$
 \sum_{q\le (2X)^D} \frac1{[q,v]}
 \le \frac1v\sum_{u\mid v}u\sum_{u\mid q,\ q\le(2X)^D}\frac1q
 \ll \tau(v)\log X/v.
$$
奇偶的两个步长给 $1/[q,v]-1/(2[q,v])=1/(2[q,v])$。其余常数项满足
$$
 C_2\sum_{v\ge1}\frac{h(v)}{[q,v]}
 =\frac{C_2}q
 \prod_{\substack{l>2\\l\nmid q}}\left(1+\frac1{l(l-2)}\right)
 \prod_{l\mid q}\left(1+\frac1{l-2}\right)
 =\frac1{\varphi(q)}
$$
（乘积取素数）。因此
$$
 \frac1X\sum_{X\le M\le2X}\
 \sum_{q\le(2X)^D,\ q\ \mathrm{odd}}
 \left|S_q(M)-\frac W{\varphi(q)}(1+\epsilon U(q))\right|
 \le W X^{-0.01+o(1)} .
$$
由 Markov 不等式，至多 $X^{0.994+o(1)}$ 个整数 $M$ 超过 $WX^{-0.004}$。这小于区间内 $2P$ 型目标总数的任何固定正比例，后者由素数定理为 $\asymp X/\log X$。故得 (3)。

## 4. 高层下筛的符号

固定 $Q=p_1\cdots p_5\in\mathcal Q$。若 $Q\mid q$ 且 $\lambda_q^-(N^D,z)\ne0$，则附加因子均小于 $p_5$。否则最大的六个因子都至少是 $p_5$，乘积至少 $Qp_5$，第 6 处测试要求 $Qp_5^3<N^D$，与 $0.40885+3\cdot0.06445>0.477$ 矛盾。因为原前五位通过检验，余下奇数位置恰为原序列的偶数位置。于是
$$
 \lambda_{Qb}^-(N^D,z)=-\lambda_b^+(N^D/Q,p_5)
 \quad\text{对所有正整数 }b.
$$
右侧支撑上 $(Q,b)=1$。代入 (3) 并交换有限求和可得
$$
 \sum_q\lambda_q^-(N^D,z) E_q^*(N)
 =-\epsilon W\sum_{Q\in\mathcal Q}\frac1Q
 \sum_b\frac{\lambda_b^+(N^D/Q,p_5)}{\varphi(b)}
 +O(WX^{-0.004}). \tag{5}
$$
内和有初等下界。将每个奇素数 $l<p_5$ 独立选中，概率为 $1/(l-1)$。在随机乘积上用上筛逐点不等式并取期望，得
$$
 \sum_b\frac{\lambda_b^+(N^D/Q,p_5)}{\varphi(b)}
 \ge \prod_{2<l<p_5,\ l\ \mathrm{prime}}\left(1-\frac1{l-1}\right)\gg\frac1{\log X}.
$$
而
$$
 \sum_{Q\in\mathcal Q}\frac1Q
 \longrightarrow\prod_{i=1}^5\log\frac{t_i+w}{t_i-w}>0 .
$$
(5) 因而给出 (2)。

## 5. 对研究的意义

这里的坏项来自五个大于 $X^{0.064}$ 的因子共同出现，低模数只能看见它们的真子集。标记分配本身也观察不到这组五因子，因此即使该行有很强的绝对误差估计，也不能据此填补另一行。将 $\epsilon$ 的符号反转就能反转 (2) 的主项。

常数 $c$ 可能很小，本模型只排除从指定输入推出 $o(W/\log X)$ 的通用论证，未证明其大小足以抹去筛得分的正余量。若另有对真实素数的分解、其他余类信息或跨目标的联合控制，本构造并不阻挡这些方法。它尤其没有构造一个 $\Omega(N-p)\le2$ 计数为零的窗口。
