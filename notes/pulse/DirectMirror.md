# 同分母相位一旦放开，短移位与矩形能同时出现

[本版综述](../../PULSE.zh.md) · [推导索引](README.md) · [程序目录](../../certificates/pulse) · [核验范围](../../FORMALIZATION.md)

2026 年 12 月 14 日。单目标下界的纸面限制结果，承接[单目标稿 §§1–3](Solo.md)。下文没有构造任何失败的偶数，也没有修改原筛。构造改变的唯一频谱规则在 §1 写明。逐点约数界未随之保留，所需二阶、四阶界另证。

## 1. 模型与结论

记 $e(t)=\exp(2\pi i t),\,e_q(x)=e(x/q)$，$C_q$ 为未归一化的 Ramanujan 和。取 $N=2^m$ 趋于无穷，$A=0,\ H=\lceil N^{0.817}\rceil$，$\ell=\lfloor H/4\rfloor,\ R=\lfloor H/2\rfloor,\ W=R-\ell,\ T=\lfloor\ell^{1/3}\rfloor,\ I=(T,R]\cap\mathbb Z$。取 $L=\lfloor N^{0.40849}\rfloor,\ D=\lfloor N^{0.4945}\rfloor,\ \mathcal L=1+\log N$。用 $\ll_* $ 或 $O_*$ 允许乘 $N^{o(1)}$。下文所有 $o(1)$ 和隐常数对所述移位、集合一致。

原场的自然周期延拓为
$$
 F(n)=\sum_{L<q\le D}\sum_{a(q)}^*
 e_q(an)\,e_q(-aN)b_q,\qquad b_q=\sum_{q\mid r,\,r\le D} c_r/r.
$$
每个分母内相位严格相连。这里允许把 $e_q(-aN)b_q$ 换成逐项选取的 $f_q(a)$。其余保留的条件具体如下。

**命题。** 存在一族实际可作原点下筛非零模数的 $q$ 和实偶函数 $f_q$，使
$$
 \mathcal F(n)=\sum_q\sum_{a(q)}^* f_q(a)e_q(an),\qquad |f_q(a)|\le1/q.
 \tag{1}
$$
全部 $q\asymp N^{0.493}$，平方自由、与 $N$ 互素。每个 $q$ 上 $f_q$ 的乘法 Fourier 系数只支撑本原偶特征，且在这个支撑上**绝对值完全相同**，与 $q$、特征均无关。并且

* 对 $1\le d\le L$ 的任一剩余类，任意子区间上的和 $\ll_* N^{0.493}$，完整均值为零。对 $j\ne k$、$j,k\in I$，$\mu_{jk}=\operatorname{Avg}_{i\bmod D!}\mathcal F(ij)\mathcal F(ik)$ 满足 $|\mu_{jk}|\ll_* N^{-0.493}$。
* $\sum_{\ell<p\le R}(\log p)\mathcal F(p)=-(\log 2/0.325+o(1))W/\log N$，和取素数。以 $\mathcal F$ 代入单目标稿的 $M,V,Q,D_0,C,C^*,G^*$，得到 $D_0\ll H\mathcal L^3$，行能量 $\gg H^2/\log N$，存在一整组满足该稿 (3)–(4) 的列，且**每个** $1\le h\le N^{0.203}$ 均满足 $C(h),C^*(h)\gg H$。
* 对每个这样的 $h$ 和任意 $\mathcal A\subseteq[0,N^{0.203}]\cap\mathbb Z$，$|\mathcal A|\ge\mathcal L^2$，有
$$
 \sum_{a\ne b\in\mathcal A}
 \sum_{i,j}M_{ij}M_{i,j+h}M_{i+|a-b|,j}M_{i+|a-b|,j+h}
 \gg |\mathcal A|^2 H/\log N.
 \tag{2}
$$
矩阵窗外置零。实际上可选出同一个差 $g=|a-b|>0$ 对全部 $h$ 有效。由对称性可交换两种差。式 (2) 是原始四角和，未在四角上另扣完整均值。

核心是如下逼近。令
$$
 P=N^{0.325},\quad Q=N^{0.493},\quad
 \mathcal P=\{p\in[P,2P]:p\text{ 素}\},\quad
 \delta=\sum_{p\in\mathcal P}\frac1{p-1}\sim\frac{\log 2}{\log P},
$$
$$
 G(n)=\sum_{p\in\mathcal P}\frac{C_p(n)}{p-1}
     =-\delta+\sum_{p\in\mathcal P,\,p\mid n}\frac p{p-1}.
 \tag{3}
$$
本文 $Q$ 指分母尺度，$G(n)$ 指这个一元函数，列相关另写 $G^*(j,k)$。对 $1\le n\le H$，$|G(n)|\le3$。下文构造可使
$$
 \sum_{1\le n\le H}\tau(n)|\mathcal F(n)-G(n)|^4
       \ll H\mathcal L^{-100}.
 \tag{4}
$$
对数指数可取任意固定常数。式 (4) 可转移任意四个固定平移位置的矩形和，甚至带有任意绝对值 $\le\mathcal L^{10}$ 的权。它不声称逐点有 $|\mathcal F(n)|\le\mathcal L^2\tau(N-n)$。

## 2. 真正可用的分母和六阶矩预选

选 $q$ 为 13 个从大到小的素数之积。前 12 个的 $\log_N$ 值分别在下列中心的 $10^{-7}$ 内
$$
 .094,\ .093,\ .091,\ .071,\ .068,\ .025,\ .024,\ .009,\
 .008,\ .0037,\ .0036,\ .00136 .
$$
最后一个令乘积落在 $[Q,2Q]$。它的指数为 $.00134+O(12\cdot10^{-7})+o(1)$。各因子均 $>U_0=N^{.0013}$ 且 $<N^{.095}$。偶数位 $i$ 的层测试 $\sum_{j<i}t_j+3t_i$ 在中心依次为
$$
 .373,\quad .491,\quad .492,\quad .493,\quad .4941,\quad .49438,
$$
均严格小于 $.4945$。这满足原点下筛参数（项目模块 `HourNearPrincipalLog`），无标记，符号为负。这里仅断言该 $q$ 自身可有非零 $c_q$，无需假定所有倍数合成的 $b_q$ 非零。末位用素数定理，前 12 位各求素数倒数和，得候选数 $\asymp Q/\mathcal L$。

用两种大筛。间隔 $\eta$ 的圆周频率和长度 $M$ 的区间，其平方和算子范数平方为 $O_* (M+\eta^{-1})$。由几何级数与按距离排序对 Gram 矩阵行求和即可，额外对数无碍。对 $q\le 2Q$ 的本原乘法特征求和也有 $O_* (M+Q^2)$，由本原 Gauss 和展开、全体特征正交及约分数间隔推出。参见[低导子稿](HourPairs-low.md)。

丢弃存在任一本原 $\chi\bmod q$ 使
$$
 \left|\sum_{p\in\mathcal P}\chi(p)\right|>\sqrt Q\,\mathcal L^{-50}
$$
的 $q$。立方展开后，$p_1p_2p_3\le 8P^3$ 的表示数至多 6。乘法大筛给出六阶矩总和 $\ll_* (Q^2+P^3)P^3$，故丢弃个数
$$
 \ll_* P^3/Q=N^{.482}\ll Q/\mathcal L^2.
$$
先丢弃，再归一化。余下集合记 $\mathcal Q$，$w=1/|\mathcal Q|\asymp \mathcal L/Q$。

## 3. 把较小分母的波形搬到较大分母

取 $Z=\lceil\mathcal L^3\rceil$，在模 $q$ 单位群上先定义
$$
 g_q(a)=\frac w{2Z}\sum_{1\le z\le Z,\ \epsilon=\pm1,\ p\in\mathcal P}
       1_{a\equiv\epsilon z\bar p\pmod q}.
$$
这里及后文横线在模逆位置指乘法逆元。因 $4ZP<Q$ 且 $p>Z$，同一 $q$ 中无碰撞，因而 $\|g_q\|_\infty\ll1/(Q\mathcal L^2)$。对 $u\mid q,\ d=q/u$，记 $\Pi_u$ 为在模 $d$ 同余的单位剩余类上取平均。由平方自由性，投影至本原特征等于
$$
 g_q^\circ=\sum_{u\mid q}\mu(u)\Pi_u g_q .
$$
$g_q^\circ$ 仍然实偶。对 $u>1$，每个固定 $\epsilon,z$ 限制 $p$ 在模 $d$ 的单类，故
$$
 \|\Pi_u g_q\|_\infty\ll w(1+P/d)/\phi(u)
 \ll w(1/u+P/q).
$$
因 $u\ge U_0$ 且约数个数固定，有 $\|g_q^\circ\|_\infty=o(1/Q)$。乘法变换约定为
$\widehat g(\chi)=\sum_{a(q)}^*g(a)\overline{\chi(a)}$。在本原支撑上
$$
 |\widehat {g_q^\circ}(\chi)|\le w\left|\sum_{p\in\mathcal P}\chi(p)\right|
 =o(B),\qquad B=Q^{-1/2}\mathcal L^{-35}.
 \tag{5}
$$
其余变换值为零。

记 $F_0(n)=\sum_{q\in\mathcal Q}\sum_a^* g_q^\circ(a)e_q(an)$。下面证明在 $1\le n\le H$ 可写
$$
 F_0(n)=G(n)+U(n)+E(n),\quad
 \|U\|_\infty\ll_* N^{-.001},\quad
 \sum_{n\le H}|E(n)|^2\ll_* HP/Q .
 \tag{6}
$$
更重要的是，对 $[1,H]$ 中任意 $M$ 个整数构成的集合 $\mathcal S$ 有
$$
 \sum_{n\in\mathcal S}|E(n)|^2
 \ll_* (P/Q)(P^2+MP).
 \tag{7}
$$
$U,E$ 均可取实值。式 (7) 用来禁止少数极大值破坏四角和。

### 3.1 分解和均匀部分

固定 $\epsilon,z$ 计算，最后取平均。中国剩余定理把 $u$ 项变为
$$
 w\mu(u)\frac{C_u(n)}{\phi(u)}
 \sum_{d:\,ud\in\mathcal Q}\sum_{p\in\mathcal P}
 e_d(\epsilon z n\overline{up}).
$$
$d=1$ 频率视作零。展开 $C_u(n)=\sum_{v\mid(u,n)}v\mu(u/v)$，写 $t=u/v,\ m=n/v$，有
$$
 e_d(\epsilon z n\overline{up})
 =e_{tp}(-\epsilon z m\bar d)\, e(\epsilon z n/(pud)).
 \tag{8}
$$
因 $ZH/(PQ)=N^{-.001+o(1)}$，末因子可以展开，$k$ 次项为
$$
 \frac{(2\pi i\epsilon z H/(P Q))^k}{k!}
 (n/H)^k (P/p)^k (Q/(ud))^k.
$$
外系数绝对值之和 $O(1)$，$k\ge1$ 部分之和 $\ll_*N^{-.001}$。

对固定 $u,v,k$ 按 $d\bmod t$ 分组。每组内对每个 $p$，将权 $(Q/(ud))^k$ 的模 $p$ 非零类计数写成其均值加中心化误差。由于模 $t$ 类已固定，$-\epsilon z\bar d\bmod tp$ 的模 $t$ 分量固定、模 $p$ 分量排列非零类。均值部分对 $m$ 的指数和等于模 $t$ 的单位相位乘 $C_p(m)/(p-1)$ 再乘该组总权。由 $m\le H$，有 $\sum_{p\in\mathcal P}|C_p(m)|/(p-1)=O(1)$。当 $u=v=t=1,\ k=0$，所有均值项恰合成 $G(n)$。当 $u=1,\ k>0$，它们贡献 $\ll_*N^{-.001}$。

当 $u>1$，使用 $\#\{d:ud\in\mathcal Q\}\ll Q/u$ 和 $v/\phi(u)\ll1/t$，全部均值项在给定 $n$ 上至多
$$
 \ll_*\sum_{v\mid n}
 \sum_{\substack{t\ge1\\vt\ge U_0}} \frac1{vt^2}
 \ll_*1/U_0.
$$
这些小均值项共同组成 $U(n)$。

### 3.2 中心化部分

记当前 $u,v,k,\epsilon,z$ 的中心化指数和为 $Y_{u,v}(m)$。暂不乘 $w$、$v/\phi(u)$ 和外层 Taylor 系数，保留 $(P/p)^k$。它的加法频率为各 $a/(tp)$，$(a,tp)=1$，对应系数平方和满足
$$
 \sum_{p,a}|\gamma_{p,a}|^2\ll_* P Q/u .
 \tag{9}
$$
确实，按 $b=d\bmod t$ 分组后，$d=b+tr$ 中的 $r$ 落在长 $O(1+Q/(ut))$ 的区间。将该组权写为 $c_r$，其模 $p$ 非零类计数相对非零类均值的方差，小于等于全体类对全均值的方差，后者由 Parseval 等于
$$
 \frac1p\sum_{a(p)}^*\left|\sum_r c_r e_p(a(b+tr))\right|^2 .
$$
对 $p$ 求和，因 $(p,t)=1$ 可换元 $at$。加法大筛给出
$\ll_* P^{-1}(P^2+Q/(ut))\sum_r |c_r|^2\ll_*P\sum_r|c_r|^2$。不同 $b$ 的模 $t$ 分量不同，故再求和给出 (9)。

频率间距至少 $1/(4tP^2)$。在 $m\le H/v$ 上用加法大筛，得
$$
 \sum_{m\le H/v}|Y_{u,v}(m)|^2\ll_*
 (H/v+tP^2)P Q/u .
 \tag{10}
$$
另对任意 $M$ 个 $n$，只取其中 $v\mid n$ 的项，得
$$
 \sum_{n\in\mathcal S,\,v\mid n}|Y_{u,v}(n/v)|^2
 \ll_* (tP^2+MtP)P Q/u .
 \tag{11}
$$
证明时把未用到的单位频率系数补零。频率矩阵按 $m$ 的行 Gram 矩阵对角至多 $O(tP^2)$。非对角相差 $h'\ne0$ 时，矩阵元为
$$
 C_t(h')\sum_{p\in\mathcal P} C_p(h')\ll_*tP,
$$
因为 $0<|h'|\le H$，其中仅常数个 $p$ 整除 $h'$。按行求绝对值和即得 (11)。这里非对角界依赖完整的单位频率族，不可直接把补零前的任意频率子集代入该等式。

在每个 $n$ 上，
$\sum_{v\mid n}\sum_{t\le 2Q/v}1/t\ll_*1$。加权 Cauchy、$v/\phi(u)\ll1/t$ 及 Taylor 系数绝对收敛表明，总平方和至多由 (10) 或 (11) 乘 $O_*(w^2/t)$ 再累加。对 (10) 的结果为
$$
 \ll_* \frac P Q \sum_{tv\le2Q}
       \left(\frac{H}{t^2v^2}+\frac{P^2}{tv}\right)
 \ll_* HP/Q .
$$
对 (11) 的结果为 $\ll_* (P/Q)(P^2+MP)\sum_{tv\le2Q}1/(tv)$。这证明 (6)–(7)。复数分拆可最后取实部。

## 4. 在不超出系数界的条件下抹去大值

取 $V=N^{.081}$，$\mathcal S=\{1\le n\le H:|E(n)|>V\}$。由 $P^2/Q=N^{.157}\ll V^2$，(7) 给出
$$
 \sum_{\mathcal S}|E|^2\ll_*P^3/Q,\qquad
 B_1=\sum_{\mathcal S}|E|\ll_*P^3/(Q V)=N^{.401+o(1)} .
 \tag{12}
$$
若只用 (6) 会丢失这里插值所需的指数余量。

令 $\Pi^\circ$ 为 §3 里的本原投影。对正整数 $r\le H$ 考虑实偶核
$$
 K_r(n)=\sum_{q\in\mathcal Q}\frac wq\sum_{a(q)}^*
 \Pi^\circ\big[e_q(-ar)+e_q(ar)\big]\,e_q(an).
$$
投影作用在 $a$ 上。若 $(rn,q)>1$ 则该 $q$ 的贡献为零。若 $(rn,q)=1$，则方括号第一项的内和为
$$
 \prod_{s\mid q,\,s\text{ 素}}\left(C_s(n-r)-\frac1{s-1}\right).
$$
这是每个单位群分量减去常数后相乘的结果，第二项将 $r$ 换成 $-r$。其绝对值分别至多 $2^{13}(q,n\mp r)$。对 $0<|h'|\le2H$，
$$
 \sum_{Q\le q\le2Q}(q,h')\le
 \sum_{d\mid h'}d\lfloor2Q/d\rfloor\ll_*Q.
$$
故 $K_r(n)\ll_* Q^{-1}$ 对 $n\ne r$、$1\le n\le H$ 一致。对角 $n=r$ 上第一项除以 $q$ 后为 $\prod_{s\mid q}(1-1/(s-1))=1+O(1/U_0)$。与 $r$ 不互素的候选 $q$ 至多 $O_*(Q/U_0)$ 个。因此 $K_r(r)=1+o(1)$。

把 $F_0$ 改为
$$
 F_1(n)=F_0(n)-\sum_{r\in\mathcal S}\frac{E(r)}{K_r(r)}K_r(n).
$$
去掉 $G+U$ 后得到的误差 $E_1$，相对于 $E1_{n\notin\mathcal S}$ 逐点变化 $\ll_* B_1/Q\ll_*N^{-.092}$。由 (6)
$$
 \|E_1\|_\infty\le 2V,\qquad
 H^{-1}\sum_{n\le H}|E_1(n)|^2\ll_*N^{-.168},\qquad
 H^{-1}\sum_{n\le H}|E_1(n)|^4\ll_*N^{-.006}.
$$
$U$ 自身的四次均值 $\ll_*N^{-.004}$。每个 $q$ 的加法系数变化至多 $O(wB_1/q)=o(1/Q)$，因 $\|\Pi^\circ\|_{\infty\to\infty}\le2^{13}$。本原乘法变换的每个值变化至多 $O(wB_1/\sqrt q)=o(B)$，由本原 Gauss 和界得出。其余特征仍为零。

## 5. 精确补全到相同模长

记 $F_1$ 在 $q$ 上的加法系数为 $f_{1,q}(a)$。其本原偶变换模长均 $<B$。对每个 $q$ 的每个本原偶特征共轭轨道独立处理。将原变换值 $z_\chi$ 替换为取值 $\pm B e^{i\arg z_\chi}$ 的随机量，取正号概率 $(1+|z_\chi|/B)/2$，零值取辐角零。共轭伙伴同步共轭，实特征保持实值。其余值保持零。逆变换给出实偶 $f_q$ 和实场 $\mathcal F$，期望分别为 $f_{1,q}$ 和 $F_1$。

每个固定 $q,a$ 的加法系数波动由 $O(q)$ 个独立中心量相加，每个 $\ll B/q$。固定 $n$ 的场值波动由 $O(Q^2)$ 个轨道相加，由本原 Gauss 和知每个 $\ll B/\sqrt Q$。两者的平方界之和分别 $\ll Q^{-2}\mathcal L^{-70}$ 和 $\ll\mathcal L^{-70}$。对独立实中心量 $X_i$，$|X_i|\le b_i$，凸性给出 $\mathbb E e^{tX_i}\le\cosh(tb_i)\le e^{t^2 b_i^2/2}$，故
$\Pr(|\sum X_i|>s)\le2e^{-s^2/(2\sum b_i^2)}$。联合估计全部 $q,a$ 和 $1\le n\le N$，可固定一次选择使
$$
 \max_{q,a}|f_q(a)-f_{1,q}(a)|\le Q^{-1}\mathcal L^{-30},\qquad
 \max_{1\le n\le N}|\mathcal F(n)-F_1(n)|\le \mathcal L^{-30}.
$$
于是 (1) 成立。§4 的幂节省误差用 $\tau(n)\ll_*1$，最后的逐点扰动用 $\sum_{n\le H}\tau(n)\ll H\mathcal L$，得到 (4)。若要更高固定对数幂，只需增大预选阈值中的对数指数及此处的相应指数。


## 6. 完整均值与支撑

在步长 $d\le L$ 的等差数列上，任何 $a/q$ 都不会给出常数项，因 $q>L$。几何级数绝对值合计
$$
 \frac1q\sum_{a(q)}^*\|ad/q\|_{\mathbb R/\mathbb Z}^{-1}\ll\log q.
$$
写 $s=(q,d)$，模 $q/s$ 各类至多出现 $s$ 次且不出现零类，便得此界。累加 $q$ 即证所述一维估计。

记 $\mathcal F_q$ 为单个分母项。若 $(j,q)>1$，则 $\mathcal F_q(ij)=0$，因为每个本原 Gauss 和在非单位处消失。否则 $i$ 频率仍为分母 $q$ 的最简分数。取完整均值时，两个分母不同的项全部消失。对 $(jk,q)=1$，同一分母的均值是
$$
 \sum_{a(q)}^*f_q(a)f_q(-aj/k)
   =\frac{B^2}{\phi(q)}
      \sum_{\substack{\chi(q)\ {\rm primitive}\\ \chi(-1)=1}}\chi(j/k).
$$
最右边的特征和等于
$$
 \frac12\sum_{\pm}
 \prod_{s\mid q,\,s\text{ 素}}
 \big((s-1)1_{s\mid j\pm k}-1\big).
$$
故绝对值至多 $\tfrac12((q,j-k)+(q,j+k))$。§4 的最大公因数和界对 $0<|j\pm k|\le2R$ 适用，得到 $|\mu_{jk}|\ll_*B^2\ll_*N^{-.493}$。这同时检查了同模长条件与小加法频率条件的相容性。

## 7. 素数、行能量与稠密列对

在 $(\ell,R]$ 的素数上 $G(p)=-\delta$。由素数定理和 (4) 的 Hölder 估计，得到 §1 的负偏差。素数幂替换也无碍，因 $O(\sqrt H\log H)$ 个真幂与场的二阶矩足够。对 $N=2^m$，$\mathfrak S(N)=C_0$，所以该偏差超过单目标稿所需尺度。

把 $G$ 或 $\mathcal F$ 限制至 $i,j\in I,\ \ell<ij\le R$，记所得矩阵为 $M^G,M$。其差记 $\Delta$。由 (4) 及格点数 $\ll H\mathcal L$，
$$
 \sum_{i,j}|\Delta_{ij}|^4\ll H\mathcal L^{-100},\qquad
 \sum_{i,j}|\Delta_{ij}|^2\ll H\mathcal L^{-49}.
 \tag{13}
$$
特别地 $D_0\ll H\mathcal L^3$。即使矩阵作任意固定的行列平移，(13) 仍成立。只要补零，在二次或四次积中逐项替换 $M$ 为 $M^G$，即使用绝对值 $\le\mathcal L^{10}$ 的任意权，Cauchy 或 Hölder 给出总变化 $\ll H\mathcal L^{-13}$。

取 $i=p\in\mathcal P$。对应 $\gg H/i$ 个 $j$ 上 $G(ij)\ge 1-\delta$。这些行的 $i$ 加权行和平方之和 $\gg H^2/\log N$。差矩阵的同样平方和 $\ll H\sum_{ij}|\Delta_{ij}|^2$，因每行支撑长度 $\ll H/i$。平方根三角不等式给出相同量级的下界。加上另一个含 $\Lambda$ 的非负平方即得行能量结论。

取列 $j\in[.25H/P,.29H/P]$，排除含 $\mathcal P$ 中因子的列，并要求
$\sum_i|\Delta_{ij}|^2\le P/\mathcal L^6$。第一种排除由 $\sum_{p\in\mathcal P}1/p\ll1/\mathcal L$ 损失 $o(H/P)$ 个，第二种由 (13) 亦然。保留的 $j,k$ 在公共支撑上满足 $G(ij)=G(ik)$，而所有 $i\in[1.2P,1.5P]$ 的素数都在公共支撑中，函数值至少 $1-\delta$。故
$$
 \sum_i i M^G_{ij}M^G_{ik}\gg P^2/\mathcal L.
$$
替换为 $M$ 时由 Cauchy 损失 $\ll P^2/\mathcal L^3$，因为 $i\ll P$。对 $j\ne k$ 扣除 $\mu_{jk}$ 再乘 $jk$，得 $G^*(j,k)\gg H^2/\mathcal L$。这些保留列的倒数和 $\gg1$，各列有 $\gg H/P$ 个伙伴，任意删去至多 $N^{.2}$ 个仍足够。因此单目标稿 (3)–(4) 同时出现。

## 8. 每个短移位都强

称含 $\mathcal P$ 中任一素因子的整数为活跃。若 $i$ 活跃，则两个有效格点上 $G(ij)G(i(j+h))\ge (1-\delta)^2$。取 $i=pt,\ p\in\mathcal P,\ 1\le t\le N^{.04}$，表示唯一且倒数和 $\gg1$。对全部 $1\le h\le N^{.203}$，每行共同有效的 $j$ 有 $\gg H/i$ 个，故正贡献 $\gg H$。

负贡献仅在 $i$ 不活跃且 $j,j+h$ 恰一活跃时出现，绝对值 $\le3\delta$。不含 $\Lambda$ 的部分合计
$$
 \ll\delta H\sum_{m\le R/T,\,m\text{ 活跃}}1/m
 \ll \delta H\mathcal L\sum_{p\in\mathcal P}1/p=o(H).
$$
含 $\Lambda(j)\Lambda(j+h)$ 时，活跃的那个变量必须是 $\mathcal P$ 中的素数，因为 $P^2>R/T$。另一个若为真素数幂，只有 $O(\sqrt P\log P)$ 种。若为素数，所需素数对上界为
$$
 \#\{P/2\le m\le 3P:m,m+h\text{ 均为素数}\}
 \ll P(\log\mathcal L)^2/\mathcal L^2 .
 \tag{14}
$$
每对至多 $O(H/P)$ 行，故加权负贡献 $\ll\delta H(\log\mathcal L)^2=o(H)$。由 (13) 和 §6 扣完整均值的损失 $\ll_* HN^{-.493}$，结论对每个 $h$ 成立。

为完整起见，(14) 可用初等上筛。取 $y=P^{.1}$，考虑由不除 $2h$ 的奇素数构成、平方自由且 $\le y$ 的 $d$。设 $g(d)=\prod_{s\mid d}2/s,\ b(d)=\prod_{s\mid d}2/(s-2)$，乘积均取素数。令 $B_y=\sum_{d\le y} b(d)$，由
$$
 \sum_{d\le y,\,f\mid d}\lambda_d g(d)=\mu(f)b(f)/B_y
$$
反演定义 $\lambda_d$。得 $\lambda_1=1,\ |\lambda_d|\le1/g(d)\le d$。对素数对，用 $(\sum_{d\mid m(m+h)}\lambda_d)^2$ 上界指示。中国剩余定理给出主项为区间长乘
$$
 \sum_{d,e}\lambda_d\lambda_e g([d,e])
 =\sum_f b(f)^{-1}\left(\sum_{f\mid d}\lambda_d g(d)\right)^2=1/B_y.
$$
误差 $\ll y^6$，每对 $d,e$ 的类数至多 $de$。只取 $s\le y^{.1}$ 的允许素数，按 $b(f)$ 加权随机选其子集之积，$\log f$ 的期望 $\sum 2\log s/s\le .3\log y$，故至少一半总权落在 $f\le y$。Mertens 估计给出 $\prod_{2<s\le y^{.1}}(1-2/s)^{-1}\gg\log^2 y$。去掉 $s\mid h$ 至多损失 $O((\log\mathcal L)^2)$ 倍，分 $s\le\mathcal L$ 和更大素数即可。故 $B_y\gg\mathcal L^2/(\log\mathcal L)^2$，证毕。

## 9. 任意大差集中的四角和

对 $M^G$ 的四角，若两行 $i,i+g$ 都活跃，各角值至少 $1-\delta$。若只考虑负的乘积，则两行恰一活跃且两列恰一活跃，这时绝对值 $\le27\delta$。选出活跃的行列 $i',j'$，四角均有效时 $i'j'\le H$。因此对任何 $g,h$，负部分总计至多
$$
 \ll\delta\sum_{p,p'\in\mathcal P}
          \sum_{xy\le H/(pp')}1
 \ll\delta H\mathcal L\left(\sum_{p\in\mathcal P}1/p\right)^2
 \ll H/\mathcal L^2.
 \tag{15}
$$
允许 $p=p'$。这一步不需要两素数在给定短差下同时出现的下界。

令 $J=[N^{.36},N^{.40}]\cap\mathbb Z$，$a\in\mathcal A$。有
$$
 \sum_{i\in J}\frac{1_{i+a\text{ 活跃}}}{i}\asymp1
$$
一致成立。下界只取 $i+a=pt$，$p\in\mathcal P,\ N^{.04}\le t\le N^{.06}$，上界直接按除数求和。由加权 Cauchy
$$
 \sum_{a\ne b\in\mathcal A}
 \sum_{i\in J}\frac{1_{i+a,\,i+b\text{ 均活跃}}}i
 \gg\frac{|\mathcal A|^2}{\mathcal L}-O(|\mathcal A|)
 \gg\frac{|\mathcal A|^2}{\mathcal L}.
$$
对每个有序对，把行起点改为 $i+\min(a,b)$，行差 $g=|a-b|$。任意所述 $h$ 下，共同有效的 $j$ 有 $\gg H/i$ 个，因 $g=o(i)$ 且 $h=o(H/i)$。与 (15) 及 (13) 合并就得到 (2)。同一估计先抽取使活跃行倒数和 $\gg1/\mathcal L$ 的一对，再对所有 $h$ 使用 (15)，即得同步的 $g$。

## 10. 所排除的证明方式

这个构造将 $N^{.325}$ 的分母放在目标窗内模仿，其与高分母尺度的乘积略大于窗长。六阶矩预选和稀疏插值用到另一处余量 $P^3<Q^2$。两者一起让完整周期均值、逐加法频率大小、本原乘法系数的统一模长，以及短移位与四角下界相容。因此若要从这些下界推出矛盾，仍需利用原来同一分母内的相位关系、不同分母间的实际筛权组合、原逐点同余结构，或其他未被这里保留的条件。本稿只给出纸面证明，未作 Lean 形式化。
