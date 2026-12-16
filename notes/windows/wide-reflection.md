# 反射乘积在移动窗口中的分布与总质量

本文单独复核逐偶数经典方案的反射输入。主张是纸面引理，未做 Lean 形式化或独立同行评审。它只用乘法大筛、经典无零区和 Siegel 界，不使用本项目的谱矩、三变量变换或 Aquila 的新估计。

## 1. 结论与窗口

记 $Z=\log N$，$H=N^h$，$h\le 1$，$h>1/2$，$\Delta=H/N$。设 $I=[N-R,N-L)$，$W=R-L\asymp H$，$L\gg H$，$R\le 3N/4$。固定 $m\ge3$ 个素数标签，每个标签限制在自己的固定指数区间 $[a_j,b_j)$，$\min_j a_j>0$。令 $b(n)$ 计有序分解 $n=p_1\cdots p_m$，其中 $a_j\le\log_Np_j<b_j$。重复素数暂不排除。由算术基本定理，$b(n)\le m!$。

假设可留出一个标签，余下标签可分成两组，每组乘积的指数均大于 $1-h+\epsilon$。固定 $\epsilon>0$，固定预留标签，分组可依有效二进盒选择。把预留标签记为第一轴。取
$$
 0<e\le h-\tfrac12-\epsilon.
$$
对任意固定 $B>0$，有
$$
 \sum_{\substack{q\le N^e\\q\ {\rm squarefree}\\(q,2N)=1}}
 \left|\sum_{n\in I,\ n\equiv N\bmod q} b(n)
             -\frac{1}{\varphi(q)}\sum_{n\in I}b(n)\right|
 \ll_{B,\epsilon} H Z^{-B}.                                      \tag{1}
$$
固定区间及标签数并入隐常数。另有
$$
 \sum_{n\in I}b(n)
   =\frac{W}{Z}\left(\int_{\substack{a_j\le u_j<b_j\\
                                      u_1+\cdots+u_m=1}}
       \frac{du_2\cdots du_m}{u_1u_2\cdots u_m}+o(1)\right).        \tag{2}
$$
这里 $u_1=1-u_2-\cdots-u_m$，可替换为任意一条轴。两个式子都对每个这样的 $N,I$ 成立。

## 2. 一个连续的混合二矩

设 $Y\ge1$，$|c_n|\ll1$，$n\asymp Y$，记
$$
    F_\chi(t)=Y^{-1}\sum c_n\chi(n)n^{it}.
$$
对 $T,Q\ge1$，
$$
 \sum_{q\le Q}\sum_{\chi\bmod q}^{*}
        \int_{-T}^{T}|F_\chi(t)|^2\,dt
    \ll 1+TQ^2/Y .                                               \tag{3}
$$
星号取本原特征，包含模一。用 $C(\sin(t/T)/(t/T))^2$ 主控 $[-T,T]$ 的指示函数。按 $\exp(itx)$ 约定，其 Fourier 变换为常数乘
$T(1-T|x|/2)_+$。利用
$$
 (1-T|u-v|/2)_+
 =\tfrac T2\int_{\mathbb R}
       1_{s\le u<s+2/T}\,1_{s\le v<s+2/T}\,ds
$$
把展开的积分写成 $O(T^2/Y^2)$ 倍的平方和积分。每个 $s$ 上，$\log n\in[s,s+2/T)$ 的整数位于长度 $O(1+Y/T)$ 的平移区间。用 [Harcos 定理 2 的乘法大筛](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=2) 控制全部本原特征，费用
$\ll (Y/T+Q^2)\sum_{\log n\in[s,s+2/T)} |c_n|^2$。对 $s$ 积分，每个 $n$ 出现的长度 $2/T$，即得 (3)。每组素数合并为单一变量后的表示数有界，故 (3) 可直接用于整组。

## 3. 低导子的单条素数边

若 $Y\gg N^\eta$，$\eta>0$ 固定，$E\subset[Y,2Y]$ 为任意子区间，$\chi$ 为导子 $q\le Z^F$ 的本原特征，$|t|\le N^{0.6}$，则对任意固定 $D>0$，
$$
 \sum_{p\in E}\chi(p)p^{it}
  =1_{q=1}\int_E\frac{v^{it}}{\log v}\,dv+O_{D,F,\eta}(YZ^{-D}).    \tag{4}
$$
取 $Y\ll N$，这是本文所需范围。由 [Thorner–Zaman (2.4)](https://arxiv.org/pdf/2108.10878#page=5) 的 Vinogradov–Korobov 无零区和 [Siegel 界](https://people.math.harvard.edu/~elkies/M259.02/free_q.pdf#page=5)，在 $|\Im s|\le 2N^2$、$\Re s\ge1-4\delta$ 内无零，其中 $\delta=c Z^{-2/3}(\log Z)^{-1/3}$。可能的实零用 $1-\beta\gg_F q^{-1/(2F+2)}\gg_F Z^{-1/2}$ 排除。模一采用 $\zeta$ 的相同无零区，也可从模二主特征取得。充分大阈值可能无效。

为核实 (4) 对多项式高度扭曲的一致性，先把 $1_{E/Y}$ 与宽 $Z^{-D-5}$ 的光滑概率核作卷积，得 $\psi$。端点费用 $O(Y Z^{-D-5}+1)$，素数幂贡献 $O(\sqrt Y Z^2)$。对 $\Lambda(n)/\log n$ 作 Mellin 反演，除去 $Y^{it}$ 后积分核为
$$
 -\frac{L'}{L}(s,\chi)Y^s
    \int_0^\infty\frac{\psi(v)v^{s+it-1}}{\log(Yv)}\,dv .
$$
初始线 $1+1/Z$ 在高度 $\pm N^2$ 截断，移至 $1-\delta$。内积分按虚部衰减
$\ll_{j,D} Z^{O_D(j+1)}(1+|\Im s+t|)^{-j}$。新竖线与横边上 $|L'/L|\ll Z/\delta$。确实，取 $G=L$，模一时取 $G=(s-1)\zeta$，在圆心 $s_0=1+2\delta+iv$、半径 $5\delta$ 的圆盘内，$G$ 无零，$\log|G|\ll Z$ 由周期和分部求和或 $\zeta$ 的积分表达式给出，$|G(s_0)|\gg\delta^2$ 由 Euler 乘积给出。对 $\log(G/G(s_0))$ 用 Borel–Carathéodory 及 Cauchy 导数界，即得半径 $3\delta$ 内的估计，模一再付 $1/\delta$。故新线费用 $\ll_D Y^{1-\delta}Z^{O_D(1)}$，原线尾部和横边可取 $j$ 足够大处理。仅模一的极点给出积分主项。此证法与 [SoloReflection §4.2](https://github.com/joodty/short-interval-chen/blob/28d6519/notes/pulse/SoloReflection.md) 相同，扭曲高度只需比截断高度小固定幂。

## 4. 反射投影、主项与不互素项

可在 $\log(n/N)$ 上把原窗口两端各扩大 $\Delta Z^{-K}$ 再与相同宽度的非负光滑概率核卷积，得 $0\le g\le1$，在窗口内恒为 1。其质量为 $W+O(HZ^{-K})$，支撑仍满足 $n\asymp N$、$N-n\gg H$。要得到 (1) 的硬窗形式，取 $K>B+5$。原始同余计数的边界总费用至多
$$
  \ll \sum_{q\le N^e}(1+HZ^{-K}/q)+HZ^{-K}\sum_{q\le N^e}1/\varphi(q)
  \ll N^e+HZ^{1-K},
$$
因为 $b$ 有界。若只用于非负反射上筛，直接把原计数放大到光滑支持上也足够。

对平方自由 $q$，$(q,2N)=1$，记
$$
 M_q(n)=1_{(n,q)=1}\prod_{p\mid q}
      (1_{n\equiv N\bmod p}-1/(p-1))
   =\frac1{\varphi(q)}\sum_{\chi\bmod q}^*
                       \overline{\chi(N)}\chi(n).
$$
当 $(n,q)=1$ 时，$1_{n\equiv N\bmod q}=\sum_{r\mid q}M_r(n)/\varphi(q/r)$。当 $(n,q)>1$ 时，左侧为零，右侧非零项满足 $q/r$ 与 $n$ 不互素。固定 $n$，沿 $q/r$ 对这些项的倒欧拉函数求和 $\ll Z\sum_{p\mid n}1/(p-1)\ll ZN^{-\min a_j}$。而 $\sum_{r\le N}|M_r(n)|\ll Z\tau(N-n)$，因为可先取 $N-n$ 的约数，其他素因子按倒欧拉函数求和。故不互素的总损失省固定幂。可见只须估计 $r>1$ 的本原投影绝对值和，最后多付 $O(Z)$。

把所有素数切为二进盒，保留各轴原有独立限制，只有 $O(Z^m)$ 盒。每个有贡献的盒上，乘积尺度 $P\asymp N$。令 $T_0=Z^{2K}/\Delta$。归一化后的乘积和由 Fourier 反演写成各组 $F_\chi(t)$ 的乘积，对 $t$ 积分。实际系数还含 $P N^{-it}$ 与
$$
    |\widehat g(t)|\ll_j\Delta(1+\Delta |t| Z^{-K})^{-j}.
$$
在 $Q/2<r\le Q$，$Q>Z^F$ 时，先把预留素数并入任一组，得到尺度 $Y_1,Y_2$。对特征及 $|t|\le T_0$ 用 Cauchy 和 (3)，除以 $H$ 后的费用
$$
  \ll \frac{Z}{Q}
       (1+T_0Q^2/Y_1)^{1/2}(1+T_0Q^2/Y_2)^{1/2}
 \ll Z\left(\frac1Q+\sqrt{\frac{T_0}{Y_1}}+
                   \sqrt{\frac{T_0}{Y_2}}+\frac{T_0Q}{\sqrt N}\right).
$$
分组与 $e$ 的余量使后三项省固定幂，首项在 $F$ 充分大时支付全部对数。对 $T<|t|\le2T$，$T\ge T_0$，同法将 $T_0$ 换成 $2T$，费用至多比上式多 $O(T/T_0)$，另乘 $O_j((TZ^K/T_0)^{-j})$。取 $j$ 足够大，即使从 $Q=1$ 开始求和也可任意省对数幂。这一步不能把长频率尾部按点值直接截去。

对 $r\le Z^F$，$|t|\le T_0<N^{0.6}$，在预留素数上用 (4)。归一化误差 $O(Z^{-D})$，余下两组用 (3) 的二矩，每个二矩均 $O(1)$。故误差合计每盒 $\ll HZ^{-D}$。只有模一留下主项，由逆变换得到实积分。逆变换补回的模一频率尾也可用同一二矩界，预留轴的实积分只用平凡归一化界 $O(1)$。先固定 $K$，再取 $F,D,j$ 充分大，便可支付盒数、导子分段和反演损失。这证明 (1)。

固定余轴乘积 $c$ 后，模一主项对首轴的积分换元为 $n=cv$，再对其余轴按 $1/p$ 求和。端点扩张的光滑质量损失是 $O(HZ^{-K-1})$，因为 $\log v\gg Z$ 且其余轴的素数倒数和有界。按同一预留轴合并各二进盒，回到完整轴区间。由 Mertens 定理，固定正指数紧区间上 $\sum_p p^{-1}\delta_{\log_Np}$ 弱收敛至 $du/u$。又 $\log_N n=1+O(1/Z)$；约束区域的各边界超平面在剩余 $m-1$ 个变量中为零测集，先取固定宽度邻域，再令宽度趋零。因此得到 (2)，包括只有边界接触时的 $o(W/Z)$。

## 5. 在四标记证书中的代入

取 $\rho=0.930$，$2A\le N$，$A+H\le N$，$H\ge N^\rho$，$A N^\rho\le H^2$，以及
$$
 L=A+\lfloor H/4\rfloor,\quad R=A+\lfloor H/2\rfloor,\quad
 x=\log_N\max(R,H),\quad e=(\rho-.500001)x/\rho.
$$
则 $x\in[\rho,1]$，$R\le(3/2)H^2/N^\rho$，从而
$$
 h-\tfrac12-e
 \ge .000001+\left(\tfrac12-\frac{\rho-.500001}{\rho}\right)(x-\rho)
           -\frac{\log(3/2)}{2Z}.
$$
括号内为正，充分大时存在统一固定余量。取 $\epsilon=2\cdot10^{-7}$ 即可。相同计算给出 $h-x/2\ge \rho/2-O(1/Z)$，足以对直筛层 $\rho/2-.000001$ 使用 [Koukoulopoulos 所引 Timofeev (1.1)](https://arxiv.org/pdf/1405.6592#page=1)。若 $W>L$，二者相差至多 1，删去末项只多 $O(N^{\rho/2}Z)$。

对正分格按格号从小到大排标签，仍用有序分解，固定预留第一个标签。当 $m=3$ 时证书检查第二个格号的下端大于 $1-\rho$，剩余两轴可各作一组。当 $m=4$ 时第四轴单独一组，其余两轴一组。当 $m\ge5$ 时取第二、三轴一组，其余一组。后两种情况均有 $8/68>1-\rho$。三、四标签的严格不等式由整数格下端自动给出远大于 $\epsilon$ 的余量。格号碰到同一格时不限定其内部次序。对平方自由乘积，除以同格各重数的阶乘之积恰好消去重复；反射上界允许额外计入重素因子。

以上没有结论表明指数可以延伸到 $0.817$ 或 $0.87125$。若改变四标记表，必须重新核验正分格的分组。若只改变 $\rho$，还要重新计算两层及净下界。
