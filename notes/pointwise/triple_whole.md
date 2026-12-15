# 对一组固定三素数前缀直接计入全部后缀

2026 年 12 月 15 日 · [数值复算](triple_whole.py) · 纸面分析

## 1. 本次不切掉任何额外素因子

沿用 [triple §1](triple.md) 的远端 $X,N,I,W,B$、$\mathcal R$ 和 $s=Pqr$，指数分别为 $z,x,y$，$x<y<z$，$d=x+y+z$。取 $\mathcal R$ 里的三维盒。对四维网格的第四维左端 $.015,.0155,\ldots,.035$，分别算 [triple_band §2](triple_band.md) 的 $a_0+.12875$，**不要求**该值大于 $.39994$，取 41 个数的最大值为 $T_*$。另外要求四维上端和都不超过 $.4095$。这是为了挑出可与前述单颗中间素数检验对照的一组三素数前缀。以下只用盒的几何边界，不假定那些条件性双线性估计成立。

令 $\mathcal S_c$ 为 $T_*\le c$ 的入选前缀，$D=\lfloor N^{.498}\rfloor$。对每个充分大的偶数 $N$ 及每个指定远端窗，考虑
$$
   \mathcal V_c=\{se\le D:\ s\in\mathcal S_c,\quad
                     se\ {\rm squarefree},\quad (se,2N)=1\}.
$$
**这里 $e$ 完全不要求小或光滑。** 所有非零系数的额外素因子自动小于 $q$，$s$ 是前三颗，彼此不重复。结论为
$$
     \sum_{p\in I\ {\rm prime}}\log p\sum_{v\in\mathcal V_c}
          A_v K_v(N-p)>-C B.                                           \tag{1}
$$

| $c$ | 三维盒 | 用低模分布和联合筛的 $C$ | 再用项目谱估计的 $C$ |
|---:|---:|---:|---:|
| .4250 | 48 | .000952 | .000746 |
| .4260 | 136 | .002648 | .002071 |
| .4270 | 296 | .005573 | .004349 |
| .4280 | 535 | .009771 | .007614 |
| .4283 | 681 | .012296 | .009576 |

各行嵌套，第一种费用**不用项目的谱估计**。仅用 [Timofeev 的短区间低模输入](https://arxiv.org/pdf/1405.6592#page=1)、Mertens、一维原筛上下界及下文的非负联合筛。第二种费用还依赖 [spectral §§2–7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spectral.md) 的普通同余非零频估计。最后一行的极限调和质量 $\sum_s1/s$ 在 $.000100364$ 与 $.000102366$ 之间。此族只占 [triple](triple.md) 原三维选区的一小部分，不能把结果外推给整个 $\mathcal R$。

**账目。** 使用 (1) 时先按三素数前缀把所有这些 $s$ 从 triple、triple_four、triple_band 的估计中移出，其他盒仍可使用各自的估计。不能把重复前缀的分母再计一次。若只采用本稿的第一种估计，其他论文中对同一批前缀的纸面估计并非它的前提。

## 2. 全尾还原后，八个整除项只需上界两个

写 $I_a(t)=1_{a\mid t}$，$E_s=\lfloor D/s\rfloor+1$，
$Q_s=\{p:\ p^3<E_s,\ p\nmid 2N\}$，$f_s$ 为在 $Q_s$ 上级别 $E_s$ 的原上 Rosser 筛。所选盒满足
$$
 .042\le x<y\le.0765,\quad .2358\le z\le.2638,\quad
                 .37130\le d\le.37380 .
$$
与 [triple_hidden (1)](triple_hidden.md) 相同，在 $t=N-p$ 上，
$$
        -\sum_{e:\,se\in\mathcal V_c} A_{se} K_{se}(t)
           =\tfrac12 K_s(t) f_s(t),\qquad f_s(t)\ge0 .
$$
展开
$$
 K_s=I_s-I_{Pq}/r-I_{Pr}/q-I_{qr}/P
          +I_P/(qr)+I_q/(Pr)+I_r/(Pq)-1/s .
$$
先舍去 $-I_{Pq}/r-I_{Pr}/q$。$-I_{qr}/P+I_q/(Pr)+I_r/(Pq)-1/s$ 的总和乘 $f_s(t)$ 再乘素数对数权后是 $o(B)$。确实，记
$$
       \mu_s^+=\sum_j\lambda^+_{E_s}(j)/\varphi(j),
        \qquad \Delta_s=.498-d .
$$
上面四项对应 $b=qr,q,r,1$；展开 $f_s$ 后 $bj\le D/P\le X^{.2622+o(1)}$。将 $I_{bj}$ 的素数对数和换成 $W/\varphi(bj)$。对固定 $bj$ 而言，$b$ 的分解只用有限次约数选择，补位置的素数按倒数求和只费固定常数；若把约数代价写成固定次约数函数，可先在远小于 $.3712$ 的范围内按大素因子个数分组。具体来说，$b$ 的素数指数至少 $.042$，候选位置有绝对常数个。$j$ 均与 $s$ 互素，故合计误差由低模输入控制。四项主项在各自的 $b/\varphi(b)=1+o(1)$ 下正好按 $-1+1+1-1$ 消去。原筛均值上界为
$$
          \mu_s^+\le(4+o(1))\,\frac{\mathfrak S(N)}{\Delta_s\log N}.     \tag{2}
$$
这是 $F(3)=2e^{\gamma_E}/3$ 乘 $Q_s$ 上单位命中率的完整乘积，见 [Suzuki 引理 14.7](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97)。因此只余 $I_s f_s$ 和 $I_P f_s/(qr)$。

## 3. 在第二个正项中先减掉可直接求和的下筛

每盒的 $z$ 上端记 $z_+$，低模级别取
$$
       R_s=\min(E_s,\lfloor X^{.37120-z_+}\rfloor+1).
$$
若 $R_s=E_s$，可直接用低模分布计算 $I_P f_s$。否则取同一素数集 $Q_s$ 上级别 $R_s$ 的下 Rosser 筛 $f_s^-$。令 $u_s=\log R_s/\log(E_s^{1/3})$；有 $2<u_s\le3$，各边界可按 $o(1)$ 处理。因为
$$
            f_s-f_s^-\ge0 ,
$$
可只对这份差用较贵的联合上筛，而 $I_P f_s^-$ 在 $P R_s\le X^{.37120+o(1)}$ 内直接求和。不同盒的比较数有限，按 $1/(qr)$ 加总后低模误差仍只需固定对数幂。$P$ 是唯一大标记，$j$ 只能由小于 $q$ 的素数组成。记 $\mu_s^-$ 为下筛在 $1/(p-1)$ 概率下的均值，用 $f(u)=2e^{\gamma_E}\log(u-1)/u$ 得
$$
     \mu_s^-\ \ge\
       \left(4\frac{3\log(u_s-1)}{u_s}+o(1)\right)
               \frac{\mathfrak S(N)}{\Delta_s\log N}.                  \tag{3}
$$
设 $x_-,y_-,z_-$ 为本盒下端，取
$$
       u=\frac{3(.37120-z_+)}{.498-x_--y_--z_-},\qquad
       Q=\begin{cases}
             1,&u\ge3,\\
             6(\tau+\tau^3/3+\tau^5/5)/u,\quad \tau=(u-2)/u,&u<3 .
          \end{cases}
$$
若 $u<3$，则 $u_s\ge u+o(1)$，且 $3\log(u-1)/u$ 在 $[2,3]$ 递增。第二行给它的有理下界。若 $u=3$ 而端点取整造成 $R_s$ 略小于 $E_s$，仍可直接对该盒用 $E_s$，因为 $P E_s\le X^{.37120+o(1)}$。$Q=1$ 时不再单列下筛。

## 4. 两种联合上界及费用

记 $m_s=I_s f_s,\ m_P=I_P(f_s-f_s^-)$。对任意固定盒，两者都非负。在真素数 $m$ 上以 $\log N$ 上包对数，加入 $m$ 为奇数及奇素数上的级别 $X^\lambda$、筛限 $X^{\lambda/3}$ 的上 Rosser 筛。第一种做法分别选
$$
        \lambda_s=.37324,\qquad \lambda_P=.37324+x_-+y_- .
$$
展开筛约数 $a$ 及 $f_s$ 或 $f_s^-$ 中的 $j$，分别与 $b=s,P$ 处的同余合并。取整误差在每个盒中合计省幂。确实，对固定 $s$，满足 $j\le E_s$ 的个数 $\ll D/s$，$a$ 的个数 $\ll X^\lambda$。第一项的误差和
$\ll Z X^{.37324}D\sum_s1/s=o(B)$。第二项另外乘 $1/(qr)\le X^{-x_--y_-}$，相应代价不变。

第二种做法都取 $\lambda=.52424$。此时必须保留带符号的非零频，使用 [spectral §§2–7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spectral.md) 的普通同余部分。其用法与 [primes §11.2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/primes.md) 相同，零频为 $W1_{(a,bj)=1}/(abj)$，保留作主项。奇数条件按两种步长拆开，至多 $2X^{.52424}<H N^{-.347}$。$b=s$ 时 $sj$ 就是原标记行；$b=P$ 时固定 $q,r$，外付 $1/(qr)$ 调和和。$Pj$ 的未标记前缀乘当前素数满足该稿 (3)，因为整个 $Pj$ 至多 $D/(qr)+O(P)$，尾素数小于 $X^{.0423}$。这个检验同时适用于下筛 $f_s^-$。原标记大小、排序、级别及前缀比较均为该稿 §2 允许的分离条件。非零频部分不逐个模数估计。

**两种做法的零频相同。** 先按 $b\mid N-m$ 条件处理，概率 $1/b$。固定 $Q_s$ 的命中指示后，筛 $m$ 的各奇素数处条件概率为 $0,1/(p-1),1/p$ 之一。若 $p\mid b$ 则概率为 0。上筛完整平均至多 $(F(3)+o(1))$ 乘完全避开这些奇素数的概率，因为满足一致的一维逆积界。将这个上界乘非负的 $f_s$ 或 $f_s-f_s^-$ 再去条件，得到被乘项在 $Q_s$ 上恰按 $1/(p-1)$ 命中的平均。$Q_s$ 全在上筛限以内，$b$ 与 $Q_s$ 互素。$b$ 处删去的素数只引入 $1+o(1)$ 倍率。加上奇数条件及对数权后得到倍率 $C_s=2/\lambda_s,\ C_P=2/\lambda_P$。具体地，第一份按 $W/s$ 归一，第二份加回精确下筛、乘 $1/(qr)$ 后同样按 $W/s$ 归一，其两笔主项上界分别为
$$
      C_s\mu_s^+,\qquad
      \mu_s^-+C_P(\mu_s^+-\mu_s^-).
$$
$Q=1$ 时第二笔为 $\mu_s^+$。端点 $1+o(1)$ 误差由同一均值界吸收。因 $C_P>1$，代 (2)–(3) 得 (1) 的费用上界
$$
 \sum_{\rm boxes}\frac{(.0005)^3}{x_-y_-z_-}
       \frac{2}{.498-x_+-y_+-z_+}
             \{C_s+C_P-(C_P-1)Q\}+o(1).
$$
[程序](triple_whole.py) 用有理数逐盒合计。最后一行若不减下筛，两种费用分别为 $.015506$ 与 $.012514$ 以下；减去后为 $.012295882$ 与 $.009575887$ 以下。费用有实际节省，仍然只够覆盖很小一部分全部三素数前缀。
