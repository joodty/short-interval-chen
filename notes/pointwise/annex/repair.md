# 稀疏改权也能保留低模的全部余类

2026 年 12 月 15 日 · [只删素数的构造](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) · [完整筛系数与积分](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) · [旧的多窗口补偿](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/trial-adversary.md) · [有限复算](repair_check.py)

## 1. 结论和限制

采用 [spacing §§1–3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的远端参数。令 $X$ 充分大，$Z=\log X$，$Z_2=\log Z$，
$$
 H=\lceil(2X)^{.87125}\rceil,\quad X/4\le A\le X/3,\qquad
 I=(A+\lfloor H/4\rfloor,A+\lfloor H/2\rfloor],\quad W=|I|.
$$
$A$ 为整数。偶目标 $X\le N\le2X$，$D=\lfloor N^{.498}\rfloor,\ L=\lfloor N^{.37124}\rfloor$，$L_*=\lfloor(2X)^{.37124}\rfloor$。符号 $F_N,\mathfrak S(N),B_N=\mathfrak S(N)W/\log N$ 均与该稿相同，$c_d$ 是[原始远端系数](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/README.md)。只在这一档计数。令
$$
 T_{N,I}(u)=\sum_{p\in I}u(p)F_N(p),\qquad u_0(p)=\log p .
$$
$p$ 遍历素数。所有区间端点均按实际整数处理。

存在 $\asymp X/H$ 个两两不交的合法窗口 $I_i$、分别配给它们的不同偶数 $N_i$，以及在整个素数集合上固定的**同一份非负权** $u(p)=a(p)\log p$，同时有

1. $.55\le a(p)\le1.993$，所选窗口以外 $a(p)=1$。每个选中窗口内满足
   $$
   \sum_{p\in I_i,\ a(p)\ne1}\log p\ll W Z_2^5/Z=o(W).
   \tag{1}
   $$
2. 各个见证窗内，真权满足 $T_{N_i,I_i}(u_0)=o(B_{N_i})$，改权满足
   $$
                         T_{N_i,I_i}(u)<-.0096 B_{N_i}.                 \tag{2}
   $$
3. 每个见证窗、每个固定 $C>0$ 都有
   $$
    \sum_{d\le L_*}\ \max_{a\bmod d}\ \sup_{I'\subseteq I_i}
    \left|\sum_{\substack{p\in I'\\p\equiv a\bmod d}}
               \big(u(p)-\log p\big)\right|\ll_C W Z^{-C}.            \tag{3}
   $$
   子区间可随模数和余类变化，右边按原窗长计。对应的单位类有
   $$
    \sum_{d\le L_*}\max_{(a,d)=1}\sup_{I'\subseteq I_i}
    \left|\sum_{\substack{p\in I'\\p\equiv a\bmod d}}u(p)
                         -\frac{|I'|}{\varphi(d)}\right|
                  \ll_C W Z^{-C}.                                    \tag{4}
   $$
   对 $u_0$ 的低模分布使用项目中 [Timofeev 的短区间输入](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md)。(4) 没有要求所有余类都取相同主项，只有单位类取 $|I'|/\varphi(d)$。
4. 实乘子可以让每个见证窗中的 $\sum a(p)$ 与 $\sum a(p)\log p$ 分别精确等于素数个数和素数对数和。可另选一份只用 $a(p)\in\{0,1,2\}$ 的权，仍满足 (1)–(4)，并精确保留素数个数。若只准 $0\le a(p)\le1$，则 (3) 的模 1 条件已经排除从 $o(B_N)$ 移至 (2) 的可能，见第 8 节。

量词如下。可以预先选好互不相交的这些位置。对每个固定位置，有至多 $O(X^{.9998})$ 个偶数需要剔除，此后可任选该位置的见证目标。每段先固定目标，再按这一段的公式定权，最后在整个整数轴上拼成一份权。例外集可随位置改变，选中的权也可依赖整批目标。各窗中的低模测试可任取余类，并未要求在同一个位置对许多目标都得到 (2)。这里的常数与 $o(1)$ 对位置一致。由于相邻窗等长且不交，(3) 也适用于任一长度 $O(W)$ 的测试段，只需切开与它相交的有界个修改窗口。没有在每一个模数内再对整条长度 $X$ 的轴任意选择位置。

[旧模型](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/README.md)已有低模指定类的保护，[trial-adversary (G)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/trial-adversary.md) 还有全部低模余类和子段的处理。本稿用相同的大筛原理，把改动限制在 [thin](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的稀疏集合上。没有同时要求旧模型的合数约数补偿，也没有保持每颗素数原有的权值。结论只针对模拟输入的识别能力，不能推出全体素数的陈氏计数失败。

## 2. 修正三颗素数命中时的权

对 $s=Pqr$，$q<r$，写
$$
 x=\log_X q,\qquad y=\log_X r,\qquad z=\log_X P,\qquad \sigma=x+y+z .
$$
取 [spacing (2)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的整个集合 $\mathcal S$，
$$
 .020\le x<y<.095,\quad z\le.34590,\quad
 .37130\le\sigma\le.43740,\quad
 \sigma+3x\ge.49810,\quad z+3y\le.49790,\quad z+y\le.37110.
$$
不预先排除整除 $N$ 的素数。由 $4x\ge.49810-.37110$ 有 $x\ge.03175$，而 $z>.18130$。写
$$
 K_s(t)=\prod_{\ell\mid s,\ \ell\ {\rm prime}}(1_{\ell\mid t}-1/\ell),
 \quad h_s=13.4xyz,\qquad G(t)=\sum_{s\in\mathcal S}h_sK_s(t).
$$
仍取 $Y=X^{1/Z_2^2},\ U=X^{.00003}$，$P_Y$ 为所有小于 $Y$ 的奇素数之积。令
$$
 J(t)=1_{(t,P_Y)=1},\quad
 J_0(t)=\sum_{\substack{b\mid(t,P_Y)\\b\le U}}\mu(b),\quad
 a_N(p)=1+J(N-p)G(N-p).                                                \tag{5}
$$
与 [thin §2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的 $g$ 相比，保留三颗都命中的项，用该三因子积的容斥修正原先的低模部分。确切地，
$$
 K_s(t)=1_{s\mid t}+
         \sum_{\substack{j\mid s\\ j<s}}\mu(s/j)(j/s)1_{j\mid t}.
$$
每个真约数均不大于 $X^{.37110}$。后面用到的是按整个 $s$ 合并后的既约加法频率。

**逐点正性。** 令 $S,T$ 依次为 $1\le t\le2X$ 中普通带和标记带命中素数的指数和，按不同素数计，$S+T\le1+o(1)$。令 $a_*=.03175,\ B=.095-a_*=.06325,\ C_*=.43740-.37130=.06610$。普通带的 $\sum_q x/q\le B+o(1)$，对每对普通素数，标记带的 $\sum_P z/P\le C_*+o(1)$。这些界来自素数倒数和，端点在远离零的固定紧区间内，误差一致。

在 $K_s$ 展开的八项中，三次与一次命中的项为正，二次与零次的项为负。对三次命中用 $\sum_{q<r,\ qr\mid t}xy\le S(S-a_*)_+/2$。只命中一个普通指标的正项中，给定它以后，另一普通因子可以比它大或小，但两种次序合计只数一次。由此
$$
 \begin{aligned}
 G(t)&\le13.4\left(TS(S-a_*)_+/2+BC_* S+B^2 T/2\right)+o(1),\\
 -G(t)&\le13.4\left(C_* S^2/2+BTS+C_*B^2/2\right)+o(1).
 \end{aligned}                                                        \tag{6}
$$
只需在 $S+T\le1$ 上最大化，超出的 $o(1)$ 由连续性吸收。[脚本](repair_check.py) 令 $i/10^5\le S\le(i+1)/10^5$，用两个上端 $S=(i+1)/10^5,T=1-i/10^5$ 代入非减式，得到两行分别小于 $.9921+o(1)$ 和 $.4447+o(1)$。所以 (5) 在每个实际点都满足所需正下界。对 $p\in I$，$p>Y$，故改动必有 $J(p)=J(N-p)=1$。[thin §4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的双粗糙上界直接给 (1)。

## 3. 绝对误差在所有低模余类上的截断

对固定 $N$ 考察所有 $p\in I$。以下把 $J$ 换成 $J_0$ 的误差在模数和之前处理。若 $J(t)\ne J_0(t)$，则有 $b\mid(t,P_Y)$ 满足 $U<b\le UY$，取一串因子积首次越过 $U$ 即得。因此
$$
 |J(t)-J_0(t)|\le
  2\sum_{\substack{a\mid(t,P_Y)\\a\le U}}
   \sum_{\substack{b\mid(t,P_Y)\\U<b\le UY}}1 .
$$
对每个 $d\le D_*=\lfloor(2X)^{.498}\rfloor$ 取任一余类。固定 $a,b$，同时满足 $[a,b]\mid N-p$ 及该类的整数至多 $O(W/[d,a,b])$，因为 $D_* U^2Y=o(W)$。这对任意子区间都成立。记 $l=[a,b]$，则
$\sum_{d\le D_*}1/[d,l]\ll Z\tau(l)/l$，由 $(d,l)=\sum_{j\mid(d,l)}\varphi(j)$ 得到。故对 (3) 中的误差乃至扩大至 $D_*$ 的误差，由 (6) 有上界
$$
 \ll Z^2 \sum_{\substack{a,b\mid P_Y\\ b>U}}
                 \frac{\tau([a,b])}{[a,b]}
 \le Z^2 U^{-1/\log Y}
        \prod_{\substack{2<\ell<Y\\\ell\ {\rm prime}}}
              \left(1+\frac{2+4\ell^{1/\log Y}}{\ell}\right)
 \ll_C Z^{-C},                                                        \tag{7}
$$
这里已除以 $W$。最后一步用 $\log U/\log Y=.00003Z_2^2$。本界不需对 $N$ 平均，且不把只有超对数衰减的误差再乘 $X^{o(1)}$。

## 4. 两个大筛估计各用在哪里

在同一个固定窗上写
$$
 \Theta_{d,a}(I')=\sum_{\substack{p\in I'\\p\equiv a\bmod d}}\log p,\qquad
 U_{d,a}(I')=\sum_{\substack{p\in I'\\p\equiv a\bmod d}}(\log p)G(N-p),
 \qquad R_d=\sum_{\substack{s\in\mathcal S\\s\mid d}}h_s\varphi(s)/s.
$$
下标只写 $d$ 时，取 $a=N\bmod d$。$R_d=O(1)$，因为 $d$ 上多项式范围内大于 $X^{.03175}$ 的素因子数有界。令 $\|\cdot\|_2$ 表示对 $X\le N\le2X$ 的均方根，可从全部整数限制到偶数，只增加绝对常数。取 $D_1=D_* U,\ L_1=L_* U$。将 [trial-adversary (F)、(G)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/trial-adversary.md) 的 $k=1$ 证明用于新的指数，得到
$$
 \begin{aligned}
 \left\|W^{-1}\sum_{d\le D_1}\sup_{I'\subseteq I}
           |U_d(I')-R_d\Theta_d(I')|\right\|_2
       &\le X^{-.000195+o(1)},\\
 \left\|W^{-1}\sum_{d\le L_1}\max_{a\bmod d}\sup_{I'\subseteq I}
            |U_{d,a}(I')|\right\|_2
       &\le X^{-.01589+o(1)}.
 \end{aligned}                                                        \tag{8}
$$

给出细节。对间距至少为 $\delta$ 的圆周频率所成的指数矩阵，整数段长度 $M$ 时，算子范数平方为 $O(M+\delta^{-1}\log(2/\delta))$，直接用几何级数估计矩阵乘伴随矩阵后的绝对行和即可。正向和对偶方向都成立。以下以 $X^{o(1)}$ 吸收大筛、分档和约数损失。每次取子段上确界，将 $I$ 的整数点补齐到二进树，任一段可拆为每层至多两个节点的并。对各段平方用 Cauchy，同层节点的输入平方和相加正好不超过全段平方和。因而只付对数幂。

**第一行。** 若 $s\mid d$，在 $p\equiv N\bmod d$ 上 $K_s(N-p)=\varphi(s)/s$。其余按 $g=(s,d)$ 和 $v=s/g\asymp V$ 分档。写 $N=c+dn,\ p=c+dj$，$(v,d)=1$ 使得
$$
             K_s(N-p)=(\varphi(g)/g)K_v(n-j).
$$
用 $K_v(y)=v^{-1}\sum_{u\bmod v}^{*}e(uy/v)$，星号限于可逆类。先对 $n$ 用对偶大筛，再对 $j$ 直接用大筛，既约频率间距 $\gg V^{-2}$，固定 $c$ 的平方和至多
$$
       X^{o(1)}(X/d+V^2)V^{-2}(W/d+V^2)
                 \sum_{p\in I,\ p\equiv c\bmod d}\log^2p .
$$
在 $c$ 上求和只付 $WX^{o(1)}$。除以 $X$、开方，再乘 $d/W$，得到
$$
       X^{o(1)}\left(V^{-1}+\sqrt{d/W}+\sqrt{d/X}+dV/\sqrt{XW}\right).
$$
$X^{.03175}\ll V\ll X^{.43740}$，$d\ll X^{.49803}$。最弱幂为 $.49803+.43740-(1+.87125)/2=-.000195$。按 $1/d$ 加总即得。

**第二行。** 现在固定 $d,a$，$p=a+dj$，不预先限制 $N\bmod d$。按 $g=(s,d),\ s\asymp S_0$ 分档。外部既约频率 $u/s$ 间距 $\gg S_0^{-2}$，有 $S_0^2\ll X^{.8748}$。对 $N$ 平方求平均后，内频率 $du/s$ 约分为分母 $s/g$，不同既约频率的间距 $\gg g^2/S_0^2$，相同频率的重数恰为 $\varphi(g)$，因为 $s$ 平方自由且 $(d/g,s/g)=1$。再次大筛，先将余类最大值的平方放大为各类平方和，即得每档的均方至多
$$
             WX^{o(1)}\left(\frac1g+\frac{g W}{dS_0^2}\right).
$$
这里 $d\le L_1<s$，故 $g\ll S_0 X^{-.03175}$，且 $S_0\gg X^{.37130}$。开方后对 $d$ 求和、除以 $W$，至多
$$
       X^{o(1)}
           \left(\frac{L_1}{\sqrt W}+\sqrt{\frac{L_1}{X^{.37130+.03175}}}\right),
$$
两幂分别为 $-.064355$ 与 $-.01589$，证毕。

## 5. 同时保护低模，找出高模的主项

在 (8) 两行中，均丢掉归一化后的非负量超过 $X^{-.00005}$ 的目标。由平方平均，例外数至多 $X^{1-2(.000195-.00005)+o(1)}=O(X^{.9998})$。以下固定其余目标。

**低模。** 对 $d\le L_*$ 任意余类及任意子段，先用 (7)，再展开 $J_0$。每个 $b\le U$ 的条件 $p\equiv N\bmod b$ 与原余类合并，无解时给零，有解时是模 $n=[d,b]\le L_1$ 的某一类。该类可依赖 $N$，因 (8) 第二行已取最大值。每个 $n$ 最多由 $\tau(n)^2$ 对 $(d,b)$ 得到，故保留固定幂余量。加上 (7) 得 (3)。

**真权输入。** 使用 [SoloDirect 第 3 节](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md) 所述的 [Timofeev 短区间估计](https://www.mathnet.ru/links/164b73265c2e7026fd1d2b989908670d/im1297_eng.pdf#page=1)。在 $x\asymp X$、$y\asymp W$ 上，$L_*<X^{.87125-.5}$ 留有固定幂余量，故对数模数代价可任意选。为取子段最大值，先把窗口等分为 $\lceil Z^K\rceil$ 段，端点取整，段长均为 $\asymp W/Z^K$，各非空网格段长度仍足以应用该估计，取足够高的对数精度后对 $O(Z^{2K})$ 段求和。每个边角对模 $d$ 的费用至多 $O(Z(1+W/(dZ^K)))$，主项边角用 $\sum_{d\le L_*}1/\varphi(d)\ll Z$。先取 $K>C+4$ 即可。若用 $\Lambda$ 版本，高次幂合计 $O(L_*\sqrt X Z^2)$ 也省固定幂。这样得到 (4)。

在较大模数上，还需对原权的**指定余类**用
$$
       \sum_{\substack{d\le D_1\\(d,N)=1\\d\ {\rm sf}}}
                  |\Theta_d(I)-W/\varphi(d)|\ll_C WZ^{-C}.             \tag{9}
$$
这里 sf 表示平方自由。证明沿用 [trial-adversary (H)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/trial-adversary.md)。对平方自由 $v\le D_1$，令 $P_v(N)=\sum_{p\in I}(\log p)K_v(N-p)$。对各 $v>X^{.1}$ 把 $N$ 的均方扩大到整周期，用既约频率正交得
$$
       \|P_v\|_2^2\ll v^{-2}\sum_{u\bmod v}^{*}
                    \left|\sum_{p\in I}(\log p)e(-up/v)\right|^2.
$$
在 $v\asymp V$ 上 Cauchy 及大筛给
$\|W^{-1}\sum_{v\asymp V}|P_v|\|_2\ll X^{o(1)}(V^{-1/2}+\sqrt{V/W})$。合计 $X^{-.05+o(1)}$，同样的门槛只需再丢 $O(X^{.9998})$ 个目标。对 $(d,N)=1$，
$$
 \Theta_d-W/\varphi(d)=\sum_{v\mid d}(v/d)
                   \big(P_v-W/(v\varphi(v))\big).
$$
低于 $X^{.1}$ 的 $v$ 用反演方向与原权低模估计，两个方向各付一次调和和。高于 $X^{.1}$ 的确定性主项可忽略，得到 (9)。同一大筛与 $|A_v|\ll Z$ 还给出 $T_{N,I}(u_0)=o(B_N)$。以上例外判据均不依赖所取的对数幂 $C$。

**高模响应。** 记
$$
 \Delta_d=\sum_{p\in I,\ p\equiv N\bmod d}(\log p)J(N-p)G(N-p),
 \qquad
 V_Y^*(N)=\prod_{\substack{2<\ell<Y\\\ell\nmid N}}
                          (1-1/(\ell-1))
$$
其中 $\ell$ 为素数。对 $d\le D_*$，若 $(d,P_Y)>1$，则 $\Delta_d=0$。下式只对奇平方自由且 $(d,N)=1$ 的 $d$ 求和：
$$
  \sum_{d\le D_*}
    \left|\Delta_d-
     1_{(d,P_Y)=1}R_d V_Y^*(N)\frac W{\varphi(d)}\right|
                       \ll_C WZ^{-C}.                                \tag{10}
$$
先保留 $(d,P_Y)=1$ 的各行，用 (7) 换成 $J_0$。展开后 $n=db$，$(d,b)=1$。若 $(b,N)>1$ 则 $p\equiv N\bmod b$ 无解，因 $p>b$。其余 $n$ 仍平方自由，且 $R_{db}=R_d$，因 $b$ 的所有素因子小于每个 $s$ 的最小素因子。由 (8) 第一行可将 $U_{db}$ 换为 $R_d\Theta_{db}$，每个 $n$ 只付 $\tau(n)$，固定幂节省足够。再用 (9) 换成 $R_d W/\varphi(db)$。这次不能仅按最大约数数目付费。令 $E_n=\Theta_n-W/\varphi(n)$，由 $|E_n|\ll WZ/n$ 和 $\sum_{n\le D_1}\tau(n)^2/n\ll Z^4$，
$$
 \sum_n\tau(n)|E_n|
      \le(\sum_n|E_n|)^{1/2}(\sum_n\tau(n)^2|E_n|)^{1/2}
      \ll_C WZ^{-C}
$$
只需在 (9) 先取更高次数。最后
$$
 \sum_{\substack{b\mid P_Y,\ b\le U\\(b,N)=1}}\frac{\mu(b)}{\varphi(b)}
       = V_Y^*(N)+O_C(Z^{-C})
$$
由与 (7) 相同的 Rankin 界得到。因 $R_d\ll1$ 且 $\sum 1/\varphi(d)\ll Z$，证得 (10)。

## 6. 回到原筛的高分母

以 $t=N-p$，将原场写作
$$
 F_N(p)=\sum_{d\le D}c_d1_{d\mid t}
                  -\sum_{v\le L}A_v K_v(t).
$$
低项乘改动量后由 (3) 得 $O_C(W Z^{-C})$。具体地展开 $K_v$，对每个 $j\le L$，累积系数模长至多
$\sum_{v\le L,\ j\mid v}|A_v|j/v\ll Z^2$。其余用 (10)，得
$$
 T_{N,I}(a_N u_0)-T_{N,I}(u_0)
    = W V_Y^*(N)\sum_{\substack{d\le D\\(d,P_Y)=1}}
                           \frac{c_d R_d}{\varphi(d)}
       +O_C(WZ^{-C}).                                                 \tag{11}
$$
每个 $s\mid d$ 分开计，写 $d=sj$。由 [spacing §5](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md)，若 $(s,N)=1$，原标记与普通素数范围满足要求，$Pr^3\le X^{.49790}$，而 $Prq^4\ge X^{.49810}$。因此任何额外的普通素数必须小于 $q$，否则前三颗普通素数的前缀检验不通过。原始系数为 $c_{sj}=-\lambda_E^+(j)/2$，其中 $E=\lfloor D/s\rfloor+1$，上筛的素数集在 (11) 中是 $Y\le\ell<E^{1/3},\ \ell\nmid N$。确实 $E^{1/3}<q$ 且 $E^{1/3}>Y$ 一致成立。这里没有对尾部单独取绝对值。由 $\varphi(sj)=\varphi(s)\varphi(j)$，主项变成
$$
       -\frac W2\sum_{\substack{s\in\mathcal S\\(s,N)=1}}
              \frac{h_s}{s}\,
              V_Y^*(N)\sum_j\frac{\lambda_E^+(j)}{\varphi(j)}.        \tag{12}
$$
按首个失败奇前缀分组，与 [spacing (6)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 相同，将每个局部命中率改为 $1/(\ell-1)$。被删的每组都是非正数。因此 (12) 中的尾部满足
$$
 V_Y^*(N)\sum_j\frac{\lambda_E^+(j)}{\varphi(j)}
   \ \ge\ \prod_{\substack{2<\ell<E^{1/3}\\\ell\nmid N}}
                           (1-1/(\ell-1))
   =\frac{(6e^{-\gamma_{\rm E}}+o(1))\mathfrak S(N)}
                {(.498-\sigma)Z}.
$$
最后一步由 $1-1/(\ell-1)=(1-1/\ell)(1-1/(\ell-1)^2)$ 与 Mertens 乘积给出。$E^{1/3}\gg X^{.0202}$，$N$ 的更大素因子修正一致为 $1+o(1)$。这一处出现 $\mathfrak S(N)$，因为已经固定 $N$ 在素数上计算主项。不能将 [thin §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 对全部偶数取平均时的 $1/\ell$ 原样代入。

删去 $(s,N)>1$ 的项只损 $o(1)$ 的倒数质量。事实上 $s$ 中每颗素数至少为 $X^{.03175}$，而 $N$ 只有有界个这么大的素因子。于是由 [spacing §5 的 364708 个内接盒](spacing_check.py)
$$
 \liminf_{X\to\infty}
 \sum_{\substack{s\in\mathcal S\\(s,N)=1}}\frac{xyz}{s(.498-\sigma)}
                      \ge .000432714 .
$$
结合 $3e^{-\gamma_{\rm E}}>1.68$ 和
$13.4\cdot1.68\cdot.000432714>.00974$，(11)–(12) 与 $T_{N,I}(u_0)=o(B_N)$ 给出
$$
                      T_{N,I}(a_Nu_0)<-.00970 B_N .                   \tag{13}
$$
所有估计只剔除了 (8)、(9) 的例外集。将 $A$ 从 $\lceil X/4\rceil$ 开始每次增加 $W$ 直至 $X/3$。所得相接窗口数 $\asymp X/H$，每一位置至少有 $\gg X$ 个可选目标，可逐次避开先前的选择。按窗取 (5) 即得全局单一权。

**另一条存在性验证。** 如果只要求 (1)–(3) 和真权信号为 $o(B_N)$，不要求每窗只剔除 $O(X^{.9998})$ 个目标就有 (13)，还可跳过 (8) 第一行及 (9) 的主项替换。按 [thin §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 固定 $p$ 对全部偶目标平均，比较 (5) 与该稿的 $1-J+Jw$。差为
$$
          J(t)\left(1+\sum_{s\in\mathcal S}h_s
                      \sum_{j\mid s,\ j<s}\mu(s/j)(j/s)1_{j\mid t}\right).
$$
括号为 $1+G-w$，由 (6) 与 $0\le w\le1$ 一致有界，故用 [thin (2)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 可先把 $J$ 换为 $J_0$，即使乘上 $F_N$ 的 $O(Z^2\tau(t))$ 也只损超对数误差。展开后在 [spacing (4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 中用 $jb$ 代替原 $s$，常数项单取 $j=1$。因 $(j,b)=1$ 且 $jb\le X^{.37113}$，对 $v>L$ 有 $v/(v,jb)\gg X^{.00011}$。求平均的主项在乘权 $j/s$ 后带因子 $1/(sb)$ 及该大余因子的平方倒数，故按该稿 (5) 后的估计总计省幂。常数项改为 $1/b$。计数端点总误差至多 $X^{.498+.43740+.00003-1+o(1)}$。于是 [thin §3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的 $-.00972/Z$ 平均信号仍成立。按 [spacing §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 对素数对数质量至少 $.995W$ 的 $\gg X/H$ 个窗分别平均，仍有 $X^{1-o(1)}$ 个目标低于 $-.0096B_N$，可以先留小余量再删 (8) 第二行的例外和 (9) 中大 $v$ 的原权例外。这个存在性论证不调用真实素数的短区间等差分布；(4) 仍需要真实低模的分布输入。

## 7. 精确保留总量与稀疏整数乘子

先对 (5) 作微调。固定一窗 $I=(l,l+W]$，令 $\mathcal R$ 为其中 $J(N-p)=1$ 的素数集，$M=|\mathcal R|$。由 (13)、真权信号和第 8 节的粗二矩，
$$
 W/Z\ll Z\sqrt{M W Z^7},\qquad M\gg W/Z^{11}.
$$
写 $v_p=(X/W)\log(p/l)$，有 $v_p=O(1)$，相邻点间距至少为常数倍的 $1/W$。将点排序，首尾各四分之一相距 $\gg M/W$，故 $1,v_p$ 在 $\mathcal R$ 的均匀分布下的 Gram 行列式即方差，至少为常数倍的 $(M/W)^2\gg Z^{-22}$。对 (3) 中 $d=1$ 用 $v_p^j/\log p$ 作分部求和，此函数的上界和变差均为 $O(1/Z)$，故
$$
 M^{-1}\sum_{p\in\mathcal R}(a_N(p)-1)v_p^j\ll_C Z^{-C}\qquad(j=0,1).
$$
在 $\mathcal R$ 中给乘子加上 $c_0+c_1v_p$，解上述 Gram 矩阵的二元方程使两式精确为零。两系数仍对每一固定 $C$ 都是 $O_C(Z^{-C})$。因 $\log p$ 是 $v_p$ 的仿射函数，两种总量都精确保留。(6) 有严格余量，(1) 仍成立。用每类至多 $O(W/d)$ 个点及同一粗二矩，(3) 的额外代价 $\ll_C WZ^{2-C}$，信号改动 $\ll_C WZ^{9/2-C}$。仍可保留 (2)–(4)。

在每个选定窗口上，只对 $\mathcal R$ 中的素数独立投掷。以调整后乘子的一半为概率选乘子 2，其余选 0。其他素数仍取 1。期望等于调整后乘子，所有可能的改动点仍满足 (1)。

对固定的模数 $d\le L_*$、余类及子段，项数为 $O(W/d)$，每项的取值区间长 $O(Z)$。对独立变量用 Hoeffding 不等式，在误差 $Z^2\sqrt{W/d}$ 之外的概率为 $O(\exp(-cZ^2))$。每个窗的离散子段数至多 $O(X^2)$，全部测试加起来也只为 $X^{O(1)}$ 个。可另对每个窗口的 $F_{N_i}$ 信号同时使用同一界，由点值 $X^{o(1)}$，只需把误差放到 $W^{1/2} X^{o(1)}$，其中可明确取 $Z^2\sqrt W(1+\max_{i,p}|F_{N_i}(p)|)$，最大值限于相应窗口。因此存在一次实现使所有测试通过。逐模误差总计
$$
          \ll Z^2\sqrt{W L_*}=o(W Z^{-C})
$$
对任意固定 $C$ 成立，(13) 的严格余量也足够。同时以同一概率估计控制每窗不带对数的计数误差 $|k|\le Z\sqrt W$。该误差 $k$ 等于取 2 的点数减取 0 的点数，把较多的一边改 $|k|$ 个为 1 即精确校正。对 (3) 额外费用至多 $O(L_*Z^2\sqrt W)$，由 $.37124<.87125/2$ 仍省幂。对信号的改动也仅 $\sqrt W X^{o(1)}$。乘子 2 的点要计两份原对数质量。非平凡整数乘子不可能同时精确保留对数和，这由素因子分解唯一性立得。

## 8. 为什么单向删除无效

若全窗 $0\le u(p)\le\log p$ 且 (3) 成立，取 $d=1$ 有
$\sum_{p\in I}(\log p-u(p))\ll_C W Z^{-C}$。利用 $|F_N(m)|\ll Z^2\tau(N-m)$ 及 $\sum_{m\in I}|F_N(m)|^2\ll WZ^7$（[distinct §7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/distinct.md) 中的四约数界），Cauchy 给
$$
 |T_{N,I}(u)-T_{N,I}(u_0)|
      \ll_C (WZ^{-C})^{1/2}(WZ^8)^{1/2}.
$$
故任意对数精度的模 1 质量守恒迫使信号改动也省任意对数。单向增加且 $u(p)\ll\log p$ 同理。这解释了为何 (5) 需要允许上、下两个方向的改动。

## 9. 复算范围

在本目录运行

~~~text
python -I -B -X utf8 repair_check.py
~~~

[程序](repair_check.py) 用标准库核对有理参数、逐点上包、三因子核的约数展开、频率约分重数和两种局部均值。均匀单位类模型中 $s\nmid d$ 的有限均值一般不等于零，程序特意保留这一小量。另需 [spacing_check.py](spacing_check.py) 的内接积分证书。有限检验不代替大筛、渐近分布或真实 Chen 下界。
