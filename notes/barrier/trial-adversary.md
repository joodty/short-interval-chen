# 在真实素数上冻结一套权，同时补偿合数约数和与缩窗统计

2026 年 12 月 15 日，纸面推导。本文用 [README 第 1 节](README.md#1-固定输入和原始反例)的三因子权和原题实际筛系数。下称“第六次更新”的是[原项目第 7 至 10 节](https://github.com/joodty/short-interval-chen/blob/72561689dfac034811a9fca846dbe6b28929eefd/PROGRESS-2026-12-14.zh.md#L1734-L1870)。证明只针对这些统计的识别能力。真 $\Lambda$ 的逐点恒等式固定每个原子，本文的假权不满足该恒等式，不能作为原题的反例。

## 1. 结果与边界

沿用 $X\le N\le2X$ 偶，$A=\lfloor X/4\rfloor,\ H=\lceil(2X)^{.87125}\rceil$，$I=(l,R]=(A+\lfloor H/4\rfloor,A+\lfloor H/2\rfloor]$，$W=R-l\asymp X^{.87125}$。记 $Z=\log N,\ B=\mathfrak S(N)W/Z,\ D_*=\lfloor(2X)^{.498}\rfloor$。给定函数 $\alpha$，定义
$$
 D_\alpha(n)=\sum_{d\mid n}\alpha(d),\qquad
 E_a(m)=D_\alpha(am)-D_\alpha(a)-\log m.
$$
对真 $\Lambda$，这些 $E_a$ 恒为零。下文构造两种冻结权。其共同性质如下。

* 对充分大的 $X$，除下文给定数目的偶数 $N$ 外，可为每个这样的 $N$ 选定**一套** $\alpha$，此后所有检验使用同一套数值。不声称同一套权能在一段目标上同时制造负偏差。
* 所有合数、1 和所有高次素数幂上的 $\alpha$ 都恰为 $\Lambda$。每个素数上的权为正，且在 $.04\log p$ 和 $43\log p$ 之间。只改 $I/k=(l/k,R/k]$ 中的真实素数，$1\le k\le K=X^\kappa$。$\alpha$ 在窗口 $I$ 上恰为 README 原权，故
  $$
    T_N(\alpha)=\sum_{p\in I}\alpha(p)F_N(p)<-.00964B,\qquad
    T_N(\Lambda)=o(B). \tag{A}
  $$
* $a<l/K$ 时 $D_\alpha(a)=\log a$，因此 $E_a(m)=D_\alpha(am)-\log(am)$。更大的乘子也可检验，但需保留 $D_\alpha(a)$ 这一可直接观测的基线。以下任取固定常数 $C>0$，同时允许全部 $a\le X^C$。

**单窗方案。** 取 $\kappa=.024$。除 $O(X^{.99984+o(1)})$ 个偶数外，每个 $N$ 可使
$$
 \sup_{a\le X^C}\sum_{d\le D_*}\ \sup_{J'\subset I}
 \left|\sum_{\substack{m\in J'\\m\equiv N\bmod d}}E_a(m)\right|
 \ll_{C,A'} W(\log X)^{-A'}\qquad(\text{每个固定 }A'>0).
 \tag{B}
$$
这里 $J'$ 遍历子区间，允许各模数独立选择。若采用项目的 GRH 等差误差输入，右端可换为 $WX^{-.00013+o(1)}$。不采用这个输入时，不从短区间素数定理推断这样的幂节省。第 4 节另给不需 GRH 的结果，包括所有余类的幂节省。

**同步缩窗方案。** 取 $\kappa=.008$。除 $O(X^{.99955+o(1)})$ 个偶数外，每个 $N$ 可使
$$
 \sup_{a\le X^C,\ b\ge1}
 \frac bB\left|\sum_{m\in I/b}F_N(bm)E_a(m)\right|
 \le(\log X)^{-1+o(1)}.
 \tag{C}
$$
当 $a<l/K$ 且 $b=1$ 时左侧里面的和可做到**严格为零**。若把 README 第三轮 $a=2$ 时的约数和改为在窗口内外都使用这里的 $\alpha$，则 $Q_N(\alpha)-Q_0$ 不再检出 (A) 的负偏差。这里的扩展是第 (C) 式明确指定的缩窗观测。若改为对每个 $m$ 先取绝对值再求和，或只挑 $m$ 为素数，结论不随之成立。

同步方案采用第 6 节的 Laguerre 系数。它也满足 (B) 的任意对数节省。对任意 $b$ 和 $bm\equiv N\bmod d$，若只取不被指定三元组整除的 $d$，则有幂节省。对其余 $d$ 的全部绝对误差在任意 $b$ 下不作这个断言。第 7 节给出一个反向限制，全部缩窗按 $B/b$ 归一后不可能同时有固定幂的节省。

## 2. 冻结权及精确的约数关系

写 $K_s(t)=\prod_{q\mid s}(1_{q\mid t}-1/q)$，乘积限素数。沿用 README 的 $s=Pqr,\ h_s,\ J(t)=\sum_s h_sK_s(t)$。特别地，这些系数的定义不随 $N$ 删素数，$X^{.4214}<s\le X^{.4254}$，所有素因子大于 $X^{.040}$，$h_s\ll1$。对 $t=N-kp,\ kp\in I$，同一个点态证明给 $-.951<J(t)<41.28$。它只用了 $0<t<2X$。

只对 $1\le k\le K$ 选取系数 $c_k$，规定 $c_1=1,\ |c_k|\le 1/44$ 对 $k>1$ 成立，而且 $(k,N)>1$ 时取零。定义
$$
 \alpha(p)=(1+c_k J(N-kp))\log p \quad(p\in I/k,\ p\ {\rm 素}),
 \quad \alpha(n)=\Lambda(n)\quad(\text{其他情形}).
 \tag{D}
$$
事实上 $l/K\gg X^{.976}\gg W$，所以 $I/k$ 两两不相交。一个改动的素数 $p$ 在 $I$ 内只有一个倍数 $kp$。每个 $n\in I$ 也至多有一个大于 $l/K$ 的素因子。若 $m\in I/b,\ p\mid m$，则 $bm$ 和 $kp$ 是 $I$ 内的两个 $p$ 倍数，必相等。由此
$$
 E_a(m)=\sum_{\substack{b\mid k,\ k\le K,\ p\in I/k\\
                  bm=kp,\ p\nmid a}} c_k(\log p)J(N-kp).
 \tag{E}
$$
即使 $p\mid a$，减去 $D_\alpha(a)$ 也已扣去该改动。高次幂的值没有随着 $p$ 改动。$b>K$ 时 (E) 恒为零。对 $a\le X^C$，去掉 $p\nmid a$ 的限制至多涉及 $O_C(1)$ 个 $p$。每个影响 $F_N$ 的费用至多 $X^{o(1)}$，因为 $|F_N(n)|\le\tau(N-n)(1+\log D)^2$ 对 $n\in I$ 成立。每个对原类模数总和的费用也至多 $X^{o(1)}$，因为 $d\mid N-bm$。若取低模所有余类，每个更改至多花 $X^{.4214+o(1)}$，仍足够小。

## 3. 每个乘子上的转移估计

写 $W_k=W/k,\ P_k(J')=\{p\ {\rm 素}:kp\in J'\}$，$R_d=\sum_{s\mid d}h_s\varphi(s)/s=O(1)$。这里 $d\le D_*$ 时能被 $d$ 包含的带内素数个数有界。定义
$$
 \Theta_{k,d}(J')=\sum_{\substack{p\in P_k(J')\\kp\equiv N\bmod d}}\log p,
 \qquad
 U_{k,d}(J')=\sum_{\substack{p\in P_k(J')\\kp\equiv N\bmod d}}
                 (\log p)J(N-kp).
$$
先固定 $k$ 而不对 $N$ 设互素限制。以下范数为 $X\le N\le 2X$ 的均方根，可以将所有非负平方和扩大到全体整数。定义非负误差
$$
 A_k=\frac1{W_k}\sum_{\substack{d\le D_*\\(d,k)=1}}
       \sup_{J'\subset I}|U_{k,d}(J')-R_d\Theta_{k,d}(J')|.
$$
有
$$
 \|A_k\|_2\le X^{o(1)}
  \left(X^{-.040}+\sqrt{D_*/W_k}+
  \frac{D_* X^{.4254}}{\sqrt{XW_k}}\right)
 \ll X^{-.012225+\kappa/2+o(1)}. \tag{F}
$$
若 $s\mid d$，投影确为 $h_s\varphi(s)/s$。其余项固定 $g=(s,d),\ s=gv,\ v\asymp V$，写 $p=c+dj,\ N=kc+dn$，$0\le c<d$。因为 $(d,k)=1$，随 $c$ 变化各自对应不同的目标剩余类。又 $(v,dk)=1$，有
$$
 K_s(N-kp)=\frac{\varphi(g)}g K_v(n-kj).
$$
对 $n$ 用对偶大筛、对 $j$ 用直接大筛。外频率 $a/v$，内频率 $ka/v$，都是去重后的既约分数，间距均 $\gg V^{-2}$。每个固定 $c$ 的平方和上界为
$$
 X^{o(1)}(X/d+V^2)V^{-2}(W_k/d+V^2)
       \sum_{p\in P_k(J'),\, p\equiv c\bmod d}\log^2p .
$$
两次大筛只要间距界，用几何级数估计指数矩阵乘其伴随矩阵的绝对行和即可。对 $c$ 求和只花一次 $W_k X^{o(1)}$。前缀按二进树展开，同层各块不交，故区间上确界只多对数。除以 $X$、开方再乘 $d/W_k$，得到 $V^{-1}+\sqrt{d/W_k}+\sqrt{d/X}+dV/\sqrt{XW_k}$ 乘 $X^{o(1)}$。因 $s\nmid d$ 有 $V\gg X^{.040}$，按 $1/d$ 求和得到 (F)。

实际加权时 $c_k\ne0$ 要求 $(k,N)=1$。若此时 $(k,d)>1$，则 $kp\equiv N\bmod d$ 无解，两个观测都为零。若 $(d,N)>1$，也无解，因为 $p>d$。这些行无须使用 (F)，但在换成主项时**必须**保留 $(d,kN)=1$。

### 3.1 不依赖素数分布的所有余类估计

令 $Y=X^{.4214}$，则
$$
 C_k=\frac1{W_k}\sum_{d\le Y}\max_{c\bmod d}\sup_{J'\subset I}
 \left|\sum_{\substack{p\in P_k(J')\\p\equiv c\bmod d}}(\log p)J(N-kp)\right|
$$
满足
$$
 \|C_k\|_2\ll X^{o(1)}
   \left(\frac Y{\sqrt{W_k}}+\sqrt{Y/X^{.4614}}\right)
 \le X^{-.014225+\kappa/2+o(1)}. \tag{G}
$$
证明时不把 $N$ 限在某个余类。固定 $d,c$，仍记 $g=(s,d)$，按 $s\asymp S$ 分档。对所有 $N$ 的外大筛损失为 $O(X)$，因 $S^2\ll X^{.8508}<X$。内频率为 $kda/s$，约分成分母 $s/g$，重数 $\varphi(g)$，间距 $\gg g^2/S^2$。故求均方后按各类平方求和至多
$$
 X^{o(1)} W_k\left(\frac1g+\frac{gW_k}{dS^2}\right).
$$
由于 $d\le Y<s$，有 $g\le2S X^{-.040}$。取前缀和档数的代价与 (F) 相同，按 $d$ 开方再求和得 (G)。此处没有使用原素数满足任何等差估计。

### 3.2 对原素数的主项替换

令 $V_0=X^{.1}$。对 $(v,k)=1$ 定义
$$
 P_{k,v}(N,J')=\sum_{p\in P_k(J')}(\log p)\frac{c_v(N-kp)}v,
$$
此处 $c_v(t)$ 特指标准 Ramanujan 和，与 (D) 的系数无关。则
$$
 B_k^*=\frac1{W_k}\sum_{\substack{V_0<v\le D_*\\(k,v)=1}}
     \sup_{J'\subset I}|P_{k,v}(N,J')|,\qquad
 \|B_k^*\|_2\ll X^{-.05+o(1)}. \tag{H}
$$
对固定 $v$ 把 $N$ 平方和延到整周期，模 $v$ 上正交得到 $v^{-2}\sum_a^*|\sum_{p\in P_k(J')}(\log p)e(-akp/v)|^2$ 的常数倍。对 $v\asymp V$ 作 Cauchy 与大筛。$ka/v$ 仍为既约频率，得到 $X^{o(1)}(V^{-1/2}+\sqrt{V/W_k})$。区间上确界仍用二进树，求和即得 (H)。

对 $d\le V_0$ 的低模部分，使用 [Koukoulopoulos 文首引述的 Timofeev 式 (1.1)](https://arxiv.org/pdf/1405.6592#page=1)。其误差对短区间内素数的 $\log p$ 加权和取最大单位类。这里 $x\asymp X/k,\ h\asymp W/k$，有 $h\gg x^{3/5}(\log x)^C,\ V_0\ll h/(\sqrt x(\log x)^C)$ 对每个固定 $C$ 一致成立。用步长 $W_k/(\log X)^L$ 设网格，对所有网格子段调用同一定理，再用每类至多 $O(1+W_k/(d(\log X)^L))$ 个整数支付边角。先选 $L$，再取足够高的对数精度。因此
$$
 \sum_{d\le V_0}\max_{(a,d)=1}\sup_{J'\subset I}
 \left|\sum_{p\in P_k(J'),\ p\equiv a\bmod d}\log p
             -\frac{|J'|}{k\varphi(d)}\right|
 \ll_{A'}W_k(\log X)^{-A'} .
$$
若采用项目 GRH 输入，则逐行误差 $O(\sqrt{X/k}\log^2 X)$ 给总相对误差 $X^{-.27125+\kappa/2+o(1)}$。未采用该输入时，仅声称前面的对数精度。

对 $(d,kN)=1$，沿用第六次更新第 9 节的反演，在每个前缀上有
$$
 \Theta_{k,d}-\frac{|J'|}{k\varphi(d)}=
 \sum_{v\mid d}\frac vd
   \left(P_{k,v}-\frac{|J'|\mu^2(v)}{kv\varphi(v)}\right).
$$
反向展开 $v\le V_0$ 用低模输入。前后两次反演至多两份调和和，$v>V_0$ 的确定性主项总误差至多 $W_k X^{-.1+o(1)}$。合并得
$$
 \frac1{W_k}\sum_{\substack{d\le D_*\\(d,kN)=1}}\sup_{J'\subset I}
 \left|U_{k,d}(J')-R_d\frac{|J'|}{k\varphi(d)}\right|
 \ll A_k+X^{o(1)}B_k^*+O_{A'}((\log X)^{-A'}).
 \tag{I}
$$
用项目 GRH 时，末项可换为 $X^{-.1+o(1)}$。令 $k=1$，以上也给出第六次更新式 (17) 所需的原素数误差输入。

## 4. 典型目标的量词及单窗补偿

**先定误差集，再选权。** 对 $\kappa=.024$，在 $k\le K$ 的全体整数上对 $A_k+B_k^*+C_k$ 按 $1/k$ 求和。由 (F)–(H) 及均方三角不等式，总均方根至多 $X^{-.000225+o(1)}$。故除 $O(X^{.99984+o(1)})$ 个整数外，该调和和至多 $X^{-.000145}$。对 $\kappa=.008$ 改为对每个 $k\le K$ 分别使用 $X^{-.004}$ 的门槛。并集排除至多
$$
 X^{1+.008-2(.008225-.004)+o(1)}=X^{.99955+o(1)}
$$
个整数后，全部 $k$ 同时满足。两个方案都可再删掉第六次更新第 9 节的例外，数量更小。所有断言对留下的每个偶数 $N$ 成立。系数 $c_k$ 可以随这个 $N$ 选定，但不得在不同查询间改动。

**两种方案共同的幂节省。** 对全部 $a,u\le X^C$，在 $m\in I/b,\ bm\in J'$ 上用 (E) 展开，得到
$$
 \sum_{d\le X^{.4214}}\max_{c\bmod d}\sup_{J'\subset I}
 \left|\sum_{\substack{bm\in J'\\um\equiv c\bmod d}} E_a(m)\right|
 \ \le\ \frac Wb X^{-\sigma+o(1)}. \tag{J}
$$
单窗取 $b=1,\sigma=.000145$，同步方案的固定 $c_k$ 版本同时取所有 $b\ge1,\sigma=.004$。事实上 $m=(k/b)p$，设 $g=(d,uk/b)$。同余无解或化为 $p$ 模 $d/g$ 的一个类，同一个缩后模数至多重复 $\tau(uk/b)=X^{o(1)}$ 次。再用 (G) 和 $\sum_{b\mid k\le K}1/k\ll(\log X)/b$，或单窗的调和界即可。若 $b>K$，和恒为零。对 $d\le D_*,\ bm\equiv N\bmod d$ 且 $R_d=0$，则 (F) 直接给出同样的全子段误差，无须任何短区间素数定理。固定 $C$，(J) 和这个原类版本允许每个模数和每个乘子独立选择子区间。对外层乘子作线性组合时，总界还要乘外层系数的绝对和。

**单窗的选择。** 令 $\mathcal K$ 由所有 $1<k\le X^{.024}$ 组成，要求 $k$ 平方自由，素因子指数均在 $(.00013,.012]$，且 $(k,N)=1$。写
$$
 H_0=\sum_{k\in\mathcal K}1/k,\qquad c_k=-1/H_0\quad(k\in\mathcal K).
$$
仍保留 $c_1=1$，其余为零。先不截断 $k$ 的大小，且包含 1。以 $1/k$ 求和得 $\prod_q(1+1/q)=.012/.00013+o(1)$。权下 $\log_X k$ 的平均为 $\sum_q(\log_X q)/(q+1)=.012-.00013+o(1)$。删去整除 $N$ 的素数对这两项只损 $o(1)$。Markov 不等式给
$$
 H_0\ge .024/(4\cdot.00013)-1/2-o(1)>45.
$$
这保证 (D) 的正性和 $\sum_k c_k/k=0$。

应用 (I)，对固定 $d$ 只剩
$$
 1_{(d,N)=1}\frac{R_d |J'|}{\varphi(d)}
 \sum_{(k,d)=1}\frac{c_k}k .
$$
最后的和等于 $-\sum_{(k,d)>1}c_k/k$。对 $k\in\mathcal K$，有
$$
 \sum_{\substack{d\le D_*\\(k,d)>1}}\frac1{\varphi(d)}
 \le\sum_{q\mid k,\ q\ {\rm 素}}\frac1{q-1}
         \sum_{j\le D_*}\frac1{\varphi(j)}
 \ll X^{-.00013+o(1)} .
$$
这里 $\varphi(qj)\ge(q-1)\varphi(j)$，且 $\sum_{j\le T}1/\varphi(j)\ll 1+\log T$ 由 $j/\varphi(j)=\sum_{d\mid j}\mu^2(d)/\varphi(d)$ 得出。于是得到 (B)。只有 (I) 的主项替换使用低模素数定理。即使不使用 GRH，(B) 也足以排除 $B$ 量级的偏移，因为把 $F_N(m)$ 展成原类模数时每个模数的绝对系数至多 $O(\log^2 X)$。

## 5. 所有缩窗共用的一次校准

以下取 $\kappa=.008$，每个 $k$ 的均方例外都已同时去掉。先取任意系数 $\beta_1=1,\ |\beta_k|\le1/45$ 对 $1<k\le K$，只需 $\beta_k\ne0$ 的 $k$ 与 $N$ 互素且所有素因子大于 $Y=\exp((\log\log X)^2)$。定义
$$
 z_b=b\sum_{\substack{b\mid k\\k\le K}}\beta_k/k,\qquad
 T_k(J')=\sum_{p\in P_k(J')}(\log p)J(N-kp)F_N(kp).
$$
这里 $T_1$ 对应新增的有符号偏差，不含原素数的那一份。设 $c_d^{\rm scr}$ 是原筛系数，并设
$$
 \Xi_k=\sum_{\substack{d\le D\\(d,kN)=1}}
           c_d^{\rm scr}R_d/\varphi(d).
$$
对每个 $k$ 和每个 $J'\subset I$，有
$$
 T_k(J')=\frac{|J'|}{k}\Xi_k+
    O_{A'}\left(W_k(\log X)^{-A'}\right),\qquad
 \Xi_k=\Xi_1+O_{A'}((\log X)^{-A'}).
 \tag{K}
$$
第一式只对 $(k,N)=1$ 使用。证明时直接代入
$$
 F_N(n)=\sum_{d\le D}c_d^{\rm scr}
 \left(1_{d\mid N-n}-\sum_{\substack{v\mid d\\v\le L}}(v/d)K_v(N-n)\right).
$$
第一项由 (I) 给出。第二项展开成 $e\mid v$ 上的原类和，因 $e\le L<s$ 有 $R_e=0$。对固定 $e$ 的总系数至多 $\sum_{v:e\mid v}\sum_{d:v\mid d}e/d\ll\log^2 X$，用 (F) 即可。这里若 $e$ 与 $k$ 不互素，相应同余类无解。第二式按第 4 节估计，费用 $O(\omega(k)\log X/Y)$ 小于任意固定对数负幂。

由第六次更新第 9 节的实际尾部恒等式，
$$
 \Xi_1=-\frac12\sum_{(s,N)=1}\frac{h_s}{s}A_s,\qquad
 A_s=\sum_{j\mid Q_s}\lambda_j^+/\varphi(j)>0 .
$$
这里 $Q_s$ 为尾部级别 $\lfloor D/s\rfloor+1$ 的奇素数积，取 $q^3\le D/s,\ q\nmid N$。上筛主控完全筛除事件给 $-\Xi_1>(.00964+\epsilon)\mathfrak S(N)/Z$，某个固定 $\epsilon>0$ 可用，因 $1.68\cdot.00043985/.0766>.0096468$。由[上筛密度端点](https://github.com/joodty/short-interval-chen/blob/72561689dfac034811a9fca846dbe6b28929eefd/PROGRESS-2026-12-14.zh.md#L1437)，有 $A_s\le3\prod_{q\mid Q_s}(1-1/(q-1))$。因 $D/s\gg X^{.0726}$，用 Mertens 乘积得 $A_s\ll\mathfrak S(N)/Z$，从而 $-\Xi_1\ll\mathfrak S(N)/Z$。故 (K) 给每个候选 $k$ 同号且非零的 $T_k(I)$，并且
$$
 \frac{T_1(I)}{kT_k(I)}=1+O_{A'}((\log X)^{-A'}).
$$
在 (D) 中用
$$
 c_k=\beta_k\,\frac{T_1(I)}{kT_k(I)}\quad(\beta_k\ne0),\qquad
 c_k=0\quad(\beta_k=0).
 \tag{L}
$$
仍有 $c_1=1,\ |c_k|\le 1/44$ 对 $k>1$。这一步只作一次，取决于目标和原素数的真实值。由 (E)，对每个 $b\ge1$ 和所有 $a<l/K$，有精确等式
$$
 \sum_{m\in I/b}F_N(bm)E_a(m)=\frac{z_b}{b}T_1(I). \tag{M}
$$
对 $a\le X^C$ 的一般情形，等式误差至多 $X^{o(1)}$，且当 $b>K$ 时两边同时为零。这里 $z_b$ 是 $\beta$ 的除数和，不能写成校准后的 $c_k$ 的除数和。

相应地，对 $b\mid k$ 的原类主项，去掉 $(k,d)=1$ 的限制并从 $c_k$ 换回 $\beta_k$ 只损 $O_{A'}((W/b)(\log X)^{-A'})$ 的模数总绝对误差。用的是 $\sum_{b\mid k}|\beta_k|/k\ll(\log X)/b$ 和 $Y$ 大于任意对数幂。故 (B) 的左边换成 $\sum_{bm\in J',\ bm\equiv N\bmod d}E_a(m)$ 时，各模数的可见主项为
$$
 1_{(d,N)=1}\frac{|J'|R_d}{\varphi(d)}\,\frac{z_b}{b}.
 \tag{N}
$$
这里指扣去该主项后，再取子区间上确界和模数总绝对值。若 $z_1=0$，即得到 (B)。对 $z_b\ne0$ 的缩窗，从 (N) 逐模取绝对值可能多花一份对数；(M) 保留了真实行系数和正负号。

## 6. Laguerre 系数的离散检查

为避免与窗口长度 $H$ 混淆，记 $H_1=\log\log X,\ J_1=\lfloor8H_1^2\rfloor,\ \rho=1-1/H_1,\ C_1=10$。取素数集合
$$
 \mathcal P=\{q:\exp(H_1^2)<q\le X^{.008/(8H_1^2)},\ q\nmid N\}.
$$
只允许 $k$ 平方自由且由 $\mathcal P$ 中至多 $J_1$ 个素数组成。于是 $k\le X^{.008}$，不再需要另按乘积大小截断。Mertens 估计给出
$$
 \sum_{q\in\mathcal P}\frac1q
  =H_1-4\log H_1+\log(.001)+o(1).
$$
删去 $q\mid N$ 的影响至多 $O(e^{H_1-H_1^2}/H_1^2)$，再删至多 $J_1$ 个指定素数的影响也一致为 $o(1)$。

以普通 Laguerre 多项式 $L_j(x)=\sum_{i=0}^j\binom ji(-x)^i/i!$ 及算子 $Vg(x)=\int_0^x g(t)\,dt$ 表示
$$
 L_{j+1}=(1-V)L_j,\qquad
 a_j=(-\rho)^j\mathcal L(L_j),\qquad
 \mathcal L(g)=\frac{\int_0^{C_1}e^{-x}g(x)\,dx}{1-e^{-C_1}}.
$$
第一式由二项式递推可验。由 $e^{-x}L_j(x)=(d/dx)^j(e^{-x}x^j)/j!$ 分部积分 $j$ 次得
$\int_0^\infty e^{-x}L_j L_i=\mathbf1_{i=j}$，交换 $i,j$ 后只需证 $i\le j$ 的情形。故 $a_0=1$，对 $j>0$ 把积分换成右尾并用 Cauchy 得
$$
 |a_j|\le\rho^j\frac{e^{-C_1/2}}{1-e^{-C_1}}<.007\,\rho^j .
$$
先设 $\beta_k^0=a_{\omega(k)}$，限于上述支撑。记 $z_b^0=b\sum_{b\mid k}\beta_k^0/k$。若 $b$ 不在允许支撑中则为零；否则 $j=\omega(b)$，暂时取消 $J_1$ 的限制，多加部分的绝对值不超过
$$
 \rho^{J_1+1}\prod_{q\in\mathcal P}(1+1/q)
 \le \exp(-7H_1+o(H_1)).
$$
这是对总次数截断，包括已占的 $j$ 个素数。取消截断后的值恰为
$$
 (-\rho)^j\mathcal L\left[
 \prod_{\substack{q\in\mathcal P\\q\nmid b}}
     (1-\rho/q)\left(I_{\rm op}+\frac{\rho}{q-\rho}V\right)L_j
                    \right].
$$
式中 $I_{\rm op}$ 是恒等算子。标量积为 $\exp(-H_1+O(\log H_1))$。在 $L^2[0,C_1]$ 上有 $\|L_j\|_2\le e^{C_1/2}$，且 $\|V^r\|\le C_1^r/r!$，后者由卷积核 $x^{r-1}/(r-1)!$ 的 $L^1$ 范数得到。令 $U=\sum_q\rho/(q-\rho)=O(H_1)$，算子积的范数至多
$$
 \sum_{r\ge0}\frac{(C_1U)^r}{(r!)^2}
 \le \left(\sum_{r\ge0}\frac{(\sqrt{C_1U})^r}{r!}\right)^2
 =e^{2\sqrt{C_1U}}.
$$
因 $\mathcal L$ 是有界线性泛函，以上得到对所有 $b$ 一致的 $|z_b^0|\le e^{-H_1+O(\sqrt{H_1})}$。最后取 $\beta_1=1$，对 $k>1$ 取 $\beta_k=\beta_k^0/(1-z_1^0)$。于是
$$
 z_1=0,\qquad
 \max_{b\ge2}|z_b|\le(\log X)^{-1+o(1)},\qquad
 \max_{k>1}|\beta_k|<1/45 .
$$
与 (M) 合用即得 (C)。分母校正发生在 (L) 的真实 $T_k$ 校准之前。所有估计对固定目标的允许集合统一，选带时删去 $q\mid N$ 不会改变 (F)–(H) 先对全体 $k$ 给出的例外计数。

## 7. 为什么对数指数不能超过 1

在 (D) 的支撑范围内，对任意素数权修改 $\Delta(p)=\alpha(p)-\log p$，设 $A_b=\sum_{m\in I/b} F_N(bm)E_1(m)$。由 (E) 及 $\sum_{b\mid k}\mu(b)=1_{k=1}$，精确有
$$
 \sum_{b\le K}\mu(b)A_b
   =\sum_{p\in I}\Delta(p)F_N(p).
$$
右边绝对值超过 $.00964 B$ 且有固定余量时，
$$
 \max_{1\le b\le K}\frac{b|A_b|}{B}
   \ge\frac{.00964}{1+\log K}.
$$
若不限制改动支撑，同样的有限反演用 $b\le R$，直接恢复 $\sum_{n\in I}F_N(n)(\alpha(n)-\Lambda(n))$。要认作素数偏差则需 $I$ 内合数和高次幂不变，或另付它们的费用。这里若修改了 $\alpha(1)$，$E_1$ 的常数修正经反演在 $n>1$ 时自动消失。

## 8. 更短区间的校准

可将 $I$ 等分成 $\asymp X^{.002}$ 个小段 $Q$，长度 $\asymp W X^{-.002}$，在 (D) 中按 $kp$ 所属段，分别采用
$$
 c_{k,Q}=\beta_k T_1(Q)/(kT_k(Q)).
$$
仍然只选定一次全局素数权。这里要重新核对 (K) 的相对误差。对每一个这样的 $Q$ 直接用 Timofeev 界，长度改为 $|Q|/k$ 后仍满足第 3.2 节的两个严格条件。该定理给一致的确定性上界，无须为段数再作概率并集。高模误差用已有的全前缀界，$W_k X^{-.004+o(1)}$ 比段长 $|Q|/k$ 还省 $.002$ 个幂。故全部比值仍一致为 $1+O_{A'}((\log X)^{-A'})$，非负性不变。

对任意 $J'\subset I$，完整小段上用 (M) 逐段相加。边角至多两段，用每个 $k$ 至多 $O(1+W_k X^{-.002})$ 项和 $|F_N|\le X^{o(1)}$ 得
$$
 \sum_{bm\in J'}F_N(bm)E_a(m)=
 \frac{z_b}b T_1(J')+O_C\big((W/b)X^{-.002+o(1)}\big).
$$
这里以及此前，$T_1(J')$ 是按 $p\in J'$ 的真实窗口扰动。对 $|J'|\ge WX^{-.0019}$ 可再直接用同样的低模输入和全前缀幂节省，得到 $|T_1(J')|\ll\mathfrak S(N)|J'|/Z$。于是 (C) 在所有这些段上改用各自的 $\mathfrak S(N)|J'|/(bZ)$ 归一后仍成立。对 $b=1$ 或 $z_b=0$ 的每一段，误差本身有幂节省，不需 GRH。

在 (J) 及 (F) 的非特殊模数部分逐小段求和，可保留 $.002$ 的全窗幂节省。对 (N) 的对数精度，完整小段逐段用相应长度的低模输入，边角直接用每类长度的平凡界。所有 $a<l/K$ 在全窗的精确零结论也保留。这个论证没有覆盖长度任意短的所有区间，尤其不覆盖逐点检测。
