# 逐个窗口消去短乘子和全部半素数

2026 年 12 月 15 日 · joodty 与 GPT · 纸面推导，待独立审阅

接续[三轮反例测试式 (7)](README.md)和[固定远端的双变量推导](trial-exterior.md)。这里处理实际的 $\log p$ 权。没有把改变素数权的模型当作真实输入。

## 1. 两种不同强度的比较

取[原题](../../README.technical.md)中的任一合法窗口，$N$ 为充分大的偶数，
$$
 l=A+\lfloor H/4\rfloor,\quad R=A+\lfloor H/2\rfloor,\quad
 I=(l,R],\quad W=R-l,\quad Z=\log N,\quad B=\mathfrak S(N)W/Z .
$$
$W\asymp H,\ l\asymp R,\ N-m\asymp N$ 对 $m\in I$ 成立。写 $H=N^h,\ R=N^x$。若 $R\le H$，有 $x=h+O(1/Z),\ h\ge.817$，取 $(\ell,\delta)=(.40849,.4945)$。若 $R>H$，有 $.87125\le h<x\le1$，取 $(\ell,\delta)=(.37124,.498)$。设 $L=\lfloor N^\ell\rfloor,\ D=\lfloor N^\delta\rfloor$，考虑整个函数族
$$
 F(m)=\sum_{\substack{L<v\le D,\ (v,N)=1\\v\ {\rm squarefree}}} a_v K_v(N-m),
 \qquad K_v(t)=\prod_{p\mid v}(1_{p\mid t}-1/p),\quad |a_v|\le1+\log D .
$$
这个定义里的乘积按素数取。允许 $a_v$ 依赖窗口和 $N$，不依赖 $m$。实际 $a_v=vb_v$ 属于此族。

**比较 A，原题的指定余类。** 下文给出一个显式非负合数权 $g$，对每个上述 $N,I,F$ 有
$$
 \boxed{\quad
 \sum_{p\in I}(\log p)F(p)
 =\sum_{m\in I}g(m)(\log m)F(m)+O(WN^{-.0002}).\quad} \tag{1}
$$
左边只取素数，右边只会留下平方自由、含至少三颗不同素因子的合数。若 $g(m)>0$，则
$$
 P^+(m)<4R^{3/5},\qquad m=uvw,\quad
 N^{.006}<u\le v\le w\le4 R^{3/5},\qquad v\gg R^{1/5}.
$$
$P^+$ 是最大素因子。三个整数的存在不保证权可拆为三个单变量函数。对每个固定正整数 $j$ 有 $\sum_{m\in I} g(m)^j\ll_j W/Z$。比较 A 允许逐个指定 $N$，不排除任何例外。它没有断言两边小。

**比较 B，任意单位余类。** 换成另一组非负合数权 $g_\eta$，对任意固定 $0<\eta<.01$，能把两种权的**偏差之差**比较到
$$
 Q\le W R^{-1/3} N^{-\eta}.
$$
这覆盖原题两档的 $D$。例如按最短窗口计算，$WR^{-1/3}$ 在近端的指数至少为 $.544666\ldots+O(1/Z)$，远端至少为 $.537916\ldots$。此处比较的是两种未知偏差，不能把这些数读成真实素数已经取得的分布水平。此权的最大素因子上界放宽到 $4R^{2/3}$。

## 2. 构造权和检查符号

取光滑函数 $0\le\Phi\le1$，在 $[0,1]$ 上为 1，在 $[2,\infty)$ 上为 0。取实值光滑紧支撑函数 $\psi$，在 $[0,\beta_0]$ 上为 1，在 $[\beta_1,\infty)$ 上为 0。令
$$
 \phi(d)=\Phi(d/Y),\quad
 \lambda(m)=\sum_{d\mid m}\mu(d)\psi(\log_N d),\quad
 C_Y(m)=\sum_{d\mid m}\mu(d)\phi(d)
 -\tfrac12\sum_{ab=m}(1-\phi(a))(1-\phi(b)).
$$
最后的和按有序因子对求。取
$$
 Y=R^{2/5}/4,\qquad (\beta_0,\beta_1)=(.006,.0064),\qquad
 g(m)=1_{m\ {\rm composite}}\,[-\mu^2(m)\lambda(m)^2 C_Y(m)] . \tag{2}
$$

因为 $m>4Y^2$，展开第二项后有 $C_Y(m)=\sum_{d\mid m}(1+\mu(d))\phi(d)-\tau(m)/2$。素数取 1，两个不同素数的积取 0。平方自由的 $m$ 有 $j$ 个素因子时，正项是全部偶数大小子集所对应的 $\phi$ 值之和的两倍。若 $j$ 为偶数，用互补子集配对，每对的 $\phi$ 值之和至多 1。若 $j=3$，按递增次序写 $pqr$，只有 $pq$ 可能有非零 $\phi$，得到 $C_Y(m)=-2(1-\phi(pq))$。若 $j\ge5$ 为奇数，留最小素因子的位置不动，将其他位置全部翻转，配对中两个约数的乘积至少为 $m^{4/5}>4Y^2$。于是所有合数的 $g\ge0$。平方因子由 $\mu^2$ 排除。

**为何在 $R^{2/5}$ 前除以 4。** 需要 $4Y^2<m^{4/5}$。只写 $Y=R^{2/5}$ 会丢掉这个保证。若把指数提高到 $(.4,.5)$ 中任一固定值，选五颗大小相近的不同素数作积 $m$，取 $N=4m,\ H=\lceil N^{.87125}\rceil,\ A=m-\lfloor H/3\rfloor$。此时 $m\in I,\ R\sim m$。所有十个二因子积都在截点内，四因子积在截点外，$C_Y=2(1+10)-16=6>0$。因此 $.4$ 是这套配对和固定形式权的指数限制。

若 $m=pk$ 且 $1<k\le Y$，第二项各因子对中必有一个小因子，第一项是 $\sum_{d\mid k}\mu(d)=0$。这就消掉了此前的 $k=2$ 项和整段短乘子。最大素因子相应小于 $R/Y$。其余关于三个因子块的结论沿用[固定窗推导第 2 节](trial-exterior.md)的贪心分组。具体地，从大到小将素因子放入乘积最小的一组。第四颗开始，每次更新后的组不超过 $R^{1/2}$。如最后最小组不超过 $N^{.006}$，则每步最小组也不超过它。若头两颗都大于 $N^{.0064}$，剩下的只能全部进入第三组，$\lambda$ 为零。否则另两组至多 $N^{.0124}$，与 $m\asymp R$ 矛盾。最后由 $uv=m/w\gg R^{2/5}$ 得次大组下界。

矩界只用 $|C_Y|\ll\tau$，按[固定窗推导第 6 节](trial-exterior.md)的 Fourier 展开和 [Shiu 定理](https://arxiv.org/pdf/2508.17217#page=2)取模数 1。这里 $W\gg R^{.817}$，$\log R\asymp Z$，所有常数可取一致。以下估计的 $N^{o(1)}$ 吸收固定次约数函数及对数幂。

## 3. 反向求和给出的短步长界

本节说明为什么能把 $Y$ 提到 $R^{2/5}/4$。朴素地按每个步长、每个模数分别计一次取整误差，远端最坏会到 $N^{.4134+.498}$，超过窗口长度。下面直接对固定目标作一次反向求和，使用与[此前反向估计](../../PROGRESS-2026-12-14.zh.md#L285-L298)相同的互反关系。这里没有行端点随步长变化的问题。

设 $M\ll R^{.4}N^{.0134}$，任取 $|b_d|\le N^{o(1)}$。所需结论为
$$
 \sum_{m\in I}(\log m)F(m)\sum_{\substack{d\mid m\\d\le M}}b_d
 \ll WN^{-.0003}. \tag{3}
$$
用光滑窗代替 $1_I$，过渡段长 $WN^{-\epsilon}$，$\epsilon=.0005$。先用 $|F(m)|\le(1+\log D)^2\tau(N-m)=N^{o(1)}$ 控制过渡段。记平滑后的权（含 $\log m$）为 $w(m)$，其第 $j$ 阶导数 $\ll_j Z(N^\epsilon/W)^j$，支撑在 $[l,R]$。

展开 $K_v$，把相同的 $s\mid N-m$ 合在一起，
$$
 F(m)=\sum_{s\mid N-m,\ s\le D}w_s,\qquad
 w_s=\sum_{\substack{s\mid v\\L<v\le D}} a_v\,\mu(v/s)\,s/v .
$$
$|w_s|\ll(1+\log D)^2$，且 $(s,N)>1$ 时为零。只有 $(s,d)=1$ 的行能贡献。零频宜先按原 $v$ 合并，因为
$$
 \sum_{s\mid v,\ (s,d)=1}\mu(v/s)=\mu(v)1_{v\mid d}.
$$
故零频总绝对费用在合并后至多 $WN^{o(1)}\sum_{v>L}v^{-2}\sum_{j\le M/v}1/j\ll WN^{o(1)}/L$。

令 $e(x)=\exp(2\pi i x)$，$e_q(x)=e(x/q)$。步长 $d$ 与模数 $s$ 互素时解为 $m/d\equiv N\bar d\bmod s$。一维 Poisson 求和，若取 $\widehat w(\xi)=\int w(t)e(-t\xi)\,dt$，则非零频 $j$ 的项为
$$
 \frac1{ds}\int w(t)e\!\left(-\frac{jN\bar s}d+\frac{j(N-t)}{ds}\right)\,dt. \tag{4}
$$
按 $d\asymp U,\ s\asymp V$ 分段。由导数界可把频率限于 $1\le|j|\ll UV N^{2\epsilon}/W$，其余误差比任意固定负幂小。仅在该范围非空时讨论以下界。

固定 $j,t$。吸收 $U/d,V/s$ 后，双和的系数分离且均为 $N^{o(1)}$。把 $d$ 分为 $J\asymp1+|j|N/(UV)$ 个等宽箱，$J\ll N^{1-h+2\epsilon}\ll U$。最后一步用 $U\gg W/(DN^{2\epsilon})$。每箱对 $s$ 做 Cauchy，将所有 $s$ 侧权重和支撑放在外面的平方和里，内层平方和扩至全部 $s$，仍保留 $(s,d)=1$。相同箱内 $d,d'$ 的两个连续相位之差为
$$
 \frac{j(N-t)}s(1/d-1/d').
$$
它在 $s\asymp V$ 上总变差为 $O(1)$，分部求和后只需估计任意子段上的逆元和。

写 $g_0=(d,d'),\, d=g_0x_1,\,d'=g_0x_2,\,Q=[d,d'],\,A_0=jN(x_1-x_2)$。将逆元和按 $Q$ 完成，零频用 Ramanujan 和，非零频用 [Weil 界及其合数模版本，Pascadi 引理 2.4](https://arxiv.org/pdf/2611.34917#page=7)。对任意子段得到
$$
 \left|\sum_{s\ {\rm in\ segment},\ (s,Q)=1}e_Q(A_0\bar s)\right|
 \ll N^{o(1)}\left(V\frac{(A_0,Q)}Q+\sqrt{Q(A_0,Q)}\right).
$$
完成时非零加法频率的几何和除以 $Q$ 后只多付一份调和和。因 $(x_1x_2,x_1-x_2)=1$，若 $d=d'$ 则 $x_1=x_2=1$，仍有
$$
 (A_0,Q)\le g_0(d,jN)(d',jN).
$$
零频需要更细。分数 $jN/d$ 约分后分母为 $r=d/(d,jN)$，与 $jN/d'$ 相减后的分母至少为 $r/(r,d')$。故
$$
 \sum_{d,d'\asymp U}\frac{(A_0,Q)}Q
 \le\sum_{d\asymp U}\frac1r\sum_{d'\asymp U}(r,d')
 \ll N^{o(1)}U ,
$$
这里 $\sum_{d\asymp U}(d,jN)\ll U\tau(jN)$。非零频对箱求和时，用
$$
 \sum_{\rm boxes}\left(\sum_{d\ {\rm in\ box}}\sqrt{(d,jN)}\right)^2
 \ll\frac UJ\sum_{d\asymp U}(d,jN)\ll N^{o(1)}U^2/J .
$$
因此合并各箱时再做一次 Cauchy，双和的平方至多
$N^{o(1)} JV(VU+U^3/J)$。乘回 $W/(UV)$ 并加总频率，每盒相对 $W$ 的费用为
$$
 \ll N^{o(1)}\frac{UV}{W}N^{2\epsilon}
 \left(\sqrt{N^{1-h+2\epsilon}/U}+\sqrt{U/V}\right). \tag{5}
$$
记 $u=\log_N U,\ v=\log_N V$。括号两项连同前因子的平方指数依次为
$$
 u+2v+1-3h+6\epsilon,\qquad 3u+v-2h+4\epsilon.
$$
代入 $u\le .4x+.0134+O(1/Z),\ v\le\delta$，上界如下，忽略 $O(1/Z)$。

|窗口|第一项|第二项|
|---|---:|---:|
|近端|$-.1188$|$-.1169$|
|远端|$-.20135$|$-.0023$|

两项均有余量。连同最初光滑化损失，这就给出 (3)。

## 4. 回到实际的窗口

把 $\mu^2(m)=\sum_{e^2\mid m}\mu(e)$ 截至 $E=N^{.0003}$，对所有遗漏的 $e$ 计倍数。按约数界，总损失至多
$$
 N^{o(1)}(W/E+\sqrt R).
$$
余下的 $\mu^2\lambda^2$ 展开为 $\sum_{c\mid m}z_c$，其中 $c=[e^2,d_1,d_2]\le N^{.0134}$，$z_c=N^{o(1)}$ 意指其绝对值有相应上界。乘 $C_Y$ 中第一项，再按最小公倍数合并，同一步长只有约数幂次个表示，最大步长不超过 $2YN^{.0134}$。可用 (3)。

对 $C_Y$ 的双变量项套用[固定窗推导第 4 节](trial-exterior.md)。这里把长尺度换成 $R$，宽度仍是 $W$，频率尺度 $T=R/W$，总模数 $D$。该证明的光滑二进盒满足 $UV\asymp R/f$，两自由方向都至少为 $Y/c$ 量级。对每个 $c$，分拆 $c\mid ab$ 得 $d_1\mid a,d_2\mid b$，$c\mid f=d_1d_2$ 且 $f\mid c\,{\rm rad}(c)$。若 $v$ 平方自由，$(v,f)\mid c$，故 $v/(v,f)>1$。完整变换、轴频与二次驻相估计不使用 $N\asymp R$，只需 $(v,N)=1$ 和 $l\asymp R$。用同一 $\epsilon=.0005$，总费用至多
$$
 N^{o(1)}\left(WN^{-\epsilon}+W/L+WN^{.0134}/Y+
       N^{.0134}D^{3/2}(R/W)^{1/2}N^{3\epsilon}\right).
$$
末项指数减去 $h$ 在近端至多 $-.06035+O(1/Z)$，远端至多 $-.044975+O(1/Z)$。于是 $\sum_{m\in I}\mu^2\lambda^2 C_Y(\log m)F(m)=O(WN^{-.0002})$。用第 2 节的符号和素数取值即得 (1)。

## 5. 另一组参数可以逐模任择单位类

设 $0<\eta<.01$ 固定。将 (2) 的参数改为
$$
 Y=R^{1/3}/4,\quad \beta_0=\eta/20,\quad \beta_1=\eta/10,
 \qquad E=N^{\eta/20},\quad \epsilon=\eta/20.
$$
把新权记为 $g_\eta$。相同的符号论证和贪心分组给 $N^{\eta/20}<u\le v\le w\le4R^{2/3}$、$v\gg R^{1/6}$，这里的三个因子下限与比较 A 有别。置
$$
 \Delta_v(a;f)=\sum_{m\in I,\ m\equiv a\bmod v}f(m)
      -\frac1{\varphi(v)}\sum_{m\in I,\ (m,v)=1}f(m).
$$
则对 $Q\le W R^{-1/3} N^{-\eta}$，
$$
 \boxed{\displaystyle
 \sum_{v\le Q}\max_{(a,v)=1}
 |\Delta_v(a;(1_{\rm prime}-g_\eta)\log)|
 \ll_{\eta} W N^{-\eta/30}.} \tag{6}
$$
这里 $((1_{\rm prime}-g_\eta)\log)(m)=(1_{m\ {\rm prime}}-g_\eta(m))\log m$。不要求 $v$ 平方自由，也不要求所有模数共享一个 $a$。本节不能把 $g_\eta$ 换回 (2) 的 $g$。

证明沿用[固定窗推导第 9 节](trial-exterior.md)的四项估计，这里列出每一项如何随窗口改变。先光滑化、再作平方自由截断。令 $C_*=E^2N^{2\beta_1}=N^{.3\eta}$。下表每一项允许再乘 $N^{o(1)}$。

|费用来源|总上界|相对 $W$ 的上界|
|---|---|---|
|两端光滑过渡|$W N^{-\epsilon}+Q$|$O(N^{-\eta/20})$|
|平方自由尾部|$W/E+Q R^{1/3}$|$O(N^{-\eta/20})$|
|单步长项|$Q C_*Y$|$O(N^{-.7\eta})$|
|两个自由变量|$C_* Q^{3/2}(R/W)^{1/2}N^{3\epsilon}$|$O(N^{-1.05\eta})$|

第二行在 $e=R^{1/3}$ 分段。后段按 $j=m/e^2\le R^{1/3}$ 求和，在每个单位类内 $e^2\equiv a/j\bmod v$ 只有 $N^{o(1)}$ 个根，实区间长度 $O(W/\sqrt{Rj})$。第三行只用单位类的整步长计数相差至多 1。第四行的有限变换为
$$
 S(j_1,j_2a\bar f;v)-c_v(j_1)c_v(j_2)/\varphi(v),\qquad (f,v)=1 ,
$$
$S$ 是 Kloosterman 和，$c_v$ 是 Ramanujan 和。若 $(f,v)>1$，原来的单位类偏差恒为零。两轴精确抵消。双非零频用 $\sqrt{(j_1,j_2,v)}\le\sum_{b\mid(j_1,j_2,v)}\sqrt b$，每个双频盒的格点数因 $b\mid j_1,j_2$ 再除以 $b^2$，因而公因子费用可和。双变量的积分估计与第 4 节相同。代入 $Q$ 即得 (6)。

## 6. 新余项到底有多大

以下数值用于 (2)。只算其中恰有三颗不同素因子的一部分。令 $p<q<r$，$pqr\in I$。写 $u=\log_R p,\ v=\log_R q$。先只取下列开集内部的闭矩形：
$$
 .008<u<1/3,\qquad \max(u,.4-u)<v<(1-u)/2 .
$$
于是 $p>N^{.0064}$，$pq>R^{.4}$，$g(pqr)=2$。对固定 $p,q$，在 $I/(pq)$ 中数 $r$。若 $W>l$，由 $W\le l+1$ 可先去掉最右边一个整数，从而区间长度不超过左端，全部三素数计数至多相差 1。去掉末点前上端 $R^t$ 的指数为 $t=1-u-v>1/3$，调整后段长与上端之比为 $(W+O(1))/(R+O(1))$。远端最坏时 $(x-h)/x\le.12875$，而 $.4/3>.12875$。这足以用 [Timofeev 的短区间估计，Koukoulopoulos 式 (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 的模 1 情形。近端更宽。去掉 $\log r$ 权，前两素数用 Mertens，得到每个闭矩形对应的主项。有限个不交矩形从内部逼近即可取下极限，无须在边界断言每个 $r$ 都大于 $q$。

因此仅这部分三素数积的个数就至少为 $(J-o(1))W/\log R$，其中
$$
 J=\int_{.008}^{1/3}\int_{\max(u,.4-u)}^{(1-u)/2}
  \frac{dv\,du}{uv(1-u-v)}
 =\int_{.008}^{1/3}\frac{\log((1-u-a(u))/a(u))}{u(1-u)}du,\quad
 a(u)=\max(u,.4-u).
$$
[整数复算](uniform_check.py)给出 $J>2.431$。故
$$
 \sum_{m\in I} g(m)\log m>4.862 W \tag{7}
$$
对充分大的 $N$ 成立。特别要留意，(1) 并没有让两批数的总质量相同。它利用了 $F$ 的中心化。式 (7) 给的是余项的**无符号总质量**，不会单独决定 $gF$ 之和的正负。

## 7. 攻克原题还缺什么

对实际 $a_v$，在项目原有的必要条件下，失败会使左边小于 $-.0047B$。故 (1) 只把任务改成了对每一个窗口证出，例如
$$
 \sum_{m\in I}g(m)(\log m)F(m)\ge-(.0047-\epsilon_0)B
 \qquad(\epsilon_0>0\text{ 固定}).
$$
通过删除短乘子和半素数，这一步迫使任何假想失败在真正的多因子合数上留下偏差。它仍需一个带符号估计，不能按总质量上界来替代。特别是 (6) 的比较在右边也保留了未知的等差偏差。式 (7) 和[固定窗第 7 节的三素数障碍](trial-exterior.md)说明继续套用同一种双变量校正会遇到什么。
