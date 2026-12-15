# 给三素数主标记接上整组超光滑尾，缩小单侧费用

2026 年 12 月 15 日 · 纸面推导，待复核 · [有限证书](triple_projection.py)

## 1. 结论

沿用 [positive_far §§1–3](positive_far.md) 的全部远端窗口、符号和输入，特别是 $x>h\ge.87125$、$B=\mathfrak S(N)W/\log N$、$Z=\log N$。这里各指数以 $N$ 为底。取该稿 (1) 中全部 $v=Pqr\in\mathcal U$，其中 $P>q>r$。写 $p_0,q_0,r_0,d$ 为对应的四个指数，$\delta=.498$。取
$$
  \theta=.000002,\qquad \beta=\theta/24,\qquad Y_0=N^\beta,\qquad
  \mathcal V=\{ve:\ v\in\mathcal U,\ P^+(e)<Y_0,\ ve\le N^\delta\}.
$$
仍要求奇平方自由、与 $N$ 互素，允许 $e=1$。逐个充分大的偶数 $N$ 和每个上述窗口，有
$$
 \boxed{\quad\sum_{p\in I\ {\rm prime}}(\log p)
          \sum_{b\in\mathcal V} A_b K_b(N-p)>-.000754\,B.\quad}         \tag{1}
$$
这**取代** [positive_far (2)](positive_far.md) 的 $.001143B$ 费用。该稿处理裸 $v$，这里只对含 $v$ 的整个投影估一次。二者不可叠加，(1) 本身也不能缩回去给裸 $v$ 记较小费用。这里 $\beta$ 很小，尚未处理含较大额外素因子的尾部。三素数 $v$ 的各素因子指数均超过 $.035$，故由 $ve$ 唯一恢复 $v$。$p_0\ge.271$，与 [triple](triple.md)、[triple_four](triple_four.md) 的标记区间不交。

新增输入为 [projection §§2、4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的线性筛均值及非负联合筛，四颗真素数的情形还用 [positive_far §4](positive_far.md) 所引 Timofeev 短区间定理的小正幂模数范围。未采用项目的 Hecke 谱估计。

## 2. 先让截断后的筛仍非负

置 $D_0=\lfloor N^\delta\rfloor,\ E=\lfloor D_0/v\rfloor+1$。按 [positive_far §4](positive_far.md)，原 $v$ 以后正好是一份上 Rosser 筛，记作
$$
      f_v(t)=\sum_{j\mid t}\lambda^+_E(j)
$$
（只许 $p^3<E,\ p\nmid 2N$）。固定所有 $p<Y_0$ 的命中指示，较大素数各自独立地以 $1/p$ 命中。记该条件下 $f_v$ 的平均为 $H_v(t)$。用 $1/p$ 是为了保持原场反演，主项结算将另用 $1/(p-1)$。因
$\sum_{e\mid j}eK_e(t)=j1_{j\mid t}$，在 $t=N-m$ 上逐点有
$$
           \sum_{e:\,ve\in\mathcal V} A_{ve}K_{ve}(t)
                   =-\tfrac12 K_v(t)H_v(t).                           \tag{2}
$$

按大素数部分 $j$ 展开，记 $Q=\{p<Y_0:p\nmid2N\}$，
$E_j=\lfloor D_0/(vj)\rfloor+1,\ R_0=\lfloor N^\theta\rfloor+1$。令
$$
 H_v(t)=\sum_{j}\frac{\lambda_E^+(j)}j f^{\pm}_{E_j}(t;Q),
 \qquad
 \widehat H_v(t)=
       \sum_{j}\frac{\lambda_E^+(j)}j f^{\pm}_{\min(E_j,R_0)}(t;Q).
$$
两式中 $P^-(j)\ge Y_0$ 且 $\lambda_E^+(j)\ne0$，奇偶由 $\omega(j)$ 决定，偶数用上筛，奇数用下筛。$j=1$ 算偶数。$f^\pm$ 为小素数集合 $Q$ 上的原始前缀筛。若 $j$ 有奇数颗素数，最后一颗已经过检，所以 $E_j>Y_0^2$，而 $R_0>Y_0^2$。偶数情形即使级别很小，上筛仍主控完全避开 $Q$ 的指示 $J_Q$。

**逐项与同一份 $J_Q$ 比较。** 正系数接上筛，负系数接下筛，故
$$
   \widehat H_v(t)\ge J_Q(t)\sum_{P^-(j)\ge Y_0}\lambda_E^+(j)/j\ge0.    \tag{3}
$$
最后的和是只看大素数的上筛均值。这样同时获得点态非负和至多 $N^\theta$ 的展开级别，无需假设原上筛对级别单调，也不必对带符号的每个 $j$ 独立作联合上筛。把短筛写成
$$
       \widehat H_v(t)=\sum_{l\mid t,\ l\le N^\theta} c_{v,l}.
$$
系数一致有界，因为 $\sum_j1/j\le .127/\beta+o(1)$，由 $j\le N^{.127}$、$P^-(j)\ge Y_0$ 和 Mertens 得出。固定 $j$ 后，$v$ 与 $l$ 的耦合只需有界个乘积比较；原前缀检验与小筛检验分别合为相应前缀上限，另有 $R_0$ 的截断。$j$ 的互素、排序条件在这两层之间因质因子大小而自动满足。$r$ 比 $E^{1/3}$ 还大，故不会与 $j$ 重合。

## 3. 截断误差与新的主项

令 $\mathbb E_*$ 是在 $Q$ 上以 $1/(p-1)$ 独立命中的期望。对 $E_j>R_0$，两份筛的差绝对值至多 $G_{E_j}+G_{R_0}$，$G_U=f^+_U-f^-_U\ge0$。按 [projection §2](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md)，每份 $G$ 有
$$
       \mathbb E_* G\le
       \left(\frac4\theta\,\rho_{\rm D}(23)+o(1)\right)
                    \frac{\mathfrak S(N)}{Z},
$$
$\rho_{\rm D}$ 是 Dickman 函数。级别与筛限的对数比至少 24，且有固定上界。对真素数和中的每份 $G$ 应用 [projection §4](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/projection.md) 的非负联合上筛。具体取筛 $m$ 的级别 $C=N^{.15}$，筛限 $C^{1/3}$。小素数集 $Q$ 全在该限以下，窗内素数比该限大。对 $K_v$ 展开所得 $1_{b\mid N-m}$，$b\mid v$，若筛素数与 $b$ 重合，则在该处 $m$ 已自动不命中；剩下的乘积至多多付 $b/\varphi(b)=1+o(1)$。乘 $\log m\le Z$ 后的倍率小于 14。端点误差至多常数乘 $Z C E_j$，连同 $1/j$ 求和仍为
$\ll Z C D_0\sum_v 1/v\sum_j1/j^2=o(B)$。

这里 $\sum_v1/v<1$ 直接由标记及两颗普通素数的固定指数区间算出。因此不计 (2) 中的半倍，截断误差除以 $B$ 的上极限至多
$$
     8\cdot14\cdot2\cdot\frac{.127}{\beta}\cdot
               \frac4\theta\,\rho_{\rm D}(23)<1.7\cdot10^{-20}.        \tag{4}
$$
这一步只在真素数上做。以下在合数上始终使用非负的 $\widehat H_v$。

对 $H_v$ 取 $\mathbb E_*$，高于 $Y_0$ 的素数仍按 $1/p$ 而非 $1/(p-1)$。将这些概率也改成 $1/(p-1)$，误差至多
$\ll Z\sum_{p\ge Y_0}1/(p(p-1))$，由展开系数、逐颗取差及 $\sum_{a\le D_0}1/\varphi(a)\ll Z$ 得到。故线性上筛 $F(3)$ 与奇素数 Mertens 乘积给
$$
  \mathbb E_*\widehat H_v
   \le \left(
      \frac4{\delta-d}
        +2\,\frac{.127}{\beta}\frac4{\theta}\rho_{\rm D}(23)+o(1)
              \right)\frac{\mathfrak S(N)}{Z}.                         \tag{5}
$$
$\delta-d$ 在固定紧区间内。第二项来自同一截断误差的局部期望。这解释了改善的来源。裸 $A_v$ 的平均密度是 $1/p$，在 [positive_far (7)](positive_far.md) 中需以 $1/.66$ 转换到奇异级数。加入全部小素数的投影后，贡献这一常数的局部密度已经是 $1/(p-1)$。

## 4. 同时转移七个非空子积

按 [positive_far (3)](positive_far.md) 的同一档参数，$\mathcal T=1_{\rm prime}+C_*(m)$，其中 $C_*=6\,1_{\mathcal C_4}+36\,1_{\mathcal C_5}$，仍舍去该稿允许的平方因子误差。在真素数上以 $M_v(m)$ 代替 $K_v(N-m)$ 只损固定负幂。需要的是对 $b\mid v,\ b>1$ 的每个指定位置组合，
$$
 \sum_{v\in\mathcal U}\frac1{\varphi(v/b)}
       \sum_{m\in I}(\log m)\mathcal T(m)\widehat H_v(N-m)M_b(m)=o(B).   \tag{6}
$$
先展开 $\widehat H_v$。在真素数和上述两类合数上，$(m,l)=1$，故
$$
          M_b(m)1_{l\mid N-m}
             =\sum_{a\mid l} M_{ba}(m)/\varphi(l/a).
$$
这里先在 $\mathcal T=1_{\rm prime}+C_*$ 的支撑上换核，再回到 $\mathcal T$ 上做解析估计。两次舍去的平方因子误差均省幂，由短筛的约数点值和 $1/\varphi$ 调和和支付。固定 $j,l/a$，外付 $1/(j\varphi(l/a))$。$a$ 的素因子均很小，遇到完整 $b=v$ 的双线性项时把 $a$ 放到外侧，与 $P$ 一起。前缀的乘积比较在两侧作秩分离，$a$ 和 $P$ 的分解唯一。真约数的聚合权仍至多对数幂。

这里列出 [positive_far §3](positive_far.md) 在 $d$ 增至 $d+\theta$ 后需重查的地方。该稿的 $u,s,\sigma_*,d_u$ 保持不动。写 $d_+=d_u+\theta$，取 $w'=\log_N(ba)$。

* 一列的指数和 $s+d_+<.87125$。真约数 $b\ne v$ 时 $w'\le d_+-.035<.3523$，二列用乘法大筛；有 $w'>.035$，不需处理极小导子。完整 $b=v$ 时，在短边低于 $.35$ 的部分外块为 $Pa$，短边至少 $u+.00025$；其余外块为 $Pra$，指数不超过 $(d_u+u+.0001)/2+\theta<.35$。两次的 [positive (5)](positive.md) 正项至多 $5.5d_u-2u+3.5\theta,\ 3.5d_++2.5\cdot.076$，均小于 $1.549355$。比较的右侧最小值为 $1.549355$，因为 $2\rho+\zeta/2-(\rho-2w')_+$ 在 $h\ge.87125,x\le1,w'>.37124$ 上不小于该数。第一段的释放条件由 $d_++ .35<.7425$，第二段由外块指数小于 $.35$ 给出。
* 三列不含 $P$ 时 $w'\le d_+-u$，$3(w'+\zeta)-x+\sigma_*x<0$，无非零频。其余仍以 $P$ 作该稿 (6) 的大素数，$a$ 进入 $c$。有 $2u-d_+>.12875$，且
$$
      5d_++\sigma_*<2u+1.485,\qquad
      7d_++3\sigma_*<3.09875,\qquad
      u+.0001+d_++\sigma_*<.87125.
$$
故同一实相位分档有严格余量。全部 284 档在程序里逐档核对。
* 真约数 $b\ne v$ 在真素数上仍可用该稿 §4 的 Timofeev 输入，因为 $w'<.3523$。因此 (6) 对这些真约数换成 $C_*$ 后也成立。

于是按该稿 (8) 的方向，$1_{v\mid N-m}$ 这一项的系数为 $C_*\widehat H_v\ge0$，可以舍去。去掉互素指示时，公共素因子指数至少 $.035$，仍由倒数和省幂。故 (1) 左端下界为
$$
    -\tfrac12\sum_{v\in\mathcal U}\frac1{\varphi(v)}
          \sum_{m\in I} C_*(m)(\log m)\widehat H_v(N-m)
             -(1.7\cdot10^{-20}+o(1))B.                               \tag{7}
$$

## 5. 在四颗、五颗真素数上处理最后一列

固定 $v$ 和该档参数。所需的 [positive_far (9)](positive_far.md) 加权版为
$$
  \frac1W\sum_{m\in I} C_*(m)(\log m)\widehat H_v(N-m)
       \le (M_4(s)+5.616M_5(s))\,\mathbb E_*\widehat H_v
                     +o(\mathfrak S(N)/Z).                            \tag{8}
$$
按该稿 §5，先固定除最大素数 $k$ 外的乘积 $r'$，最后一个区间长 $U=W/r'$，$k$ 的尺度为 $N^{\alpha x}$。已选坐标区域按该稿放宽 $o(1)$ 后，可以用 (3) 舍去 $k$ 的剩余限制，只保留 $r'k\in I$。

四颗时 $\alpha>.357$，$\log_N U=\alpha x-\zeta+o(1)$。由于 $\zeta/x\le.12875$，有
$\alpha x-\zeta>.6\alpha x$ 和 $\alpha x/2-\zeta>\theta$，均有固定余量。因此对 $\widehat H_v$ 的 $l\le N^\theta$ 展开，可以用 Timofeev 对 $k\equiv N\bar r'\bmod l$ 求和，任意对数精度，系数一致有界，$(r',l)=1$。$\log(r'k)/\log k=1/\alpha+o(1)$ 的误差在非负和上支付，主项为
$(1+o(1))U\,\mathbb E_*\widehat H_v/\alpha$。

五颗时 $\alpha\ge.2-o(1)$，用末素数的上 Rosser 筛，级别 $C'=U N^{-2\theta}$，另限 $k$ 为奇数。$C'^{1/3}>Y_0$，而 $k$ 远大于筛限。在这一步用 (3)，再展开级别 $C'$ 和 $N^\theta$ 的两份筛，端点总费用 $\ll Z C' N^\theta=o(U/Z)$。计完整主项时给定所有 $p\in Q$ 的 $p\mid N-r'k$ 事件。$p\mid k$ 的条件概率分别为命中时 0、未命中时 $1/(p-1)$，其他奇素数处是 $1/p$。由同一维数上界，末素数筛的条件均值至多 $F(3)+o(1)$ 乘完全避开这些素数的概率。因为 $\widehat H_v$ 非负，去条件后等价于在筛限以下每颗素数处要求 $k$ 为单位；在 $Q$ 上恰把 $N-r'k$ 的命中率改成 $1/(p-1)$。连同奇数的半倍，得
$$
  \sum_{k\in I/r'\ {\rm prime}}\widehat H_v(N-r'k)
      \le (2+o(1))\frac{U}{\log C'}\,\mathbb E_*\widehat H_v+o(U/Z^2).
$$
对数权相对于 $U/\alpha$ 的倍率至多
$$
     \frac{2}{1-.12875/.2-2\theta/.17425}+o(1)<5.616 .
$$
所以仍可用该稿完全相同的四、五颗指数积分及凸性上界，得到 (8)。

最后把 (5)、(8) 代入 (7)。[原有积分程序](positive_far_check.py) 的 $2/.66$ 改为 2，按相同的向上取整方式，乘原结果以 $.66$ 即给新上界 $.000753985838$。其中 $M_4+5.616M_5<1$ 可由原来的 284 档直接核对，故 (5) 中的微小第二项和 (4) 合起来仍小于 $10^{-18}B$。固定余量吸收 $o(B)$，即得 (1)。

**剩余问题。** (3) 的非负性适用于给定大素数前缀后对剩余级别作截断。这一步与删去整段较大素数的命中信息是两件事。若再向外纳入一个固定中等素数，完整 $b=v$ 的二列和三列条件会随总模数增大而失效。这里没有在失效处把小筛费用继续外推。

## 6. 标记再延至 $.3075$ 的新增组

若另采用 [positive_extension](positive_extension.md) 的第二次平方和七颗以内合数支撑推导，按该稿 (1) 取新增组 $\mathcal E=\mathcal U_1\setminus\mathcal U_0$，令
$$
  \mathcal V_{\rm ext}=\{ve\le D_0:\ v\in\mathcal E,\ P^+(e)<Y_0\}
$$
并照旧要求平方自由、与 $2N$ 互素。在这组上 (1) 的费用可取 $.001112B$；与前面不交，两组总费用可取 $.001866B$。不与 positive_extension 里的裸模数价格叠加。

具体地，第 2、3 节仍完全一致。第 4 节的真约数上限改为 $.3535$。对旧式短边分配，程序用 $d^+_u+\theta$ 检查一、二列及无标记三列，$P$ 仍在外块，余积中仅含小素数的附加条件仍在两侧单独检查。带标记三列将 [positive_extension §5.1](positive_extension.md) 末四个比较中每个 $d$ 提至 $d^+_u+\theta$，$p$ 分别取所在标记档的两个端点。两边均是仿射式，程序按 175 档确认所有余量为正。该稿 $\mathcal T$ 支撑上保留的大素数指数至少为 $(1-2s)x+o(1)>.11$，因而真素数一侧用联合上筛的倍率 14 和合数转移的换核仍适用。

第 5 节四颗共同中心的末素数指数下限换成 $.345$，两条 Timofeev 比较仍严格。其余各类按最大素数收尾，若有 $j$ 颗则 $\alpha\ge1/j-o(1)$。联合上筛的倍率至多
$$
       \frac{2}{1-j(.12875+2\theta/.87125)}+o(1).
$$
$j=4,5,6,7$ 时分别小于 $4.13,5.616,8.80,20.3$，可直接使用该稿 (13) 的几何费用。程序对新增 15070 个积分格沿用 [原复算](positive_extension_check.py) 的整数向上取整，乘 $.66$ 得 $.001111719013$ 以下。与前文一样，所有差额之和不超过 $10^{-18}B+o(B)$。
