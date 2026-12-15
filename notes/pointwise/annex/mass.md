# 只许删项时，薄删反例违反了哪条素数估计

2026 年 12 月 15 日 · joodty 与 GPT · 解析研究稿，待复核

[待测试模型](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) · [记号和窗口](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) · [有限检查](mass_check.py)

## 1. 先给可检验的结论

按 spacing 的远端窗口，$X\le N\le2X$ 偶，$H=\lceil(2X)^{.87125}\rceil$，$A\in[X/4,X/3]$，$I=I_A$，$W=|I|\asymp H$，$Z=\log X$。置 $B_N=\mathfrak S(N)W/\log N\gg W/Z$。对全体素数权和任意逐点削减后的权分别记
$$
 T_N=\sum_{p\in I}(\log p)F_N(p),\qquad
 T_N(a)=\sum_{p\in I}a_p(\log p)F_N(p),\qquad 0\le a_p\le1.
$$
所有以 $p$ 求和的指标均为素数。用原单标记权，系数 $c_d$、$A_v$、核 $K_v$ 见[定义](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/barrier/README.md)。$D=\lfloor N^{.498}\rfloor$，$L=\lfloor N^{.37124}\rfloor$，$F_N(p)=\sum_{L<v\le D}A_vK_v(N-p)$。

[Timofeev 的短区间估计，见 Koukoulopoulos 式 (1.1)](https://arxiv.org/pdf/1405.6592#page=1) 包含模数 1 的情形。在这里对每个固定 $C>0$ 一致有
$$
                  \theta(I)=\sum_{p\in I}\log p=W+O_C(W/Z^C).       \tag{1}
$$
窗口左端与 $X$ 同阶，$W\asymp X^{.87125}$，故超过该式第一种范围所需的 $X^{3/5}$ 乘固定对数幂。

**本次定量检验。** 假如只许削减的权也满足下面这一条，
$$
                     \sum_{p\in I}a_p\log p\ge W-W/Z^4,            \tag{2}
$$
则对每个这样的 $N$ 和每个窗口都有
$$
                T_N(a)\ge T_N-O(W/Z^{3/2})=T_N-o(B_N).             \tag{3}
$$
第 3–5 节给出所用正部二矩证明。这里仅需足够大的 $X$，没有声称有效起点。若不想用新的二矩证明，可在 (2) 把 4 换成 11，得到 (3) 的直接版本。

**在反例上实际过关。** [thin (1)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的见证可以同时挑成每个窗口都满足
$$
 |T_N|\le .0001 B_N,\qquad T_N(\mathcal P)<-.0096 B_N.            \tag{4}
$$
对这些见证，删去的对数质量 $M=\sum_{p\in I}(1-1_{p\in\mathcal P})\log p$ 必有
$$
             W/Z^3\ll M\ll W(\log Z)^5/Z.                         \tag{5}
$$
故即使保留比例趋于一，(2) 仍失败。若在相同见证上强制 (2)，充分大时 (3) 给 $T_N(a)\ge-.0002B_N>-.0047B_N$。从原删素信号到任何这种修复，至少回升 $.0094B_N$。这里的 $.0001$ 是挑见证时的固定门槛，可以换成任意预先指定的正数。修复可直接将遗漏的素数按任意顺序补回至满足 (2)，不需要知道哪几颗最影响信号。

**尚未得到逐个目标的结论。** 第 2 节只在同一个窗口内排除少量目标后才保证 $|T_N|$ 小。(3) 对未知的孤立目标仅保证跟原始和相差的负向部分小。如果 $T_N$ 自己已低于预算，取 $a_p=1$ 就不会改变它。且 (2) 只在 $a_p\le1$ 的前提下能识别这种删除，有增有减时不能这样使用。

## 2. 见证可避开全体素数自身的例外

固定 $I$，对全部整数 $n\in[X,2X]$，定义
$$
 U_v(n)=\frac1v\sum_{b\bmod v}^* P(b/v)e(-nb/v),\qquad
 P(\alpha)=\sum_{p\in I}(\log p)e(p\alpha),\quad e(t)=e^{2\pi i t}.
$$
对平方自由 $v$ 有 $U_v(N)=\sum_{p\in I}\log p\,K_v(N-p)$。令 $R<v\le 2R$ 为二进档，$R\gg X^{.37124},\ R\ll X^{.498}$。取每个 $n,v$ 自己的单位相位 $\lambda_{n,v}$，使 $\sum_v^{} |U_v(n)|=\sum_v^{}\lambda_{n,v}U_v(n)$，可在不需要的标签处置零。假设有 $J_*$ 个 $n$ 在该档满足 $\sum_v|U_v(n)|\ge W/Z^4$。Cauchy 后第一因子平方
$$
 \sum_{v,b}^* |P(b/v)|^2\ll (W+R^2)WZ^2.
$$
这是加法大筛的基本间距界，见 [SoloDirect (9) 后的证明](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/pulse/SoloDirect.md)。平移窗首，取互不相交的长度 $\asymp R^{-2}$ 小弧，逐弧用弧平均和 $\int 2|P P'|$，再用 Parseval 即得。第二因子平方
$$
 \sum_v\frac1{v^2}\sum_{b\bmod v}^*
           \left|\sum_n\lambda_{n,v}e(-nb/v)\right|^2
       \ll J_*+J_*^2 X^{o(1)}/R.
$$
确实不同 $n,n'$ 的代价至多 $\sum_{R<v\le2R}(v,n-n')/v^2\ll\tau(|n-n'|)/R$。所以
$$
 J_* \ll Z^{10}(1+R^2/W)(1+J_* X^{o(1)}/R).
$$
因 $1/R+R/W$ 省固定幂，可吸收含 $J_*$ 的项。再合计各档，用 $|A_v|\ll Z$ 得除 $O(X^{.12475}Z^{11})$ 个目标外 $|T_N|\ll W/Z^2$。此处 $.12475=2(.498)-.87125$，不需要双目标谱矩，也不假设各目标的系数相同。

另一方面，thin 第 4 节在每个选中的固定窗中给出 $X^{1-o(1)}$ 个可选目标。去除上述例外和以前各窗已使用的目标仍有余量，故可使 (4) 在同一组 $\gg X/H$ 个不同目标上同时成立。这是对该存在性构造的加强。没有断言任意一次贪心选择都会碰到正常的全素数基线。

## 3. 只用已有粗界也能检测

设 $F_+(p)=\max(F_N(p),0)$。对任何 $0\le a_p\le1$，
$$
 T_N-T_N(a)
 \le \sqrt{\sum_{p\in I}(1-a_p)\log p}
      \sqrt{\sum_{p\in I}(\log p) F_+(p)^2}.                       \tag{6}
$$
首先 $|F_N(m)|\ll Z^2\tau(N-m)$，见 [distinct §7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/distinct.md)。$\tau^2\le\tau_4$，删去四因子中的最大一个，余积 $O(X^{3/4})=o(W)$，故 $\sum_{m\in I}\tau(N-m)^2\ll W Z^3$。由此 (6) 第二根号内 $\ll W Z^8$。因此 (4) 至少强制 $M\gg W/Z^{10}$，已与取 $C=11$ 的真素数精度分开。

以下把第二根号内降到 $O(WZ)$。关键是只付正部、把低层平方之后再给素数上筛。全程不需要 $D^2<W$。

## 4. 把低层的系数放到普通的平方和中

令
$$
 G(t)=\sum_{d\mid t} c_d,\qquad Q(t)=\sum_{v\le L} A_v K_v(t),
              \qquad F_N(p)=G(N-p)-Q(N-p).
$$
由逐素数展开，这是精确恒等式。无标记下筛不超过相应的无命中指示，带标记的上筛非负且乘 $-1/2$，故 $G(t)\le1$。这些符号也可直接把完整容斥按首个失败前缀分组，余下每组的和为前缀符号乘一个 $0/1$ 指示。我们只需
$$
                   F_+(p)^2\le2+2|Q(N-p)|^2 .                       \tag{7}
$$

下面对全部平方自由指标证明
$$
                    \sum_{v\le D}|A_v|^2/v\ll Z.                    \tag{8}
$$
对照 [paired §7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/paired.md)，这里去掉了 $\varphi(v)/v$。固定平方自由 $h\le D$。对不在 $h$ 中的素数独立命中，概率为 $1/q$，定义
$$
 G_h=\sum_{b:(b,h)=1}c_{hb}1_{b\ {\rm 全命中}}.
$$
所有大于 $D$ 的系数取零。按中心化核的正交性，
$$
 \mathbb E |G_h|^2
     =\sum_{(w,h)=1}|A_{hw}|^2\varphi(w)/w^2.                        \tag{9}
$$
把 $h$ 的每一颗素数分别强置为命中或未命中。$G_h$ 正是 $G$ 在这些坐标上的全差分，因为只留下含全部 $h$ 的原分母。

对任一强置方式，记强制命中之积为 $h_1\mid h$。先看 $G$ 本身。无普通命中时只需空积和标记单项。若有，令 $q$ 为最小的普通命中素数。无标记行以及允许 $q$ 的已命中标记行，把合法的 $d$ 与 $dq$ 配对，如 paired 第 7 节。其余行只剩标记单项。空积和所有标记单项的绝对和的二阶矩为 $O(\tau(h)^2)$，因为未强置标记的命中次数二阶矩有界，强置的至多 $\omega(h)$。未配对的 $d$ 满足 $D/q^3<d\le D$ 且 $P^-(d)>q$，其中 $P^-$ 是最小素因子，$P^-(1)=+\infty$。

将 $q$ 放入不交的 $Y\le q<Y^2$，$Y=2^{2^i}$，$i\ge0$。对固定的 $a=(d,h)\mid h_1$，按正项放大，所余 $d/a$ 的命中数至多
$$
        \sum_{\substack{D/(aY^6)<b\le D/a\\P^-(b)\ge Y\\(b,h)=1}}
                        \mu^2(b) 1_{b\ {\rm 全命中}} .
$$
记 $U=D/a$。其二阶矩以 $g=(b,b')$ 分组，按 $1/[b,b']$ 算概率后扩大为
$$
 \le\sum_{\substack{g\le U\\P^-(g)\ge Y}}\frac1g
        \left(\sum_{\substack{U/(gY^6)<c\le U/g\\P^-(c)\ge Y}}\frac1c\right)^2
 \ll Z/\log Y.
$$
内和乘上 $\sum_{m<Y}1/m$ 后，乘积 $cm$ 互异、上下界之比不超过 $Y^7$，故内和 $O(1)$。外和同法，$Y$ 只需到原普通素数上限。每个 $a$ 的界一致。按 $a$ 用 Cauchy，先用最小 $q$ 所在各段的互斥性平方，再去掉各段事件限制。由 $\sum_i1/\log Y<\infty$，每种强置的二阶矩 $\ll\tau(h)^2 Z$，故 (9) 至多 $O(\tau(h)^4 Z)$。

用 $v/\varphi(v)=\sum_{h\mid v}1/\varphi(h)$（平方自由）代回，得
$$
 \sum_{v\le D}\frac{|A_v|^2}v
  =\sum_{h\le D,\ h\ {\rm sf}}\frac1{h^2}\mathbb E|G_h|^2
  \ll Z\prod_q(1+16/q^2)\ll Z .
$$

## 5. 真实素数上的正部二矩

本节也适用于近端参数 $(.817,.40849,.4945)$，因为 $2(.40849)<.817$。取 $R=X^{.000002}$，令实光滑函数 $f$ 紧支于 $(-1,1)$，$f(0)=1$。取 [gap §11.7](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/gap.md) 型的平方上筛
$$
 U(m)=\left(\sum_{\substack{a\mid m\\a\ {\rm odd}}}
          \mu(a) f(\log a/\log R)\right)^2 .
$$
远端窗口内素数上 $U=1$。若近端窗口含有 $p\le R$，对这些点另用 $|F_N(p)|\ll Z^2\tau(N-p)$，总费用 $R X^{o(1)}=o(W)$，余下素数才用 $U=1$。对 $m$ 取奇素数的独立均匀剩余类模型。展开 $U$ 与 $Q^2$，每组同余条件相容时是一条等差数列，计数与完整均值乘 $W$ 相差至多 1。$Q$ 展开成约数指示后每个系数至多 $O(Z^2)$，所以
$$
 \sum_{m\in I} U(m)|Q(N-m)|^2
   =W\mathbb E U(m)|Q(N-m)|^2+O(R^2 L^2 Z^4).                         \tag{10}
$$
此处 $L\ll X^{.37124}$，近端也有 $.000004+2(.40849)=.816984<.817$。误差均省固定幂。

给定每个奇素数 $q\le R,\ q\nmid N$ 是否整除 $N-m$。对于 $q\mid N$ 不作条件处理，因为这种素数不在 $Q$ 中。其余大于 $R$ 的因子也可额外条件化。于是 $q\mid m$ 在各个 $q\le R$ 上独立，概率 $\pi_q$ 依次为

* $1/q$，若 $q\mid N$；
* 0，若 $q\nmid N$ 且 $q\mid N-m$；
* $1/(q-1)$，若 $q\nmid N$ 且 $q\nmid N-m$。

在这些条件下有
$$
            \mathbb E(U\mid{\rm hits})\ll_f\prod_{2<q\le R}(1-\pi_q).
$$
右侧各积以素数为指标。证明时用 $f(x)=\int\widehat f(t)e^{itx}\,dt$ 展开两份。每个 Euler 因子为
$$
  1-\pi_q+\pi_q(1-e^{it\log q/\log R})(1-e^{is\log q/\log R}).
$$
除以 $1-\pi_q$，令 $K=2+|t|+|s|$。在 $q\le R^{1/K}$ 的部分，对数模上界之和 $\ll K\sum_{q\le R^{1/K}}\log q/(q\log R)\ll1$。更大的部分 $\ll\sum_{R^{1/K}<q\le R}1/q\ll1+\log K$，包括 $R^{1/K}<2$ 的情形。乘积至多为 $K$ 的固定幂，Fourier 系数的快速衰减足够积分。此证只用初等的素数调和和估计。

乘以上述条件概率乘积再取完整平均，正好等同于限制所有奇素数 $q\le R$ 都不整除 $m$。此事件概率 $\ll1/Z$。事件内对 $Q$ 有用的各个 $q\mid N-m$ 仍独立，各自概率 $r_q$ 在 $q\le R$ 时为 $1/(q-1)$，更大时为 $1/q$。对局部变量 $K_q=1_{q\mid N-m}-1/q$，有
$$
       q\,\mathbb E K_q^2\le1,\qquad
       \sqrt q\,|\mathbb E K_q|\le 1/(\sqrt q(q-1)).
$$
第一式在 $r_q=1/(q-1)$ 时左端为 $1-1/(q(q-1))$。故 $1,\sqrt q K_q$ 两个向量的 Gram 矩阵绝对行和至多 $1+1/(\sqrt q(q-1))$。由独立性，全体平方自由指标的矩阵为这些局部矩阵的张量积，最大绝对行和有统一上界，因为 $\sum_{q>2}1/(\sqrt q(q-1))<\infty$。取子矩阵只会降低这个行和上界。对系数 $A_v/\sqrt v$ 用 $2|ab|\le |a|^2+|b|^2$ 和 (8) 得事件内 $\mathbb E|Q|^2\ll Z$。由 (10)，
$$
 \sum_{p\in I}(\log p)F_+(p)^2
     \ll \theta(I)+ Z\sum_{m\in I}U(m)|Q(N-m)|^2\ll W Z .           \tag{11}
$$

(6)、(11)、(1) 给出 (3) 与 (5)。还可直接用 (5) 检验原见证的模 1 偏差，
$$
       W-\sum_{p\in I\cap\mathcal P}\log p\gg W/Z^3 .
$$
该方向利用了原始的单标记符号和削减权的上界 1。它不保证任何真实偶数的 $T_N$ 必定良好，也不允许给遗漏的素数换成其他素数的额外权。
