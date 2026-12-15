# 用平方权把远端薄删基准提高到 $.0176B_N$

2026 年 12 月 15 日 · [精确数值复算](triple_test_check.py)

## 1. 两个不同的测试

沿用 [spacing §§1、3–6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的远端原单标记场 $F_N$、远端窗 $I_A$ 和 $B_N=\mathfrak S(N)W/\log N$。$X\le N\le2X$，$H=\lceil(2X)^{.87125}\rceil$，$Z=\log X$，$Z_2=\log Z$。有 $\gg X/H$ 个互不相交的合法窗，可在每窗选一个偶目标，所有目标互异。下列两个结论分别成立，不要求选用相同的见证。

* 按 [thin](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的口径，存在同一个素数子集，在各见证窗仅删去 $O(W Z_2^5/Z)$ 的对数质量，余下的 $\sum_p(\log p)F_N(p)<-.0176B_N$。不要求保持低模分布。
* 按 [repair](annex/repair.md) 的口径，存在同一份稀疏改权 $a(p)\log p$，各窗改动支撑的对数质量仍为 $O(W Z_2^5/Z)$，改权和 $<-.0176B_N$，原权和为 $o(B_N)$。保留该稿 (3) 的所有低模、全部余类和子段误差。这里改用 $.019\le a(p)\le3.36$，**不保留**原 $(.55,1.993)$ 的紧幅度。该稿 (4) 的低模主项仍需它的真素数短区间输入。本节不使用该稿后面的精确总量修正或整数乘子。

这些是对模拟输入的区分要求，两个结论都不声称全体素数给出反例，也与新预算本身是否成立分开计算。

## 2. 一次平方允许更高的系数

以 $X$ 为底，$z=\log_X P$ 是标记素数的指数，$.18130<z\le.34590$。定义普通素数的指数区间
$$
 \mathcal B_z=\{b:\ .020\le b<.095,\quad
  .37130\le 2b+z\le.43740,\quad 5b+z\ge.49810,\quad
        3b+z\le.49790,\quad b+z\le.37110\}.
$$
若 $x<y$ 都在 $\mathcal B_z$，则 $x+y+z$ 在指定区间，$4x+y+z\ge5x+z\ge.49810$，$z+3y\le.49790$，$z+y\le.37110$。故 $s=Pqr$，$x=\log_X q,\ y=\log_X r$ 落在 [spacing (2)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 的整个合法区间内。以下**不预先去掉**整除 $N$ 的素数。每颗普通素数的指数至少为 $.03175$，因为 $5b+z-(b+z)\ge.127$。

对 $1\le t\le2X$ 设
$$
 S_z(t)=\sum_{\substack{q\mid t\\ \log_Xq\in\mathcal B_z}}\log_X q,\quad
 T(t)=\sum_{P\mid t}z,\qquad
 w(t)=15.95\sum_{P\mid t}z\,(S_z(t)-1/4)^2 .
$$
各处均按不同素数计数，标记仅在上述区间。由 $S_z+T\le1+o(1)$，$0\le T\le1+o(1)$，得到
$$
 0\le w(t)\le15.95\,T\max\{1/16,(3/4-T)^2\}+o(1)<1 ,
$$
因为 $1/16-T(3/4-T)^2=(1-T)(4T-1)^2/16$。平方展开中，最高项为
$$
                31.9\sum_{Pqr}xyz\,1_{Pqr\mid t}.
$$
余下项是 $15.95\sum_P z(1_{P\mid t}/16+\sum_q(x^2-x/2)1_{Pq\mid t})$，每个模数至多 $X^{.37110}$。以 [thin §§2–3](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的 $J$ 限制改动，使用 $1-J+Jw$。上述低项乘 $J$ 后平均仍省任意对数。确实替换为 $J_0$ 的代价由该稿 (2) 支付，留下的模数至多 $X^{.37113}$，故对 $v>L$ 仍有余因子 $\gg X^{.00011}$。按 [spacing (4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md) 求完整均值，余因子带平方倒数，低项的普通调和和至多损固定对数幂。端点误差至多 $X^{.498+.43740+.00003-1+o(1)}$。最高项则正好保留原有上筛尾。

## 3. 把第三颗才失败的项也加回去

固定 $s=Pqr$，令 $E=\lfloor\lfloor N^{.498}\rfloor/s\rfloor+1$。在 [thin (4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 中，先保留 $V_Y$ 和 $[Y,E^{1/3})$ 上的完整乘积。按首个失败奇前缀把其余项分组，每组被上筛删去的原容斥总和为负。只加回首个失败前缀长度为三的一部分。以 $p_1>p_2>p_3$ 表示前缀，$a,b,c$ 分别为以 $E$ 为底的指数，取
$$
   1/9<c<b<a<1/3,\qquad a+b+3c>1 .
$$
这保证首颗通过，第三颗失败，$p_3>Y$ 对整个区域一致成立。该组相对完整乘积的增量为
$$
 \frac1{p_1p_2p_3}
 \frac{\prod_{Y\le p<p_3}(1-1/p)}
      {\prod_{Y\le p<E^{1/3}}(1-1/p)}
     =\frac{1+o(1)}{3c\,p_1p_2p_3}.
$$
因为固定前缀之后的未指定素数只可小于 $p_3$，它们的其余容斥贡献恰为分子中的乘积。不同首败前缀不重叠。三重 Mertens 因而给出相对增量至少为
$$
   J_*+o(1),\qquad J_*=\int\frac{da\,db\,dc}{3abc^2}>.09716
$$
其中积分只取上述区域。具体地令 $D'=5400,\ A'=1800$，用 $i=600,\dots,A'-1$ 和 $j=i+1,\dots,A'-1$ 作 $c,b$ 的格子，步长 $1/D'$。取 $h'=\max(j+1,D'-j-3i+1)$，只在 $h'<A'$ 时积 $a\in[h'/D',A'/D']$。舍去零测度的边界。三列的下界依次为
$\log(A'/h')\ge2t+2t^3/3$，$t=(A'-h')/(A'+h')$，
$\int db/b\ge1/(j+1)$，$\int dc/c^2=D'/(i(i+1))$。逐格向下取整得到 $J_*>.09716887$。$E$ 随 $N,s$ 变化，但 $\log E/Z$ 在固定正紧区间内，以上误差一致。

## 4. 有理下和与取见证

以百万分之一为单位，取 $h=125$，$x=20000,20000+h,\dots,95000-h$，$y=x+h,\dots,95000-h$，再取
$$
 z_0=\max(371300-2x,498100-5x),\qquad
 z_1=\min(345900-h,497900-3y-4h,437400-2y-3h,371100-y-2h).
$$
从 $z_0$ 起每次加 $h$ 不超过 $z_1$。以三坐标为下端的半开立方体全部满足第 2 节条件，程序按单调性检查每一条的最坏角点。在 15282415 个盒上有
$$
 V=\sum \frac{h^3}{10^{12}(498000-x-y-z)}>.0003013885,\qquad
 C=31.9\cdot1.68 V(1+J_*)>.01772,\quad .995 C>.017632 .
$$
[thin (3)–(4)](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/thin.md) 的首个失败前缀估计和三重 Mertens 于是给每颗固定窗内素数的偶目标平均至多 $(-C+o(1))/Z$。取 $\theta(I_A)\ge.995W$ 的各窗；平均中加 $.0176B_N$ 后仍小于 $-.00003W/Z$。按 [spacing §6](https://github.com/joodty/short-interval-chen/blob/b21db22fb645704c4a2ea19bdb2d00f6adf575d9/notes/attack/spacing.md)，每窗有 $X^{1-o(1)}$ 个可选目标，足以逐窗取互异见证。只在 $J=1$ 时根据 $F_N(p)$ 的符号取 $0/1$，使和不增加。删除量沿用 thin 的双粗糙上界。

## 5. 保护低模时重新检查乘子的幅度

另取 $G(t)=31.9\sum_{Pqr}xyzK_{Pqr}(t)$，用第 2 节的同一指数区域，$a_N(p)=1+J(N-p)G(N-p)$。此处需独立检查非负性。设 $S$ 是整个普通带的命中指数和，$a_*=.03175$，$B_0=.06325$。给定 $x<y$ 后 $z$ 的区间长度不超过
$$
  \min(.37110-y,.49790-3y)-(.37130-2x)
       \le\min(y-.00020,.12660-y)\le.06320=:C_0 .
$$
以此作标记素数加权倒数和的上界。按 [repair (6)](annex/repair.md) 展开八项，对两个命中普通指标的正、负项都保留去对角的
$S(S-a_*)_+/2$，其余项放宽，得到
$$
 \begin{split}
 G &\le15.95\big(TS(S-a_*)_++2B_0 C_0S+B_0^2 T\big)+o(1),\\
 -G&\le15.95\big(C_0 S(S-a_*)_++2B_0 TS+C_0 B_0^2\big)+o(1).
 \end{split}
$$
在 $S+T\le1$ 上用 $10^{-5}$ 分格，两行分别小于 $2.358+o(1)$ 与 $.9804+o(1)$。因此新幅度成立。对照 $1-J+Jw$，差值仅含 $J$ 乘低项，按第 2 节及 repair 第 6 节末尾的存在性论证仍给相同的平均余量。该稿第 3–5 节的大筛只用原指数支撑、固定有界的 $h_s$ 和 $G$，故低模误差 (3) 及原权例外控制沿用；每个窗剔除 $O(X^{.9998})$ 个例外仍可选不同目标。取各见证窗上的 $a_N(p)$，窗外取 1 即得共同乘子。
