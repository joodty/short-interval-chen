# 短区间 Chen 型下界与整数矩形上的四点相关

**专业版 · joodty · v1.2.0 · 2026-12-14 · MIT**

[通俗版 README](README.md) · [本轮综述](PULSE.zh.md) · [推导索引](notes/pulse/README.md) · [Lean 模块索引](MODULES.md) · [复算指南](FORMALIZATION.md) · [讨论 #7481](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7481)

**任务 ID**　`L-goldbach-cut-7c10a347ab9f2a189f5c090a`

**状态**　未证明原题，未提交 Jenkins，未经同行评审。下列候选依赖尚待独立核查的解析估计。使用本仓库时请同时保留假设、窗口范围和例外集的量词。

**独立长区间研究 · 2026-12-16**　[候选指数 $.5258$ 的完整推导索引](notes/smooth_primes/README.md)。平方自由 $q\le x^{.5258-\epsilon}$，$P^+(q)\le x^{5\cdot10^{-13}}$，$(a,q)=1$，所有 $q$ 共用任意 $a=a(x)\in\mathbb Z$，计全部素数。[有理指数版本](notes/smooth_primes/epsilon.md) 把范围扩大至 $q\le x^{957/1820-\epsilon}$，对应 $\eta=\min(\epsilon,4\cdot10^{-5})/(8\cdot 10^7)$。新方法见[剪切格估计 (S4)](notes/smooth_primes/shear.md) 和[连续参数复算](notes/smooth_primes/parameters.md)。这是待独立复核的研究稿，未进入短区间证明。

**English search terms**　Short-interval Chen theorem, Goldbach, prime plus $P_2$, Rosser weights, switching principle, exceptional sets, signed Ramanujan sums, four-corner correlations, Fejér weights, Kuznetsov formula, Voronoi summation, Type III estimates, Lean 4, Mathlib.

## 2026-12-16 · 经典分布层的逐偶数下界与互补因子分格

[四标记证明稿](notes/windows/classical.md) 在 $H\ge N^{0.930},\ AN^{0.930}\le H^2$ 下给出逐偶数候选下界 $C\ge 0.0013\,\mathfrak S(N)H/(\log N)^2$。按 [短窗乘积引理](notes/windows/wide-reflection.md) 和逐格扣款，主项净余 $0.0056978035B$。这条路线不依赖项目自研谱矩。[固定 68 格的对偶证书](notes/windows/wide-dual.md) 说明同一套逐行计价在 $0.925$ 已无法给出正下界，适用范围受权表和反射费率限制。

回到单标记权，记 $h=\log_N H,\ x=\log_N\max(H,R)$。对 [anchor §4](notes/pointwise/anchor.md) 的三素数裸盒 $\mathcal D$，[互补因子分格](notes/windows/hybrid.md) 的纸面估计给出近端 $h\ge0.838$ 时 $T(\mathcal D)\ge-(0.015809+o(1))B$，远端 $h\ge0.87125,\ 0<x-h\le0.037$ 时 $T(\mathcal D)\ge-(0.015650+o(1))B$。此处仍用到项目的两列和部分三列解析推导。两套权重的余量不能相加，原题全和未闭合。

在仓库根目录运行 `python -B notes/windows/verify.py` 可复算十组有限检查。解析推导尚未通过独立审稿或 Lean 核验。详见[本轮目录](notes/windows/README.md)。

## 2026-12-15 · 单标记权的逐偶数下界与三阶抵消

固定每个合格窗口，记 $W=|I|$、$B=\mathfrak S(N)W/\log N$，$T$ 为[原单标记高模数和](notes/pointwise/margin.md)。[分层反射估计](notes/pointwise/layers.md)给出一组新的充分条件。若近端 $T\ge-0.0165B$、远端 $T\ge-0.0171B$，则计数下界常数可取 $10^{-4}$。**两个全和下界均未证出。**

[三阶卷积的符号](notes/pointwise/triple_negative.md)与[合数权的逐点修正](notes/pointwise/leaf_pair.md)用于同一批真实素数。远端按标记指数分四段、筛比上限取 $(9,5,4.3,4)$ 时，[合并稿](notes/pointwise/anchor.md)给出 $T(\mathcal A)>-0.011668B$，包括指定超光滑尾。不同筛比的整组上界不可相加。该稿第 4、5 节还列出一组三素数模数，在 $R\le H$、$h=\log_N H\ge0.866$ 下按所引输入有 $T(\mathcal D)=o(B)$。当 $h=0.817$ 时，所用非对角判据的指数超过 $0.0035$。

[推导与依赖](notes/pointwise/README.md) · [反例压力测试](notes/pointwise/triple_test.md) · [有限复算入口](notes/pointwise/run_all.py) · [复算日志](notes/pointwise/CHECKS.txt)

## 2026-12-15 · 同一分母两种分解与五档反射

[五档稿](notes/attack/five.md) 在 [ArithmeticMix](notes/pulse/ArithmeticMix.md) 的同一权表、$10^{-3}$ 计数阈值下，取直筛层 $.485$、加法低层 $.43$，把旧曲线 $H\ge N^{.817}, AN^{.817}\le H^2$ 的候选例外指数从 $.102$ 降至 $.0915$。若另限 $A+\lfloor H/2\rfloor\le H$，指数为 $.077$。若 $H\ge N^{.87125}$，允许原题全部位置，则指数为 $.12875$。另用 $.4945$ 和另一反射层时，$H\ge N^{.817}$ 全位置的扩展测试给 $.287$。均指每个 $[X,2X)$ 中不同例外偶数个数 $O_\varepsilon(X^{e+\varepsilon})$。

新增解析前提包括 [paired](notes/attack/paired.md) 的双目标估计、[正移位谱变换](notes/attack/translated.md) 和 [Spectrum (S7)](notes/pulse/Spectrum.md)。同时沿用原低模估计、一维筛、[ReflectionMix](notes/pulse/ReflectionMix.md) 的小导子输入与目标四次矩。主项及端点见[有限证书](notes/attack/five_check.py)。这些稿件均待独立复核。

[早期单标记权](notes/attack/paired.md)还给出长窗每个位置盒 $O(\log^4 X)$ 的条件估计。其[位置反例](notes/attack/spacing.md)只允许在素数上删项，说明在这个较弱的假设下不能统一省去 $X/H$ 个位置的费用。反例未满足完整素数输入的要求。

## 2026-12-15 · 固定大素因子后，合并全部小素因子

[projection (5)](notes/attack/projection.md) 直接处理原素数上的整组和。在项目低模分布与一维 Rosser 均值界下，先按 $v_{\ge N^b}=s$ 投影，再用共同的粗糙数指示合并支撑倍数，对误差用两筛联合上界。$s=1,b=.060$ 时覆盖 $L<v\le D$ 内全部这样的 $v$，近、远两端的绝对总偏差分别小于 $.000502B,.00199B$。这一行与其他截点的结果重叠。第 6 节另给一组可以和前一天式 (8) 相加的变截点划分。

[wall23](notes/attack/wall23.md) 说明两种旧的幂节省判据在窄盒上失效。该盒单独的无符号费用见 [projection 第 7 节](notes/attack/projection.md)。这批纸面推导不依赖本仓库新提出的谱矩估计。原题的逐偶数下界仍然开放。

## 2026-12-15 · 共同截点下的合并公式与四素数层

从 [blocks (10)](notes/attack/blocks.md) 开始复核。先按 [direct](notes/attack/direct.md)、[extra](notes/attack/extra.md) 和 [parity](notes/attack/parity.md) 在原素数和上删除符合支撑条件的整族模数。在其余模数上，沿 Dirichlet 卷积代数中的分段线性路径展开 $\log_*U$。二列项、三列项的联合截断分别保留 $e\le ZY$ 和 $e\le Y$。有限恒等式包含等值的因子，逐点消去最大三颗素因子之外的余积 $t\le Y$。

采用 [hyper](notes/attack/hyper.md) 和 [switch](notes/attack/switch.md) 等稿所列输入，可在近端 $d=\log_N v\le.462$、远端 $d\le.4426$ 的实际高模数上取 $Y=1$。远端 $d\le.4225$ 可改取 $Y=N^{.047}$。四素数层的剩余系数是 $-6/M$ 乘以最小素数超过 $Y$ 的指示，$M$ 为素因子重数的阶乘积。[四素数配对](notes/attack/quartet.md) 在部分模数和配对区间上同时给出带符号和的条件性幂节省、逐项绝对和的尺度下界。[均衡分解](notes/attack/balance.md) 再把带符号估计扩展到任意素因子个数，要求指定大小的模数约数及乘积分解。最短窗口的高模数和其他合数仍未全部控制。

这些是研究稿，涉及的解析输入未经完整形式核验。参见[依赖及限制](notes/attack/README.md)与[有限复算输出](notes/attack/CHECKS.txt)。

## 2026-12-15 · 真实筛权的长步长与三因子变换

[本次综述](notes/attack/README.md) · [步长估计](notes/attack/spectral.md) · [卷积对数](notes/attack/identity.md) · [可变截点](notes/attack/adaptive.md) · [三因子稿](notes/attack/cubic.md) · [复算](notes/attack/run_all.py)

在所列谱输入与非共振变换下，实际筛权的自由余因子估计允许步长 $a\le HN^{-.347}$。用 Dirichlet 卷积对数将 $T$ 换成只含最大素因子小于 $X=\max(R^{.34},R/N^{h-.3475})$ 的带符号合数和。另用三变量估计 (T2)，近端 $v\le N^{.429}$、远端 $v\le N^{.4225}$ 的实际高模数可在新余项中消去全部三素数。更高模数与额外乘子仍须估计。以上均为纸面推导，有限脚本没有核验解析输入。

## 2026-12-15 · 固定远端窗口的三轮反例测试

[研究报告与复算方法](notes/barrier/README.md) · [有限余类模型](notes/barrier/certificate.py) · [约数恒等式检查](notes/barrier/composite.py) · [运行输出](notes/barrier/RESULTS.txt) · [原始改权构造](PROGRESS-2026-12-14.zh.md#L1734-L1870)

固定 $I$ 和被检查的 $F_N$。在真实素数上改变权重，除特殊的 $Pqr$ 倍数外，指定余类上的总变化仍可很小，典型目标的负偏差却超过 $0.00964B$。独立的有限单位余类测试在 $N=2^{300}$ 给出至少 $2.1113$ 倍预算的损失。后者只模拟所需的矩。

权的方差能检出改权，平移输入能消去移动干扰，却留下一种冻结干扰。合数约数恒等式对两者均能精确恢复真信号。**接力点在报告式 (7)**。需要对每个偶数控制外部素数和。仅 $k=2$ 就含同型相关，允许不同 $k$ 间抵消。真实输入的逐目标下界仍未证明。

### 接续研究 · 单侧 Möbius 和与公因子分组

[逐目标比较和复算索引](notes/barrier/HANDOFF.md) · [非负合数权](notes/barrier/uniform.md) · [分离系数](notes/barrier/separated.md) · [最小标记推导](notes/barrier/boxes.md) · [三素数障碍](notes/barrier/central.md)

式 (7) 留下的短乘子现可整体换去。另一条逐点恒等式将 $T$ 归约到单侧 Möbius 和的一半，误差 $O_A(W/\log^A N)$。在最小标记版本中，特定公因子条件允许删去两组受限的有序分解。仍需对其余部分证明 $\mathcal B\ge-(.0094-\epsilon)B$。最短远端窗口里，测试 $pqr\in I$、$1/5<\log_R p<\log_R q<1/3$ 和 $.444<\log_R(pq)<.556$ 时，公因子界即使放宽参数也不能给出所需节省。以上为纸面推导，未作 Lean 核验。

## 目标和量词

是否存在固定 $c>0$ 和 $N_0$，使每个偶数 $N\ge N_0$ 与所有满足下式的自然数 $A,H$ 都有同一常数的下界？

$$
 2A\le N,\qquad A+H\le N,\qquad H\ge N^{0.817},\qquad
 (A=0\ \lor\ H\ge N^{0.87125}).
$$

置 $l=A+\lfloor H/4\rfloor$，$R=A+\lfloor H/2\rfloor$。所求为

$$
 \#\{p\in(l,R]:p\text{ prime},\ 1\le\Omega(N-p)\le2\}
 \ \ge\ c\,\mathfrak S(N)\frac H{\log^2N}.
$$

$\Omega$ 按重数计。[归一化](notes/pulse/ArithmeticMix.md)取
$\mathfrak S(N)=\prod_{p>2}(1-(p-1)^{-2})\prod_{p\mid N,\,p>2}(p-1)/(p-2)$，两个乘积均遍历素数。容许任意固定有限集中的例外只需调整 $N_0$。每个二进区间都容许个别例外则不够。

## 三条可分别复核的推导

| 方向 | 当前推导的结论与范围 | 仍需证明或复核 |
|---|---|---|
| [逐个偶数](notes/pulse/HB.md) | 148 项权，$H\ge N^{0.858},\ AN^{0.858}\le H^2$，候选 $c=10^{-4}$。由 $2A\le N$ 可得全位置充分指数 0.929 | [高模数分离](notes/pulse/ArithmeticSplit.md)、[谱矩 (S7)](notes/pulse/Spectrum.md)、[反射变换](notes/pulse/ReflectionDual.md)、[三平滑相关](notes/pulse/Triple.md)、低导子与一致余项 |
| [控制例外集](notes/pulse/ArithmeticMix.md) | 另一张 144 项权表，$X\le N<2X$，$H\ge N^{0.817},\ AN^{0.817}\le H^2$。候选 $c=10^{-3}$，不同例外 $N$ 的个数至多 $O_\varepsilon(X^{0.102+\varepsilon})$ | [直筛](notes/pulse/SoloDirect.md)和[反射](notes/pulse/ReflectionMix.md)的分析输入、其余位置与孤立例外 |
| [排除单个失败](notes/pulse/Conductors.md) | 原项目将失败归约为两层大量移位上的强正相关。公开引理检查了两层密度到正部和的计算 | 真实筛权的短区间有符号和上界，或[三角权路线](notes/pulse/Fejer.md)中的局部矩阵估计 |

三条线的起点均为合法窗口。第一行所得范围仍比目标窄。第二行的 0.102 约束例外集大小，不能拿来替换长度指数或与第一行的扣款拼接。旧项目的分析输入和 GRH 相关前提仍需逐项保留，见[原稿第 11 节](PAPER.zh.md)与[复核说明](FORMALIZATION.md)。

### 先查这两个数字

1. 逐目标稿每大格 2048 段时，直筛下界 $4.61179686012500$ 减去扣款上界 $4.61078006105261$，得 $+0.00101679907239$。单位为 $\mathfrak S(N)(R-l)/\log N$。同样的 0.858 参数在 1024 段时仅给出负下界。加密后的有限求积仍无法检查所有渐近误差。参见[主项表与计算方向](notes/pulse/HB.md)。
2. 在 0.817 端点，若要求同一连续参数覆盖与筛价，[反向估计](notes/pulse/Ceiling.md)给出直筛层 $D\le0.4403125$。把它放宽到 0.452，再免去四至十六因子扣款，净值上界仍为 $-0.00012377956448$。这只排除了特定权表和估计的组合。更换权表或绕开最坏参数盒仍值得尝试。

### 一个可供接力的明确问题

设 $U=\lfloor N^{0.203}\rfloor$，用[四角稿](notes/pulse/Conductors.md)的带符号筛函数构造 $M_{ij}$，定义

$$
 C(h,g)=\sum_{i,j} M_{ij}M_{i,j+h}M_{i+g,j}M_{i+g,j+h}.
$$

原项目中充分大的失败目标满足 $\frac1{U^2}\sum_{h,g=1}^U\max(C(h,g),0)>8\kappa^2 H/(9\log^{200}N)$。其中 $\kappa$ 及密度来源见[本轮综述第 3 节](PULSE.zh.md)。公开的 [`ChenPulse.MeanBridge.mean_200`](lean/ShortIntervalChenPulseMeanBridge.lean) 接收两层计数为前提。若能对每个合法窗口把上述正部平均压到 $O(H/\log^{201}N)$，即可排除这些失败目标。简单的带符号平均不足以控制正部。另见[保留三角权的独立推导](notes/pulse/Fejer.md)，其中算子范数上界尚未证明。

## 复算入口

在仓库根目录执行以下命令。Lean 4.36.0 和 Mathlib 的版本已锁定，Python 3.10+ 只需标准库。更多命令及检查范围见 [FORMALIZATION.md](FORMALIZATION.md)。

~~~sh
lake exe cache get
lake build ChenPulse
python -B certificates/pulse/Chen-20261214-PulseHB.py 858 4
python -B certificates/pulse/Chen-20261214-PulseCeiling.py
python -B certificates/pulse/verify_chen_pulse.py
~~~

- [`modules.json`](modules.json) 提供模块名、声明、导入及 SHA-256。[Lean 独立编译记录](verification/pulse.txt)仅覆盖本版新增文件和所需的公开依赖。
- [35 组本轮运行](certificates/pulse/Chen-20261214-Pulse-numbers.txt)和[14 组前一轮运行](certificates/pulse/Chen-20261214-Solo-numbers.txt)列出参数、源文件哈希与输出。运行成功不消除未证的解析假设。

## 版本衔接

从 [v1.1.0](RESULTS.zh.md) 到[中间研究稿](notes/pulse/Solo.md)再到[本版](PULSE.zh.md)，原点窗口候选依次为 0.9145、0.898、0.858，一般位置充分指数依次为 0.95725、0.949、0.929。下列较早结果单独列示，以免将候选当成已经证明的范围。

> **更正**　旧稿第 4 节式 (1) 对每个局部矩形要求的抵消过强。[反例及逐项检查](notes/rectangle.md) 解释了原因。这个反例不涉及原题的真伪。旧版 PDF 未收入更正，请结合本页阅读。

## v1.1.0 的研究与更正

| 关注的问题 | 复核入口 |
|---|---|
| 在原题长度上能把例外集缩小到什么程度 | [六次矩推导](notes/both.md) 给出原点 0.140、全窗口 0.2045 的纸面候选，较易形式化的另一版为 0.140、0.2046 |
| 对每个偶数都成立时能否缩短窗口 | [完整短边稿](notes/9145.md) 探索 0.9145 和 0.95725 两个候选长度，仍需要检查高模数估计 |
| 哪些权重调整无法填补缺口 | [对偶障碍稿](notes/obstruction.md) 研究给定费用下的单因子和多因子非负扣分 |
| 如何复用计算 | [35 个新增模块](MODULES.md) 与 [5 个数值程序](FORMALIZATION.md) |

这些候选结果尚未整体形式化。下表保留的是旧稿在原项目环境下的结果，涉及的分析输入及 GRH 相关说明见[旧稿第 11 节](PAPER.zh.md)和[复核说明](FORMALIZATION.md)。

## 已有阶段结果

设 $L=A+\lfloor H/4\rfloor$，$R=A+\lfloor H/2\rfloor$。目标是在 $(L,R]$ 内给出数量级为 $\mathfrak S(N)H/\log^2 N$ 的下界。下表概括项目环境中得到的范围，完整假设、常数和分析输入见论文。

| 长度条件 | 覆盖情况 |
|---|---|
| $H\ge N^{0.94711}$ 且 $RN^{0.94711}\le H^2$ | 逐个充分大偶数 |
| $H\ge N^{0.97356}$ | 任意合法起点，逐个充分大偶数 |
| $A=0$，$H\ge N^{0.817}$ | 统一例外集的计数为 $O_\rho(X^\rho)$，任意固定 $\rho>0.175$ |
| 原题的全部合法窗口 | 统一例外集的计数为 $O_\rho(X^\rho)$，任意固定 $\rho>0.25462$ |

例外集按 $N<X$ 计。集合外同一偶数的所有相应窗口同时成立。集合内可能仍有好偶数。把例外集排除干净是未解决的部分。

## 资料与引用

- [v1.2.0 研究指南](PULSE.zh.md) · [推导索引](notes/pulse/README.md) · [合作分工](README.md#这项研究是谁在做)

- [v1.0 研究正文及更正](PAPER.zh.md) · [历史版 PDF](Chen-intervals-zh.pdf) · [研究历程](HISTORY.zh.md) · [早期筛权附录](WEIGHTS.zh.md)
- [v1.1.0 研究指南](RESULTS.zh.md) · [十份推导笔记](notes) · [复算程序](certificates) · [核验摘录](verification)

建议引用 **joodty（2026），《短区间 Chen 型下界与整数矩形上的四点相关》，研究笔记 v1.2.0**。请附[仓库链接](https://github.com/joodty/short-interval-chen)及所用的版本、小节或文件名。引用信息见 [CITATION.cff](CITATION.cff)。

原创代码与文稿按 [MIT 许可证](LICENSE) 发布。复制或分发全部或实质部分时，请保留版权和许可声明。学术引用是作者的请求，不额外改变 MIT 条款。外部依赖的权利归其各自作者。研究、形式化与写作使用了 AI 辅助，包括 OpenAI Codex。
