# 逐个偶数的 0.858 候选与孤立例外

**joodty · 2026 年 12 月 14 日 · v1.2.0 · MIT**

[项目首页](README.md) · [推导索引](notes/pulse/README.md) · [复算方法](FORMALIZATION.md) · [原题讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7481)

任务 **L-goldbach-cut-7c10a347ab9f2a189f5c090a**。接续[上轮记录](notes/pulse/Solo.md)。本版公开研究推导、数值检验与可单独编译的通用引理。原项目中的证明依赖和假设见[复核说明](FORMALIZATION.md)。尚未提交 Jenkins。

## 结论

**已经得到更短窗口的候选论证，原题仍未完成。** 最重要的区别在于能否排除单个偶数成为例外，以及哪些步骤真的由 Lean 检查过。

| 研究对象 | 上一轮 | 本轮 | 核验范围 |
|---|---:|---:|---|
| 从原点开始，要求逐个偶数成立的窗口指数 | 0.898 | **0.858** | 解析稿，几何和有向数值复算 |
| 任意合法位置，要求逐个偶数成立的充分长度指数 | 0.949 | **0.929** | 同一解析稿的推论 |
| 在 $H\ge N^{0.817},\ AN^{0.817}\le H^2$ 内的例外个数指数 | 0.1174 | **0.102** | 另一份解析稿，仍容许孤立例外 |
| 对失败偶数的必要条件 | 一层非零移位，仍有素数权 | **两层大量非零移位，均去掉素数权** | 原项目中检查过的必要条件 |

这些指数衡量窗口长度或例外数量。窗口指数越低，能处理的区间越短。例外个数指数越低，最多可能失败的偶数越少。即使只剩 $O_\epsilon(X^\epsilon)$ 个例外，也未必没有例外。

作为比较，[上一公开版](RESULTS.zh.md)的原点和一般位置候选分别为 0.9145 和 0.95725，原点例外指数候选为 0.140。表中“上一轮”一列取其后的[单目标研究稿](notes/pulse/Solo.md)。新稿不改动[已有阶段结果](README.technical.md#已有阶段结果)的证明范围。

## 1　具体要数什么

对充分大的偶数 $N$，$2A\le N$，$A+H\le N$。记 $l=A+\lfloor H/4\rfloor,\ R=A+\lfloor H/2\rfloor$。要在 $(l,R]$ 中找到至少
$$
c\mathfrak S(N)H/\log^2N
$$
个素数 $p$，满足 $1\le\Omega(N-p)\le2$。例如乘积为 $q^2$ 时计两个素因子。原题要求 $H\ge N^{0.817}$，并且 $A=0$ 或 $H\ge N^{0.87125}$。只有小于等于两个素因子的下界才是所求，不能把模数层、几乎所有偶数的估计或某段代码的通过混作原题验收。

## 2　逐个偶数的候选方案

[联合研究稿及复算方法](notes/pulse/HB.md)取 $H\ge N^{0.858},\ AN^{0.858}\le H^2$。在其解析前提下，常数可取 $10^{-4}$。其中三项改动直接影响最后的价格。

1. [谱矩 (S7)](notes/pulse/Spectrum.md)把两列 Hecke 和合并，保留第一列的稀疏性。[平方自由层](notes/pulse/Lift.md)与[尖点反演](notes/pulse/ReflectionDual.md)使第二列在需要时换成较短的对偶和。[非共振分尺度](notes/pulse/ReflectionWindow.md)保留了直筛已经得到的一份实相位节省。
2. [直筛的补充约数](notes/pulse/ArithmeticAugment.md)允许重新分配同一模数上的小因子。两次平方都需要的部分可以重复释放。[实际有限集合的选择](lean/ShortIntervalChenPulseSupply.lean)及[调整后的质量恒等式](lean/ShortIntervalChenPulseAugment.lean)通过了本地 Lean 检查。
3. [反射的跨轴分组](notes/pulse/ReflectionHB.md)在高模数部分拆开各条素数轴，再统一分组。原有 334 个三因子档中，有 121 档能用这个方法降低扣款。[实际加权参数](lean/ShortIntervalChenPulseHBcover.lean)和[独立标量复核](lean/ShortIntervalChenPulseReflectionHB.lean)覆盖整个 $[0.858,0.859]$ 的反射分段，未断言整个区间的直筛数值都已复算。

同一张 148 项表、四倍网格下，直筛下界为 $4.61179686012500$，总扣款上界为 $4.61078006105261$，净下界 **$0.00101679907239$**。单位为 $\mathfrak S(N)(R-l)/\log N$，不是概率。双倍网格尚不能判定正值。独立检查覆盖了 712502 个高层组和 22519 个低层组。余量很小，尤其需要核对筛的主项常数和所有余项的一致性。

**未核验的范围**包括高模数分离、Kuznetsov 与 Voronoi 的完整变换、谱大筛与三平滑相关估计在实际筛和中的合成、低导子分布和全局渐近误差。即使这些论证逐行成立，窗口仍未缩到任务要求。

[反向数值检验](notes/pulse/Ceiling.md)解释了为什么不宜继续微调。同样的连续参数覆盖在 $0.817$ 端点只允许直筛层至多 $0.4403125$。即使人为放到 $0.452$，同时把所有四至十六因子扣款免去，给三因子最优惠的统一价格，这张表的净值上界仍为负。该判断只约束这里的权和估计。若要继续，应优先找出能够避开最坏三平滑盒的分解，或者改变反射定价与权表。

## 3　单个例外留下的四角相关

沿用[单目标稿](notes/pulse/Solo.md)的定义，若一个合法偶数在 $c=10^{-4}$ 下失败，考虑有符号的 Ramanujan 和 $F$ 以及 $M_{ij}=1_{l<ij\le R}F(ij)$，指标取 $i,j>\lfloor l^{1/3}\rfloor$，上界及截断见[四角稿](notes/pulse/Conductors.md)。写
$$
 C(h,g)=\sum_{i,j} M_{ij}M_{i,j+h}M_{i+g,j}M_{i+g,j+h}.
$$
原项目的 `swarm` 证明在 $[1,\lfloor N^{0.203}\rfloor]$ 中有超过 $N^{0.2}$ 个 $h$，每个这样的 $h$ 又有超过 $N^{0.2}$ 个同范围的 $g$，使
$$
 C(h,g)>8\kappa^2 H/\log^{17}N,\qquad \kappa=C_0^2/5529600000.
$$
这仅是失败的必要条件。它把一个孤立偶数转化为很多移位上的同号偏差。反向的 erase_obstructions 允许按行扔掉少量移位，再给剩余项作统一上界。上轮依赖的对角项估计（项目模块 `PulseDiagonal`）已补齐。

[导子尾项](notes/pulse/Conductors.md)给出一种去掉严重重合模数的纸面估计。[完整周期零均值](lean/ShortIntervalChenPulsePrimitive.lean)已经过 Lean 检查。现实中的求和长度小于一个周期，仍缺[四角稿式 (6)](notes/pulse/Conductors.md)中的不完整有符号和估计。[放宽相位后的模型](notes/pulse/DirectMirrorPlus.md)表明去掉共同分子结构会失去必要信息。

### 一个只要求平均上界的充分条件

原项目的 `mean_failure` 与 `mean_suffices` 把差集计数保留到对数精度。令 $U=\lfloor N^{0.203}\rfloor$。任一充分大的失败目标必须满足
$$
  \frac{1}{U^2}\sum_{h=1}^U\sum_{g=1}^U\max(C(h,g),0)
     >\frac{8\kappa^2 H}{9(\log N)^{200}} .
$$
证明中第一层移位至少占 $1/(3\log^{29} N)$，第二层至少占 $1/(3\log^{154}N)$，强相关还带 $\log^{-17}N$。三项相乘给出 200。因而只须控制移位矩形的正部平均。例如，能对每一个合法窗口把左边做到 $O(H/\log^{201}N)$，就足以排除孤立例外。一阶带符号均值会让正负项抵消，不能据此代替正部平均。这个充分条件在原项目中已形式化，所需的平均上界仍未建立。公开版另给出[独立的有限求和引理](lean/ShortIntervalChenPulseMeanBridge.lean)，它从两层计数假设推导正部和下界。它本身不证明这些计数假设。

[保留两次移位符号的补充稿](notes/pulse/Fejer.md)回到取差集之前，把两次平均放在一起。纸面上可改为带三角权的有符号平均，只需争取比 $H/\log^{17}N$ 更小的上界。该稿最后给出一个等价展开，尝试估计局部矩阵的最大奇异值。尚未得到所需抵消。

## 4　在 0.817 保留例外

[四标记和三档反射稿](notes/pulse/ArithmeticMix.md)在 $X\le N<2X$ 且 $H\ge N^{0.817}, AN^{0.817}\le H^2$ 的条件下，将纸面候选例外数降至 $O_\epsilon(X^{0.102+\epsilon})$，对应主项净值至少 $0.01611474548863$。这里用的是另一张权表。该位置条件也未覆盖全部远端目标。它无法替代上一节所需的逐点排除。

## 5　如何复核

先看[联合计算中的三列数值](notes/pulse/HB.md)和[同一套权的反向限制](notes/pulse/Ceiling.md)。[程序与输出](certificates/pulse/Chen-20261214-Pulse-numbers.txt)列有本轮 35 组运行记录，另可复现[前一轮的 14 组记录](certificates/pulse/Chen-20261214-Solo-numbers.txt)。Python 只检查所列的有限计算。公开的 Lean 文件和原项目的局部验证，分别见下表。

| 范围 | 核查的内容 | 尚不覆盖 |
|---|---|---|
| [公开工具](MODULES.md)与[独立编译记录](verification/pulse.txt) | 25 个本轮模块、一个复用的尺度模块和一个独立的正部和引理 | 原任务专用推导、全部解析估计 |
| 原项目的增量编译 | 本轮 37 个模块，107 处公理检查输出，仅见标准公理 | 全历史依赖重建、原题核验和同行评审 |

带“项目模块”的引用只用于说明原项目中检查到哪一步。完整任务文件未随研究笔记发布。复算命令、编译环境和依赖范围见[复核说明](FORMALIZATION.md)。

历史比较可读 [0.870 的三平滑组装](notes/pulse/Adaptive.md)、[0.865 的第二频率变换](notes/pulse/ArithmeticVoronoi.md)、[0.860 的新权表](notes/pulse/Arithmetic860.md)。额外的[余积差分](notes/pulse/DirectTypeIII.md)和[空标记分组](notes/pulse/DirectBalanced.md)没有计入最后的净下界。
