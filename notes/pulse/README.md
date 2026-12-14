# 推导索引

[本版综述](../../PULSE.zh.md) · [数值程序](../../certificates/pulse) · [复算说明](../../FORMALIZATION.md)

若只读三篇，先读 [0.858 的合并计算](HB.md)，然后对照 [0.817 的反向限制](Ceiling.md)，最后看[为什么要保留两次移位的符号](Fejer.md)。要核对 0.102，单独读[另一套权的例外估计](ArithmeticMix.md)。

各稿保留当时的局部编号和参数。不同权表、不同窗口和不同例外口径的结果不能拼接。文中“已编译”有时指原项目的局部检查，可独立复核的文件以[公开索引](../../MODULES.md)为准。标有“项目模块”的内容只说明推导出处。文中给出的 Python 命令默认在 [certificates/pulse](../../certificates/pulse) 内执行。

## 从端点与障碍开始

- [短区间 Chen 型下界的逐目标尝试，窗口指数 0.858](HB.md)
- [为什么同一套 148 项权不能直接推到 0.817](Ceiling.md)
- [四个标记与三档反射的例外曲线](ArithmeticMix.md)
- [四角乘积的导子与重合尾项](Conductors.md)
- [同时保留两次移位的符号](Fejer.md)

## 直筛与谱估计

- [高模数带符号和的模因子分离与第二次平方的颜色约束](ArithmeticSplit.md)
- [变动大整数的 Kuznetsov 谱矩](Spectrum.md)
- [释放共同模数时保留平方自由层](Lift.md)
- [直筛的非共振谱估计](Detuned.md)
- [三个平滑因子同时变换后，在模数因子和余积上求相关](Triple.md)
- [谱矩、双平方与直接窗的独立核对](DirectKuz.md)
- [逐目标 0.865 参数交叉复算与改层价格的下界](DirectVoronoi.md)
- [四标记直筛中的分离与例外指数](DirectMarks.md)
- [用原模数中的小约数补齐两次平方所需的因子](ArithmeticAugment.md)

## 反射与模数分组

- [逐目标双线性估计中的单变量完成](Reflection.md)
- [反射侧的带符号估计与共振 Kuznetsov 变换](ReflectionKuz.md)
- [变换第二个谱系数的长度](ReflectionDual.md)
- [四标记的多素因子反射，按最小格号选择筛层](ReflectionMix.md)
- [直筛各尺度的实相位余量与四分之三分组](ReflectionWindow.md)
- [反射正分格内先展开各素数轴，再统一分组](ReflectionHB.md)

## 参数演变与交叉检查

- [直接完成与多素因子分组下的逐目标 0.895 窗口](Arithmetic895.md)
- [对逐个偶数的 0.895 候选作独立复核](Direct895.md)
- [在直筛与反射同时使用谱估计的逐目标窗口](Arithmetic885.md)
- [逐个偶数的候选窗口降到 0.870](Adaptive.md)
- [逐目标 0.870 的直筛参数复算](ArithmeticAudit.md)
- [反射的前两个筛因子单独降层](ArithmeticSwitch.md)
- [在逐目标窗口中使用变换后的第二个谱系数](ArithmeticVoronoi.md)
- [从普通素因子中删去一项，并在两个乘积尺度之间插值](ArithmeticWindow.md)
- [逐目标 0.860 窗口的 148 项四标记证书](Arithmetic860.md)

## 未计入主项的探索和反例模型

- [将单份释放的三分之二上界降到 0.64](DirectBalanced.md)
- [三平滑变量完成后，对余积再做算术差分](DirectTypeIII.md)
- [同分母相位一旦放开，短移位与矩形能同时出现](DirectMirror.md)
- [每一对短移位都可留下正矩形和](DirectMirrorPlus.md)

## 前一轮的必要条件、例外集和起始参数

- [一个偶数的失败必须留下什么痕迹](Solo.md)
- [单个偶数中的带符号标记与第二次移位](SoloArithmetic.md)
- [以四个标记处理逐个偶数的 0.900 窗口](SoloArithmetic900.md)
- [0.817 端点对这张四标记表的要求](SoloArithmeticBarrier.md)
- [四标记与例外曲线的条件预算](SoloArithmeticMix.md)
- [短区间 Chen 型下界的带符号直筛估计](SoloDirect.md)
- [单目标 Gram 相关的周期主项与短周期剔除](SoloPeriod-review.md)
- [0.1174 曲线的反射侧复核与离散证明](SoloReflection.md)
- [原窗口及反射窗口的三次约数矩与加权对角](SoloMoments.md)
- [一个孤立目标的检验模型](SoloDirect-model.md)
- [四标记单目标方案的独立复核](SoloDirect-review900.md)
- [0.906 与 0.908 单目标方案的独立复核](SoloDirect-review.md)
- [反射中心的局部计数与原点曲线的较短窗口](HourPairs.md)
- [带符号交叉估计复核，改用短后缀和分档频率](HourPairs-cross.md)
- [低导子统一估计与三素数总量](HourPairs-low.md)
