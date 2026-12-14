# 短区间 Chen 型下界与整数矩形上的四点相关

**joodty · 研究笔记 v1.1.0 · 2026-12-14 · MIT**

[本次研究与更正](RESULTS.zh.md) · [双侧例外与六次矩](notes/both.md) · [Lean 工具与复核](FORMALIZATION.md) · [源码索引](MODULES.md) · [讨论 #7481](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7481)

能否让每一个充分大的偶数 $N$ 都写成很多个 $p+(N-p)$，其中素数 $p$ 落在指定短区间，$N-p$ 是素数或两个素数的积？

**在目标长度上仍未证明对每个偶数成立。** 这里是针对任务 `L-goldbach-cut-7c10a347ab9f2a189f5c090a` 的研究笔记和可独立使用的工具。没有提交 Jenkins，也未经同行评审。

> **更正**　旧稿第 4 节式 (1) 对每个局部矩形要求的抵消过强。[反例及逐项检查](notes/rectangle.md) 解释了原因。这个反例不涉及原题的真伪。旧版 PDF 未收入更正，请结合本页阅读。

## 本次修订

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

- [v1.0 研究正文及更正](PAPER.zh.md) · [历史版 PDF](Chen-intervals-zh.pdf) · [研究历程](HISTORY.zh.md) · [早期筛权附录](WEIGHTS.zh.md)
- [v1.1.0 研究指南](RESULTS.zh.md) · [十份推导笔记](notes) · [复算程序](certificates) · [核验摘录](verification)

建议引用 **joodty（2026），《短区间 Chen 型下界与整数矩形上的四点相关》，研究笔记 v1.1.0**。请附[仓库链接](https://github.com/joodty/short-interval-chen)及所用的版本、小节或文件名。引用信息见 [CITATION.cff](CITATION.cff)。

原创代码与文稿按 [MIT 许可证](LICENSE) 发布。复制或分发全部或实质部分时，请保留版权和许可声明。学术引用是作者的请求，不额外改变 MIT 条款。外部依赖的权利归其各自作者。研究、形式化与写作使用了 AI 辅助，包括 OpenAI Codex。

**English summary.** The short-interval prime plus almost-prime lower bound remains open at the requested lengths. Version 1.1.0 records a counterexample to the local premise of Section 4 of the earlier note, a proposed sixth-moment method for exceptional sets, and a limitation of a specified marking model. The new analytic estimates remain provisional. See the [verification guide](FORMALIZATION.md) for the standalone Lean modules and rational checks.
