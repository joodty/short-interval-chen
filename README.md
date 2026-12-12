# 短区间 Chen 型下界与整数矩形上的四点相关

**joodty · 研究笔记 v1.0 · 2026-12-12 · MIT**

[读论文](PAPER.zh.md)　·　[下载 11 页 PDF](Chen-intervals-zh.pdf)　·　[研究历程与失败路线](HISTORY.zh.md)　·　[筛权附录](WEIGHTS.zh.md)　·　[Lean 工具与复核](FORMALIZATION.md)　·　[原讨论 #7481](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7481)

能否让每一个充分大的偶数 $N$ 都写成很多个 $p+(N-p)$，其中素数 $p$ 落在指定短区间，$N-p$ 是素数或两个素数的积？

**完整问题仍然开放。** 这里整理针对 [Goldbach 研究任务](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7481) `L-goldbach-cut-7c10a347ab9f2a189f5c090a` 的部分结果、一个待证的四点上界和可独立使用的 Lean 工具。没有提交 Jenkins，本文没有经过同行评审。

## 从哪里读起

| 想了解什么 | 建议入口 |
|---|---|
| 为什么 0.817 和 0.175 不能相减 | 论文第 1–2 节 |
| 哪些结果对每个偶数都成立 | 论文第 2 节和[阶段记录](HISTORY.zh.md) |
| 想直接尝试剩余估计 | 论文第 4 节的式 (1)，再看第 5 节的量词 |
| 如何从素数和得到连续整数上的四点和 | 论文第 6–9 节 |
| 如何在 Lean 中去重合、算行列式和做 Cauchy 估计 | [核心源码](FORMALIZATION.md) |

设 $L=A+\lfloor H/4\rfloor$，$R=A+\lfloor H/2\rfloor$。目标是在 $(L,R]$ 内给出数量级为 $\mathfrak S(N)H/\log^2 N$ 的下界。下表概括项目环境中得到的范围，完整假设、常数和分析输入见论文。

| 长度条件 | 覆盖情况 |
|---|---|
| $H\ge N^{0.94711}$ 且 $RN^{0.94711}\le H^2$ | 逐个充分大偶数 |
| $H\ge N^{0.97356}$ | 任意合法起点，逐个充分大偶数 |
| $A=0$，$H\ge N^{0.817}$ | 统一例外集的计数为 $O_\rho(X^\rho)$，任意固定 $\rho>0.175$ |
| 原题的全部合法窗口 | 统一例外集的计数为 $O_\rho(X^\rho)$，任意固定 $\rho>0.25462$ |

例外集按 $N<X$ 计。集合外同一偶数的所有相应窗口同时成立。集合内可能仍有好偶数。把例外集排除干净是未解决的部分。

## 给接手者

第 4 节的上界若能成立，就足以推出原下界。另一个可能更省力的目标是排除**同一组模数、同一尺度、许多不相交的长区间**同时异常。个别坏矩形与这一目标相容。请保留局部因子的正负号、互素条件和四种重合限制。

公开源码包含 [7 个核心模块和 166 个辅助模块](MODULES.md)，另有[有理数证书](certificates/triple_dual.py)。核心模块使用 Lean 4.36.0 与固定版本 Mathlib 单独编译复核。辅助模块附原始研究过程的核验范围说明。完整任务证明及依赖研究台专用环境的推导链不在本仓库内。请勿将本仓库作为已通过权威核验的整题证明引用。

## 引用与许可

引用建议为 **joodty（2026），《短区间 Chen 型下界与整数矩形上的四点相关》，研究笔记 v1.0**。请附[本仓库链接](https://github.com/joodty/short-interval-chen)，复用代码时也欢迎注明文件名和提交号。GitHub 可通过 [CITATION.cff](CITATION.cff) 导出引用。

原创代码与随附文档按 [MIT 许可证](LICENSE) 发布。复制或分发全部或实质部分时，请保留版权和许可声明。学术引用是作者的请求，不额外改变 MIT 条款。外部依赖的权利归其各自作者。研究、形式化与写作使用了 AI 辅助，包括 OpenAI Codex。

---

**English summary.** This research note studies the number of primes $p$ in a prescribed short interval for which $N-p$ has at most two prime factors, counted with multiplicity. It reports project-local partial results and a sufficient signed four-point estimate on integer rectangles. **The uniform two-factor bound at the target lengths remains unproved.** See [Section 4 of the paper](PAPER.zh.md) for the open estimate and [the Lean guide](FORMALIZATION.md) for reusable, Mathlib-only components.
