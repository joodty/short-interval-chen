# Lean 工具与复核说明

本仓库发布可独立于研究台任务使用的工具。原项目中涉及任务专用声明、专用分析输入和未验收证明的文件留在原环境。这里没有任务提交文件、认领资料、编译二进制或上游仓库的副本。

**English.** Use Lean 4.36.0 with the Mathlib revision below. The default target is the seven-module core. Build the 27-module v1.2.0 supplement with `lake build ChenPulse`. The previous supplement is ChenAster. The archive is optional. These tools do not reproduce the entire project-specific reduction or establish the final lower bound.

## 环境

- Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。
- Mathlib 固定在 [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。
- 工具只导入 Mathlib 或本仓库里的其他模块。每个文件保留原模块名与命名空间，便于按已有推导定位。`ShortIntervalChenPrismTools` 将三个源文件里能脱离原任务的通用引理放在一起。

已安装 elan 的读者可按以下方式使用固定版本。首次使用需要下载工具链和 Mathlib 依赖。

```sh
git clone https://github.com/joodty/short-interval-chen.git
cd short-interval-chen
git checkout v1.2.0
lake env lean --version
lake exe cache get
lake build ChenCore
```

要直接检查一个只导入 Mathlib 的文件，可运行 `lake env lean lean/ShortIntervalChenPrismMinor.lean`。可选的 `lake build ChenArchive` 涉及较多求积表和有限计算。保持现有锁文件即可，无需更新依赖。

## v1.2.0 的复核范围

[研究综述](PULSE.zh.md) · [专业版 README](README.technical.md) · [本版文件索引](MODULES.md) · [退出码、公理与源文件摘要](verification/pulse.txt)

在仓库根目录执行 `lake build ChenPulse` 可编译这组模块。版本发布前，使用锁定的 Lean 编译器与既有 Mathlib 包缓存，在独立输出目录逐文件编译了新增 27 个模块和 3 个已有公开依赖。新增文件的 94 条公理输出仅涉及 Lean 的标准公理。未对历史库做全量重建。

- 25 个本轮文件可单独脱离原项目使用。其中 [Shear](lean/ShortIntervalChenPulseShear.lean) 自带所需的约数不等式，另复用一个早期的[尺度模块](lean/ShortIntervalChenHourPairsScale.lean)。
- 第 27 个文件是本版专门提取的 [MeanBridge](lean/ShortIntervalChenPulseMeanBridge.lean)。给定两层移位计数，它推出正部和下界。原项目中从单个失败到这两个计数的任务专用模块未收录。
- [HBcover](lean/ShortIntervalChenPulseHBcover.lean) 检查反射分组的参数适用范围。[Transfer](lean/ShortIntervalChenPulseTransfer.lean) 明列所需的谱估计前提。[Ceiling](lean/ShortIntervalChenPulseCeiling.lean) 在给定数值输入下检查部分代数限制，0.452 的有向求积由 Python 处理。

以下命令都在仓库根目录执行。使用 Python 3.10 或以上版本及标准库，保留断言，不加 `-O`。只需主结果可先跑前三行。

~~~sh
python -B certificates/pulse/Chen-20261214-PulseHB.py 858 4
python -B certificates/pulse/Chen-20261214-PulseDirectWindow.py 858000 4
python -B certificates/pulse/Chen-20261214-PulseCeiling.py
python -B certificates/pulse/verify_chen_pulse.py
python -B certificates/pulse/verify_chen_solo.py
python -B certificates/pulse/check_fejer.py
~~~

| 输入输出 | 覆盖范围 |
|---|---|
| [本轮记录](certificates/pulse/Chen-20261214-Pulse-numbers.txt) | 25 个可执行程序，另有 3 个输入脚本，35 组参数 |
| [前一轮记录](certificates/pulse/Chen-20261214-Solo-numbers.txt) | 10 个可执行程序，另有 1 个输入脚本，14 组参数 |
| [三角权测试](certificates/pulse/check_fejer.py) | 168 个小整数矩阵，核对有限展开与覆盖次数 |
| [三项背景计算](certificates/pulse/pairs.txt) | 早期配对计算，按记录中的文件名单独运行 |

两份重跑程序在临时目录复制所需文件，比对 SHA-256 和逐次输出。散列基于本版 UTF-8、LF 源文件。前一轮的反射程序移除了仅适用于原工程的日志检查。少量浮点样例可能受平台数学库影响，主项应核对有向整数界。运行成功只说明所列有限计算可复现。

## v1.1.0 的复核范围

新增 35 个模块。可用 `lake build ChenAster` 编译这一组，默认的 ChenCore 目标不变。版本检查使用固定的编译器、Mathlib 及其依赖，另建空的输出目录，依次编译复用的 NovaVaughan 与本次 35 个模块。见[退出码与公理摘录](verification/aster.txt)。未对整个旧版辅助库重新构建。

- [BothPressure](lean/ShortIntervalChenAsterBothPressure.lean) 统计剩余类重合的影响。[BothMoment](lean/ShortIntervalChenAsterBothMoment.lean) 将三项范数输入合并成目标个数的上界。
- [Prices](lean/ShortIntervalChenAsterPrices.lean) 检查给定费用的必要约束。[Dual](lean/ShortIntervalChenAsterDual.lean) 给出有限弱对偶和连续论证用到的几个不等式。
- [RatioCount](lean/ShortIntervalChenAsterRatioCount.lean)、[RatioSquare](lean/ShortIntervalChenAsterRatioSquare.lean) 处理按比例分组时的有限计数和平方估计。

原环境有 93 个本轮模块。本次选取其中可脱离任务环境使用的 35 个。笔记中的“项目模块”是未附带的研究环境引用。这里不含任务证明、认领信息、上游项目副本或编译二进制。公开文件不会单独导出原题，也不验证所有纸面解析估计。

### 数值复算

Python 3.10 或更新版本，只使用标准库。以下命令均在仓库根目录执行，保留断言。五个程序共享 [ChenAster9145.py](certificates/ChenAster9145.py) 的有向取整工具。

~~~sh
python -B certificates/ChenAster9145.py
python -B certificates/ChenAsterTarget.py
python -B certificates/ChenAsterBoth.py
python -B certificates/ChenAsterRelay.py
python -B certificates/ChenAsterDual.py
~~~

| 程序及结果 | 检查内容 |
|---|---|
| [9145](certificates/ChenAster9145.py) · [输出](verification/ChenAster9145.txt) | 完整短边方案的 334 档筛层、积分与净主项 |
| [Target](certificates/ChenAsterTarget.py) · [输出](verification/ChenAsterTarget.txt) | 单侧例外方案的层与积分 |
| [Both](certificates/ChenAsterBoth.py) · [输出](verification/ChenAsterBoth.txt) | 双侧例外方案的两组常数 |
| [Relay](certificates/ChenAsterRelay.py) · [输出](verification/ChenAsterRelay.txt) | 严格消去四素因子扣款后的三素数积分 |
| [Dual](certificates/ChenAsterDual.py) · [输出](verification/ChenAsterDual.txt) | 非负标记模型的区间证书与小筛限常数 |

这些程序检查有限不等式。要得到例外数或逐目标下界，还需各研究稿中列出的分布估计。

## 核心模块

| 文件 | 用途 |
|---|---|
| [PrismTools](lean/ShortIntervalChenPrismTools.lean) | `square_linear` 与 `square_cs` 去掉列权，`chop` 选定长子区间，`cycle_charge` 吸收重合项 |
| [PrismCycle](lean/ShortIntervalChenPrismCycle.lean) | `cycles` 与 `cycle_bound` 对任意实矩阵控制行、列和交叉乘积重合 |
| [PrismMinor](lean/ShortIntervalChenPrismMinor.lean) | `minor_identity`、`minor_dvd`、`minor_lt`、同行及同列的整除限制 |
| [PrismPack](lean/ShortIntervalChenPrismPack.lean) | `pack`、`pack_disjoint`、`pack_card` 对允许移动的行区间做不相交选取 |
| [PrismDetBase](lean/ShortIntervalChenPrismDetBase.lean) | 两有理点在模数下碰撞的行列式判据 |
| [PrismDet](lean/ShortIntervalChenPrismDet.lean) | `prime_collision_bound` 对一组素模数求碰撞次数上界 |
| [PrismRecipBase](lean/ShortIntervalChenPrismRecipBase.lean) | 加法相位与逆元相位的定义 |

在仓库根目录创建自己的临时文件，即可按需检查类型。例中声明都在核心模块里。

```lean
import ShortIntervalChenPrismMinor
import ShortIntervalChenPrismCycle
import ShortIntervalChenPrismTools

#check ChenPrism.minor_dvd
#check ChenPrism.cycle_bound
#check ChenPrism.square_cs
#print axioms ChenPrism.minor_lt
```

## v1.0 的复核层次

1. **核心七个文件**在整理并加入署名后单独调用固定版 `lean -j 1` 检查，使用 Mathlib 及其依赖缓存和独立的输出目录。每个模块均退出成功。所打印的公理仅有 `propext`、`Classical.choice`、`Quot.sound` 或其子集。见[摘录](verification/core.txt)。
2. **辅助 166 个文件**按原研究环境中成功的编译记录、导入闭包和来源注释筛选，发布版加入 MIT 文件头、统一换行并整理了求积表的生成器注释。没有从干净的 GitHub 克隆对全部辅助库重新执行构建。`modules.json` 记录发布文本的 SHA-256、直接导入与声明名称，名称为文本提取，不能替代 Lean 类型检查。
3. **依赖研究台的阶段结论**仅作为研究记录。详见[主项目声明的核验摘录](verification/research.txt)。它是原环境的部分输出，缺少完整来源链，不能据此独立复现原项目中的命题。相关分析模块包含研究台提供的等差数列误差和 GRH 相关输入。本文没有独立验证上游 GRH 结果，也未宣称解决 RH 或 GRH。
4. **数值证书**运行 `python certificates/triple_dual.py` 即可复核 [筛权附录](WEIGHTS.zh.md) 的有理数比较。使用标准 Python 3 并保留断言。见[预期输出](verification/triple-dual.txt)。脚本不证明素数分布，也不自动验证附录的连续积分推导。

## 如何在辅助库中定位工具

[完整模块目录](MODULES.md) 和 [机器可读索引](modules.json) 覆盖所有发布的 Lean 文件。下面按用途列出几个入口。

| 用途 | 入口 |
|---|---|
| 有序标记、切换与模型限制 | [半标记恒等式](lean/ShortIntervalChenAqSwitchIdentity.lean) · [参数障碍](lean/ShortIntervalChenAqSwitchBarrier.lean) |
| 线性规划、成本包络 | [弱对偶](lean/ShortIntervalChenLPDual.lean) · [对数估计](lean/ShortIntervalChenLPLog.lean) |
| 矩形相关、列对支集 | [Cauchy 估计](lean/ShortIntervalChenNovaRectCS.lean) · [支集分解](lean/ShortIntervalChenNovaRectShared.lean) |
| 互素筛选与除数拆分 | [删项估计](lean/ShortIntervalChenLiftPairClean.lean) · [拆分](lean/ShortIntervalChenLiftSplit.lean) |
| 整数区间的 Abel 变换、CRT 与周期 | [Abel](lean/ShortIntervalChenOrbitAbel.lean) · [CRT](lean/ShortIntervalChenOrbitAbelCRT.lean) |
| 分层和频率计数 | [二进层](lean/ShortIntervalChenFluxDyad.lean) · [大公因子](lean/ShortIntervalChenFluxSparseGcd.lean) |

## 引用与来源

[MIT](LICENSE) 适用于这里发行的原创代码和说明。复用全部或实质部分时保留版权及许可声明。研究笔记引用见 [CITATION.cff](CITATION.cff)。少数标记策略和测试参数参考 Wren Aquila 文稿，相关文件保留了文献说明。带第三方改编声明的源码及依赖这些文件的模块没有纳入这份 MIT 包。Mathlib 与上游研究台代码按各自的授权条件使用。
