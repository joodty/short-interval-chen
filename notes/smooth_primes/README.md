# 光滑模数上的全素数分布，候选指数 957/1820

**joodty 与 GPT · 2026 年 12 月 16 日 · 可复查的证明稿 · MIT**

研究的问题是，把素数按除以 $q$ 的余数分组时，可以让 $q$ 多大，还能保证各模数的偏差加起来足够小？这里的 $q$ 只含小素因子，且每个素因子只出现一次。每次可以先挑一个任意大的整数 $a$，再看所有模数中与 $a$ 同余的那一组。

我们重算了 [12 月 14 日旧稿的式 (6)](../../PROGRESS-2026-12-14.zh.md)，在补全坏素数、截频和分组的处理后，保留了 **0.52514** 这条基线。新的推导在固定光滑度下给出 **0.5258**。若允许光滑度随精度要求缩小，候选指数为 **$957/1820\approx0.52582418$**，两种写法都必须扣除任意固定的正损失。最重要的变化发生在双 Poisson 求和之后。把原先分开处理的两个整数坐标和一个频率一起移动，有限域中的某些和会保持不变。这能将三次差分减为两次，并限制最后需要计数的频率。

**状态**　这些结论均为研究稿。项目内分工复核及八组有限复算已完成。没有外部同行评审或完整 Lean 核验，尚不能据此认定新纪录。本文没有使用仓库中待核验的 Hecke 谱矩，也不推出逐偶数短区间陈氏下界。

## 主张的精确范围

设 $\eta=5\cdot10^{-13}$，$P^+(q)$ 表示最大素因子，约定 $P^+(1)=1$。对任意固定 $\epsilon,A>0$，任意充分大的 $x$ 和任意一个共同整数 $a\in\mathbb Z$，本稿主张在 $\Theta=.5258$ 时有

$$
 \sum_{\substack{q\le x^{\Theta-\epsilon}\\
              q\ \mathrm{squarefree},\ (a,q)=1\\
              P^+(q)\le x^\eta}}
 \sup_{I\subseteq(0,x]}
 \left|\pi(I;q,a)-\frac{\pi(I)}{\varphi(q)}\right|
 \ll_{A,\epsilon} \frac{x}{(\log x)^A}.
$$

[有理指数版本](epsilon.md) 在同一公式中改用
$$
 \Theta=\frac{957}{1820},\qquad
 \eta(\epsilon)=\frac{\min(\epsilon,4\cdot10^{-5})}{80\,000\,000}.
$$
这是本稿最强的指数口径。它保留 $-\epsilon$。上式的 $\epsilon=0$ 会使一项关键净余量为零。

* $\pi$ 逐个计入所有素数。$\pi(I;q,a)$ 只要求 $p\in I$ 且 $p\equiv a\bmod q$。
* $a$ 可随 $x$ 自由变化，常数不依赖 $a$。所有 $q$ 必须用同一个 $a$。$I$ 是半开区间，可逐模数选择。
* 误差按 $x$ 计。光滑度很小，这是一条渐近主张。所有中间目标 $.5253,.5255$ 和独立复核的 $.52514$ 也用此口径。局部倍减段使用 $\eta_0=10^{-12}$。
* [Stadlmann 定理 1](https://arxiv.org/pdf/2309.00425#page=1) 在相同全素数、平方自由光滑模数、共同整数的口径下给出 $.525-\epsilon$，采用前缀和互素主项。口径转换见[全素数还原](primes.md)。这里没有做全部最新文献的优先权裁定。

## 哪些地方最值得挑错

| 环节 | 本次处理 | 可核对的位置 |
|---|---|---|
| 式 (4) 的零系数及坏素数 | 把秩亏、双零扭曲、$p\mid h_0vv'$ 分开。允许一个线性系数为零 | [局部稿 (L1)–(L3)](local.md) |
| 零极点相遇与野分歧 | 核对公开推论允许的分式族、特殊对偶和零扭曲的正规性。四顶点另证 | [局部稿 §2、§6](local.md) |
| 小 $y$ 与整数对角 | 重做第一次平方，同列、同终端、两个整数对角分别支付。基线整数对角净余 $.000004949997$ | [分散稿 §1–5、§8](dispersion.md) |
| 旧式 (5) 的五项 | 例外模式固定 $k$ 计数，其余先固定频率保留完整进程。最小净余 $.000019174991875$ | [分散稿 §6–8](dispersion.md) |
| 三槽 (T2)–(T3) | 直接三维 Poisson。新上界的约数窗口 $(.203212,.222276)$，取 $.210$ | [三槽稿 (I)、(J)](triple.md) |
| 新估计的主要风险 | 检查任意平移的频盒、按格类的平方平均、对偶零差、同一个频率 $A$ 上的 Hölder 次序 | [剪切格 (S1)–(S4)](shear.md) |
| 选参是否只在“典型模数”上有效 | 逐块恢复公因子和稀疏频率的损失，再检验连续区间的顶点。新四项最小净余 $.0005315906135$ | [参数账](parameters.md) |
| 从卷积到所有素数 | 处理大公因子、素数幂、逐模区间和两次反演，避免对任意大的 $a-m$ 用约数界 | [全素数还原](primes.md) |

净余是相应不等式中的指数差，尚需按所在层的 Cauchy 次数开根，不能直接当作最终误差的节省指数。

## 阅读顺序

1. [三自由变量与分解](triple.md) 给出全部卷积块的划分，留下双线性估计 (B)。[分组与旧工具的检验](routes.md) 另给一套能把三槽余积上限扩大至 $.106$ 的分组。
2. [分散估计](dispersion.md) 至 (D6) 是共同部分。[局部计算](local.md) 是有限域输入。只复查 $.52514$ 时，接着读分散稿 §6–8。
3. 对 $.5258$，在 (D6) 后转到 [剪切格估计](shear.md)，再读 [参数账](parameters.md)。两个版本对最后一段使用不同的方法，无须相加。最后读[有理指数的插值证明](epsilon.md)，其中还给出不依赖枚举的四项验算。
4. 将 (B) 送回三槽稿得到高模数结果，再读 [全素数还原](primes.md)。外部输入的链接与适用条件在各自第一次使用的位置给出。

## 在本地复算

从仓库根目录运行，需 Python 3.10 或更高版本，仅用标准库。亦可在本目录直接运行各个脚本。

```console
python -B notes/smooth_primes/verify.py
```

| 脚本 | 验证内容 |
|---|---|
| [local_check.py](local_check.py) | 891,927 个局部等式，模 3 计数、零极点相遇与四项相关的条件 |
| [phase_check.py](phase_check.py) | 两次记录通分、模比率、两类行列式相位 |
| [dispersion_check.py](dispersion_check.py) | 首次 Poisson、坐标变换、基线余量 |
| [triple_check.py](triple_check.py) | 六重分解、小规模分割、局部变换与三槽条件 |
| [primes_check.py](primes_check.py) | 原始核双向反演，含大整数和 $m=a$ |
| [lattice_test.py](lattice_test.py) | 直接枚举与行列式还原两种格步计数 |
| [dual_check.py](dual_check.py) | 三坐标 Fourier 支撑与 Fejér 核的精确计算 |
| [shear_check.py](shear_check.py) | 每组 512 个顶点组合、两支最大值、取整损失、分组替代方案和正损失的插值证书 |

这些测试能发现恒等式、归一化和不等式上的错误。有限测试不证明所有素数上的解析抵消。若复核时发现漏洞，标明具体公式号和参数范围最有帮助。

## English summary

*Primes in arithmetic progressions to smooth squarefree moduli, with a common varying residue class.* This research draft proposes an exponent of distribution of $0.5258$ for the full prime sequence, uniformly in one unrestricted integer $a=a(x)$ shared by all moduli. The smoothness exponent in the displayed claim is $5\cdot10^{-13}$. A [parameter family](epsilon.md) yields the proposed level $x^{957/1820-\epsilon}$ with smoothness exponent $\min(\epsilon,4\cdot10^{-5})/(8\cdot10^7)$ for each fixed $\epsilon>0$. The new step keeps two determinant coordinates and a dual frequency together. A shear symmetry leaves only two independent residue conditions per modulus. Two applications of Cauchy–Schwarz on lattice cosets, followed by a three-variable Fourier completion and a Fejér kernel count on the dual plane, lead to [estimate (S4)](shear.md). The draft and exact finite checks are open for independent review.
