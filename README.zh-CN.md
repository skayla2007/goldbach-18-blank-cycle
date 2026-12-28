# 18 态二符号全空带哥德巴赫搜索机

[English](README.md) · [机器可读转移表](machine.json) · [Lean 主证明](GoldbachBounce.lean) · [等价定理与最小反例](Verification.lean) · [独立模拟器](simulate.py) · [步数与访问范围](goldbach_clock.md) · [定时读数](goldbach_readout.md) · [时间下界](goldbach_density.md) · [313 步分类](goldbach_redirect.md) · [17 态单标记](goldbach_seventeen.md) · [19 态附录](goldbach_split.md)

**从全空带出发，出现两次完全相同的配置，当且仅当强哥德巴赫猜想存在反例。** 若有反例，机器最终会在相邻两格间来回移动。在约定的循环入口，读头右侧连续的 1 有多少个，最小的偶数反例就是多少。

机器使用一条双向无限带和一个读头，符号为 0、1，共 18 个工作态。初态为 **R**，头位于坐标 **0**，所有格都为 0。每步仅读写当前格，随后左移或右移一格。**全部 36 条指令都有定义，机器无条件永不停机。** 以真正停机报告反例的 18 态空带构造仍待解决，常规停机时间上界 $BB(18)$ 无法直接用于这里的循环判据。

## 同一条运行轨迹上的定理

用 $X_t$ 表示完成 $t$ 次转移后的完整配置，包括状态、读头的绝对整数坐标和所有格的值。即使带形相同，若头和带整体平移，也不算重复。记 $G$ 为每个不小于 4 的偶数都能写成两个素数之和。以下定理位于 `GoldbachBounce.IntegerTape` 命名空间。

| 可观察的性质 | 等价命题 | Lean 定理 |
| --- | --- | --- |
| 存在 $i<j$ 使 $X_i=X_j$ | 存在反例 | `counterexample_iff_same` |
| 所有时刻的完整配置互不相同 | $G$ | `strong_goldbach_iff` |
| 某时 $X_t=X_{t+2}$ | 存在反例 | `two_cycle_iff` |
| 某时 B 读 0 且左邻为 1 | 存在反例 | `event_iff` |
| 在上述信号处，右侧恰有 $n$ 个连续的 1，此后全为 0 | $n$ 是最小的偶数反例 | `reports_iff` |
| 头下开始向右曾出现任意长的连续 1 串 | $G$ | `long_iff` |

`neverHalts` 无条件成立。`signal_reads_least` 还证明，在这条空带轨迹中每一次出现信号都能按上面的规则读出最小反例。上述结果没有判定猜想的真假，也没有证明状态数最小。

## 不看纸带也能识别循环

只观察读头的移动方向即可。空带轨迹中曾连续出现**左、右、左**（`LRL`），当且仅当存在反例。也可以只看控制状态，判断是否存在某个 $t$，使得**时刻 $t$ 和 $t+2$ 均为 M**。后一种方法需同时考虑奇偶两种起始时刻。两种观察都不改变机器的运行。

[GoldbachMonitor.lean](GoldbachMonitor.lean) 在 `GoldbachBounce.IntegerTape.Monitor` 中证明了 `motion_iff` 和 `state_iff`。局部定理 `lrl_iff`、`mm_iff` 适用于任意纸带，分别识别两步循环中的 B 和 M。在单独的 $9+2$ 测试中，`LRL` 从时刻 2,012 开始，时刻 2,013 与 2,015 均为 M。

空带启动的前 11 步已经出现全部四种两步方向串，前 161 步已出现除 `LRL` 外的七种三步方向串，其中 `RLR` 从时刻 158 开始。见 `short`、`ordinary`、`complete`。因此，若只以某个固定的连续方向串是否出现作为判据，长度为一或二都无法单独识别失败信号。这个限制仅适用于本表及这种观察方式。运行 `python -B -m unittest -v test_monitor` 可核对[上述例子](test_monitor.py)。

## 访问范围与精确步数

对任意偶数 $n\ge4$，读头曾到达坐标 **$n+4$**，当且仅当从 4 到 $n$ 的每个偶数均有素数分拆。只观察 $n+5$ 也能得到同样的结论。整条轨迹上访问过的整数坐标恰为 $[-2,N+3]$，当且仅当 $N$ 是最小偶数反例。见 [`threshold_even` 与 `range_iff`](RangeVerification.lean)。

[时钟证明](GoldbachClock.lean) 给出相邻数对检查点间的精确转移数，[`first_two`](GoldbachFirst.lean) 给出两个新格的首次访问时间。检验 12 时，头在第 2,508、2,509 步首次到达坐标 16、17，随后第 2,560 步到达 $C(12,2)$。[`example12`](RangeVerification.lean) 在 Lean 中核对了这三个时刻。

[两套独立的 Python 算法](goldbach_clock.md) 算得，开始检验 1,000,000 时共走了 **741,833,434,435,648,433,726,360 步**。此时已完成的偶数检验截至 999,998。Lean 证明一般公式，百万这一具体数值来自程序复算。

## 指定时刻只看一次配置

在这条空带轨迹中，**曾出现 M 在绝对坐标 1，当且仅当存在反例**。外部观察器只需看状态和头位置，机器本身没有读取坐标的指令。

给定偶数 $n\ge4$，若只想检验 **4 到 $n$ 之间的所有偶数（含两端）**，在第 $2\lfloor(n+3)^5/192\rfloor+1$ 步或任何更晚的奇数步检查一次。**状态为 M、头位于 1、格 $n+3$ 为 0** 三者同时成立，当且仅当这段区间中有反例。多看的一位可排除大于 $n$ 的反例。例如取 $n=12$，第 7,911 步格 15 为 0，但状态是 L，头在坐标 3，故区间内均有分拆。

详见[推导与示例](goldbach_readout.md)、[步数界](GoldbachBounds.lean)和[读数证明](GoldbachReadout.lean)中的 `alarm_iff`、`one_bit`、`through`。不同区间有各自的采样时刻，猜想本身仍未解决。

## 读头向外扩展有多快

对每个固定的自然数 $c$，当偶数 $n$ 充分大时，**只要读头到达 $n+4$ 或 $n+5$，步数就严格大于 $cn^4$**。目标也可能永远无法到达。如果每个阶段都通过，首访时间有 $\Omega(n^4\log n\log\log n)$ 的下界和五次上界。无论猜想真假，时刻 $t$ 之前读头离原点的最远距离均为 $o(t^{1/4})$。

这些界只约束本表的实际读头移动。[证明说明](goldbach_density.md)给出从[素数计数](GoldbachPrimeCount.lean)到[整数下界](GoldbachDensity.lean)的推导。[`first_window`](DensityVerification.lean) 将下界与采样截止时刻合在一起，说明通过至 $n$ 时首访时间所在的区间。

## 本地复核

安装 [Elan](https://github.com/leanprover/elan) 和 Python 3.10 或更高版本后，在仓库根目录分别运行。Lean 与 Python 各自只依赖标准库，可独立复核。

```sh
lake build
python -B -m unittest -v
python -B simulate.py 14 --limit 2560
python -B simulate.py --pair 9 2 --limit 2012
python -B goldbach_readout.py 12
python -B prefix.py
```

[工具链](lean-toolchain)固定为 Lean 4.36.0。构建将警告视为错误，打印主要定理的公理依赖，合计只用到 `propext`、`Classical.choice`、`Quot.sound`。也可单独运行 `lean -DwarningAsError=true GoldbachBounce.lean` 检查核心证明。[Verification.lean](Verification.lean) 把命题改写为直接量化所有不小于 4 的偶数，并证明了如何读取最小反例。

Python 测试逐格比较 JSON、两段 Lean 定义和两份说明中的转移表。另对 $1\le p\le20$、$2\le q\le20$ 的 380 个输入用独立的素性检验作比对。模拟器执行机器指令时没有调用外部判素程序。

### 不间断的空带轨迹

命令行目标值只控制观察器何时结束，在**进入**目标总和时停止打印。机器无法读取这个数，也无法读取预算。有限步内没有发现循环无法判定猜想成立。

| 已完成转移数 | 当前分拆 | 进度 |
| ---: | --- | --- |
| 30 | 2 + 2 | 首次数对，读头回到坐标 0 |
| 82 | 4 + 2 | 开始检验 6 |
| 138 | 3 + 3 | 找到 6 的素数分拆 |
| 242 | 6 + 2 | 开始检验 8 |
| 1,150 | 10 + 2 | 开始检验 12 |
| 2,062 | 7 + 5 | 找到 12 的素数分拆 |
| 2,560 | 12 + 2 | 开始检验 14 |
| 15,270,038 | 98 + 2 | 开始检验 100，可用 `python -B simulate.py 100` 复现 |

### 如何单独测试失败分支

`--pair 9 2` 是另行指定的输入，和为奇数 11。若能分拆成两个素数，其中一个只能是 2，但 9 是合数。第 2,010 步到达 $1+10$，第 2,012 步出现循环信号，头右侧有 11 个 1。这个例子便于实际观察失败分支。人工输入还可能漏掉原本有效的分拆，例如直接从 $3+9$ 开始就会跳过 $7+5$。只有从指定的全空带启动，信号才具有上面的全局含义。

## 转移表与证明思路

按 A 至 R 排列，每组先读 0 再读 1。例如 `0LM` 表示写 0，左移一格，进入 M。

```text
1RK1RA_0LM0RB_1LP1RC_0RO1LQ_1RI1RB_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LP0RC_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RE_1LP0LR_0LD1LQ_1LD1LR
```

用 $C(p,q)$ 表示 O 在 $1^{p+1}0\,1^{q+1}$ 的第一格，其他格全零。启动时 R 写 1，D 将头送回，O 进入 E。此处 E 读到 0，正常数对入口的 E 则读到 1。走完七步后形如 `11011[D0]`，接下来复用双素复位和普通移位，到第 30 步恰好进入 $C(2,2)$。定理 `boot` 使用 Lean 内核直接核对。

| 输入条件 | 有限步必达 |
| --- | --- |
| $p,q\ge2$ 且均为素数 | $C(p+q,2)$ |
| $p,q\ge2$ 且至少一个为合数 | $C(p-1,q+1)$ |
| $p=1$ | 两步后，B 在分隔零上 |

1. **试除。** 被测数 $n=e+t+2$，当前试除数 $d=e+1$。余数标记最后位于 $t\bmod d$，其值等于 $e$ 当且仅当 $d$ 整除 $n$。见 `manyPass`、`divides`、`trials` 和 `check`。
2. **枚举全部分拆。** `testPair` 通过 `advance` 和 `reset` 证明前两条规则。从 $C(n-2,2)$ 开始，失败一次就将分隔零左移一格，直至找到素数对或左数退到 1。成功后总和增加 2。见 `search` 与 `stageStep`。
3. **识别失败。** 从 $C(1,n-1)$ 再走两步，带形是 `11[B0]` 后接 $n$ 个 1。`B0 → 0LM`、`M1 → 1RB` 均保留原符号，合起来恰好回到原配置。观察器可直接检查左邻，机器自身仍然分两步读这两格。
4. **排除正常搜索中的重复。** 若猜想成立，每个阶段都可达，因而会出现任意长的 1 串。确定性保证，一旦配置重复，整条轨迹只有有限多个不同配置。每个配置都只包含有限多个 1，与任意长 1 串矛盾。`run_embed` 与 `track_config` 逐步证明列表表示和整数坐标单带语义相符。
5. **读出最小反例。** `reach_before` 证明能抵达首个无解阶段，`walk_failure` 追踪该阶段保持不变的总和，`same_signal` 证明所有信号时刻的完整配置相同。因此只需数出信号格右边有多少个 1。

## 能否直接改成停机

`noSpare` 和 `haltOnlyEdits` 证明前 161 次转移已遍历全部 36 格。只把任意非空一组表项改成停机，其他表项保持不动，就会在这段前缀内停机。普通执行在时刻 33 已出现 B0，在时刻 160 已出现 M1。

另有 [Python 穷举](prefix.py)允许任意修改转移、重新分配内部状态，要求从空带开始逐步匹配原机的**写入符号与移动方向**。使用至多 18 个工作态，预留读 0 的停机格时最多匹配 161 步，预留读 1 的停机格时最多匹配 276 步。程序附有达到两个上限的样例。

搜索将时刻按状态分组。同组且读相同符号的两步必须有相同的写位和方向，若两者后继都受约束，后继也必须同组。先找出一组两两冲突的代表，再把待定步骤并入某个兼容代表，或设为与所有代表不同。测试将所有两态五步轨迹与直接枚举转移表的结果比较。**这两个上限是程序穷举结果，尚未在 Lean 里重放。** 它们只限于指定前缀，仍允许采取不同轨迹的机器。

### 匹配多长的前缀后，后续动作才会确定

按状态首次出现的顺序重命名，[Python 穷举](goldbach_redirect.py)得到前 277 步匹配的表恰有 **7 张**。它们都能匹配到第 312 步，也都用到了全部 36 格。能继续匹配第 313 步的恰有 **3 张**，即原表、单改 J0 指向 C、单改 P0 指向 C。

[Lean 证明](GoldbachRedirect.lean)这三张表在每个时刻的整带和头坐标都相同。[交叉核对](ControlVerification.lean)区分了三者的状态序列，并由内核重放了一张第 313 步首次分歧的表。完整枚举的计数来自 Python。详见[分类与适用范围](goldbach_redirect.md)。

## 17 态单标记派生机

[原机在空带上只有时刻 3 出现 E0](GoldbachMerge.lean)，而 E1 和 M1 的动作相同，因而搜索阶段可以合并 E 和 M。[17 态派生机](goldbach_seventeen.md)从 **H 态、坐标 0 出发，只有 −7 处预置一个 1**。第 430 步达到原机第 558 步的检查点，整体左移 8 格。[Lean 证明](GoldbachSeventeen.lean)这条单标记轨迹重复完整配置当且仅当存在反例。全部 34 条指令都有定义，机器无条件不停机。

[读数证明](SeventeenVerification.lean)表明，B 在 −6 读 0 可以识别反例，此时从 −5 开始连续的 1 的个数就是最小反例。M 在 −7 则在正常启动时就会出现。对这张 17 态表，若去掉预置标记，所有起态要么进入循环，要么最终持续左移。

## 附录 · 单独的 19 态停机对照

令 B0 进入新状态 S，保留 F0 进入 M，S0 复制 M0，S1 未定义。得到的 **19 态**机停机当且仅当原 18 态机重复完整配置。[Lean 证明](GoldbachSplit.lean)和[复核说明](goldbach_split.md)给出停机时间与终带上的最小反例。原 18 态表依然有全部 36 条指令。

## 相关工作

[STARDUSTLC666 更早公开的 18 态空带构造][Motion]已经给出了用配置重复判断哥德巴赫反例的同类结果。其中 [`full_equivalence`][Motion-tape] 证明，强哥德巴赫猜想成立，当且仅当任意两个时刻的状态与头相对整带构成的配置均不相同。同一文件还把左数为 1 的检查点与最小反例联系起来。[`direct_return`][Motion-trigger] 给出了精确条件。两个时刻 $i<j$ 的配置相同，当且仅当 $j-i$ 为偶数，且在 $i$ 之前出现过 O 态、从头下开始向右三格为 `110` 的情形。

[前一张表][Motion-base]从 `R0 → 1RE` 开始，26 步到达 $C(2,2)$，循环指令为 F0 和 M1。[本表](machine.json)从 `R0 → 1LD` 开始，30 步到达 $C(2,2)$，循环指令为 B0 和 M1。这里判断配置相同时还要求读头绝对坐标相同。本仓库不主张循环判据的首创性，也不主张 18 态最小。

本机沿用[单标记 18 态机][Mark]与短右块实验的试除方法。上一版起始时在 −8 处放一个 1，能以停机报告反例。本版改变了转移表，换成全空带启动和两步循环信号。设计参考 [Cryptids Core12][Core12]、[STARDUSTLC666 的 F12 数对规则][F12] 及 [pacholigoooo 的 JQuick 表][JQuick]。本仓库的证明无需导入这些项目。

[Mark]: https://github.com/skayla2007/goldbach-18-one-mark/tree/d213786442300445db2086620d0ac983001b5814
[Core12]: https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Core12.lean
[F12]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/f7862897a0b2c1575cf938e3a9a3ff26889b6280/lean/F12PairRules18.lean
[JQuick]: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20559332
[Motion]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/README.md
[Motion-base]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/Base.lean
[Motion-tape]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/Tape.lean
[Motion-trigger]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/DirectTrigger.lean
