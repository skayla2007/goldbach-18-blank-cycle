# 附录 · 拆分 M 入口得到的 19 态停机对照

[English](split.md) · [Lean 文件](GoldbachSplit.lean) · [交叉核对](ControlVerification.lean) · [模拟器](goldbach_split.py) · [原 18 态循环机](README.zh-CN.md)

**本附录使用 19 个工作态。** 若原机在时刻 $t$ 首次到达两步循环的 B 相位，新机就在时刻 $t+1$ 停在 S 读 1 的配置。此前已有其他 19 态空带停机归约。本构造给出与这张 18 态表的逐步对应，不主张首创或最小性。[前缀分类](goldbach_redirect.md)只约束保留指定动作前缀的机器。

## 表的改动

从双向无限全零带的坐标 0，状态 R 开始。原来只有 B0 和 F0 进入 M。保留 F0 的去向，并让 B0 单独进入 S。

| 读到的状态和符号 | 18 态循环机 | 19 态对照机 |
|---|---|---|
| B0 | 0LM | 0LS |
| F0 | 1LM | 1LM |
| M0、M1 | 0LG、1RB | 0LG、1RB |
| S0、S1 | 无此状态 | 0LG、停机 |

其余规则完全相同。工作状态 A 到 S 共 19 个，停机由唯一未定义的 S1 表示。每步包含一次写入和一次左右移动，遇到未定义指令时不再计步。

完整转移表如下。每组对应一行，按 A 至 S 排列，先读 0 再读 1，`---` 表示未定义指令。

```text
1RK1RA_0LS0RB_1LP1RC_0RO1LQ_1RI1RB_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LP0RC_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RE_1LP0LR_0LD1LQ_1LD1LR_0LG---
```

## 证明

定理位于 `GoldbachBounce.Split` 命名空间。Lean 用 `none` 作为 `Option State` 中的额外状态 S，用另一层 `Option Command` 的 `none` 表示真正的未定义指令。`path` 是证明时辅助使用的无限轨迹，停机定义依据的是部分转移表上的 `run`。

- `projection`、`tracks`、`agree` 把 S 映回 M，给出截至停机配置的逐步对应。两机的纸带和绝对头坐标相同。
- `local_iff` 证明下一步出现 S1，恰好等价于此刻是 B0 且左邻为 1。在原机上这个事件会引发两步循环。普通 F0 → M1 路径仍然可走。
- `avoids`、`exact_stop` 证明若某次检查在时刻 $t$ 到达 $C(1,q)$，新机恰好在 $t+3$ 停机。更早的失败信号不可能与这次检查点共存。
- `halts_iff` 给出停机当且仅当强哥德巴赫猜想有反例。`report` 和 `readout` 证明若最小反例为 $N=2k+4$，则机器停在坐标 1 的 S，坐标 0、1 和 3 到 $N+2$ 全为 1，其他位置全为 0。反向也成立，任何实际停机都会留下上述最小反例。

[交叉核对](ControlVerification.lean)中的 `only_halt` 证明唯一停机格是 S1，`same_until_stop` 直接比较两张表的真实运行，`halt_iff_repeat` 证明 19 态机停机当且仅当 18 态机重复完整配置。`stops_with_iff` 对任意自然数 $n$ 证明，19 态机停机且留下上述形状的长度 $n$ 右段，当且仅当 $n$ 是最小偶数反例。

若停机时刻为 $T$，那么

$$
198+2(k+1)^4+12(k+1)^3+40(k+1)^2+102(k+1)
\;\le\;6T,\qquad T\le 2\lfloor(N+3)^5/192\rfloor+1.
$$

如果事先**另有证明**该机一旦停机就至多执行 $b$ 次已定义转移，如有适用的 BB(19) 上界，就取使 $198+2m^4+12m^3+40m^2+102m>6b$ 成立的最小 $m\ge 2$。只需验证所有 $4\le n\le 2m$ 的偶数即可判定全称命题。理由是任何更大的最小反例都会使停机时间越界。这是 `enough` 的结论。`enough_density` 还允许采用[素数计数给出的下界](goldbach_density.md)。这些都是条件结论，这里没有得到 BB(19) 的可用上界。

## 复核

```sh
lake build ControlVerification
python -B goldbach_split.py 14
python -B goldbach_split.py --pair 9 2
python -B goldbach_split.py --bound 1000000000000000000000000
python -B -m unittest -v test_goldbach_split
```

第一个 Python 示例从空带启动，到第 2,560 步抵达 $C(12,2)$，此时只是观察器结束输出。`--pair 9 2` 人为载入总和为奇数 11 的检查点，2,013 步停在 S1，可用于测试失败分支。该输入不在空带轨迹中。`--bound` 用一个**假设的**时间上界 $10^{24}$ 求充分的偶数检查上限，结果为 2,632,146。它不能作为实际截断依据。

上述命令在仓库根目录运行。Lean 4.36 的证明与 Python 3.10 或更高版本的逐步测试可以独立复核。
