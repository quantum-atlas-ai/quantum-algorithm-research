# 形式化笔记：范围与边界

本笔记只写已核验的内容：各单元形式化了什么、语句的实际前提，以及没有覆盖的边界。来源提交与导出改动见 [NOTICE](../NOTICE)，构建与公理审计结果见各次提交与 CI。

## `InverseFreeAmplitudeEstimation`（190 个模块）

固定归一锚 `v` 与非平凡正交投影 `Pi`，估计 `a(U) = ‖Pi U v‖` 的逆自由查询模型：只有 ordinary-forward 的 `U` 可以未知，未知的逆与 controlled-`U` 不被免费供应。

- 有限原生 CP 动态与工作空间机器：`workspace_machine_expected_full_range_lower` 在原内区间误差域、有限 seed 各自的原生 CP 动态有限空间机器上，由准确停机质量 ≥ 2/3 与同次期望查询 ≤ Q 给出精度与维数方向的期望下界。
- 仪器与 Kraus 执行：`instrument_circuit_expected_combined_lower`、`variable_kraus_expected_combined_lower` 给出真实有限原生 CP 树及变结果数 Kraus 执行的期望下界，语句保留其具体语法与有限分支前提。
- 支撑结构：Ramsey 读出与仪器、五阶段读出、相位展开、泄漏修复、已知目标的校准与恢复、逐点与期望查询下界。
- 边界：结论针对语句中写明的有限原生 CP 树与 Kraus 执行模型，不是任意自适应机器的通用下界；各模块的假设以其声明为准。

命名空间：本仓为 `QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation`（源仓为 `QatlibDev.OpenQuestions.InverseFreeAmplitudeEstimation`）。

## `InvFreeAmpRate`（1 个模块）

`PhaseEstimation.PairPrepare` 提供相位估计的成对制备接口：`pairPrepare_unitary`（所造算子为酉）、`pairPrepare_columns`（各列正交）等，供本线其他模块复用。

## `InverseFreeAmplitudeAmplification`（3 个模块）

精确告知振幅 `a` 与系统维数 `d ≥ ⌊a⁻²⌋` 后再选择程序的放大问题。

- `G31`：`g31_finite` 证明 `T+1 ≥ (33/50)⌊a⁻²⌋`；`g31` 在 `a² ≤ 1/8` 时给出 `T ≥ 33/(100a²)`；`g31_obstruction` 在低于该预算时给出同幅度的失败实例；`g31_upper` 用 `⌈2/a²⌉ ≤ 3/a²` 次调用达到至少 `2/3` 的成功率，成功后输出精确好态。上下界合起来是高维 `Θ(a⁻²)` 量级。
- `Feedback`：任意深度的有限反馈树，含任意有限工作寄存器、保迹有限 Kraus 仪器、普通或受控正向调用与各叶的已知终端读出；`Feedback.exists_circuit` 把每条尚未结束的路径推进到下一次查询，并按历史保留 Kraus 分支，给出独立于 oracle 的槽电路。
- `BlockedRational`：有理分块模型；`uniformForwardLedger` 记录 forward/inverse/control/output 计数，`uniformForward_beats_twoResets` 给出与两次重置方案的比较。

## `OrderedSearch`（3 个模块）

`TiSdpBridge`：有序搜索的 SDP 桥。`BSSOriginalContracts` 复用公开库 `Qatlib.Concepts.OrderedOracle.TiSdpBridge` 的实例接口，`ComplexBoxExclusion` 由实部与虚部的界给出平方和上界，`RationalBoxCover` 提供有理盒覆盖结构 `Box`。这些是本线 `OrderedSearchConstants` 具体常数结论的支撑接口。

## `OrderedSearchConstants`（1 个模块）

`TiSdpConsumer`，命名空间 `QuantumAlgorithmResearch.OrderedSearchConstants.Round01`，声明 `tiSdp60_success95_actual_consumer`。该结论以 SDP 可行性为前提；严格消费者在独立模块中核对其准确类型。

## `HybridQueryCounting`（1 个模块）

`FinitePopulationBlock`：有界相干查询块下的有限总体分块计数，含 `separatedPromise` 及其参数关系（严格消费者核对 `separatedPromise.q < separatedPromise.n`）。语句以该模块给出的有限总体模型为准。

## `MarkedCollisionQuery`（1 个模块）

`WitnessBoundary`：`gcOr_eq_graphCollision_rowOr` 把 `gcOr` 写成 `graphCollision` 与逐行 OR 的复合；`stationCycle5_orMarkedEdge`、`gcOr_eq_cycle5ThroughStation_gadget` 说明该副本上每条过站 5-环都是一条 OR 标记边的正向或反向；`boundary_gcOr_true`、`boundary_reverse_middle_bit` 与三个否定定理是 `n = 2` 的精确证书。

边界：这些语句不给出查询下界，也不改变 `gadgetOracleQuerySimulation` 的 `2Q` 与 `G+3Q`；四个组合定义按锁定的 `Section6Gadget` 抄入，尚未证明与那些常数相等。

## `WeldedTreePath`（1 个模块）

`Witness`：以 arXiv:2609.26712v1 的 Definitions 3.7、3.9 与 Theorem 4.3 的输出侧为来源，区分“找到一个出口”（一个标签）与“输出一条路径”（由着色邻接回答 `(source, color, target)` 认证的有序标签列表）。`witness_reconstruction_tight` 在 `n ≥ 2` 且 `word ∈ colorWords n` 时给出 `(dbOf word).length = n` 与 `acceptsPath (dbOf word) (labelSeq word)`；严格消费者在独立模块中逐项核对该结论。
