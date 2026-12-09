# QuantumAlgorithmResearch

通用量子算法研究主线的 Lean 4 形式化，当前收录量子振幅估计与搜索。本仓是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照：只含 Lean 源码、严格消费者与一份简要的形式化笔记，不含问题卡、研究稿或内部评审记录。

- 包名：`QuantumAlgorithmResearch`；测试库：`QuantumAlgorithmResearchTests`。
- 工具链：`leanprover/lean4:v4.35.0`，`autoImplicit = false`。
- 依赖：公开库 [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) 锁定在 `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7`（及其传递依赖 Mathlib、Physlib 等），无其他私有依赖。
- 许可证：Apache-2.0；来源与导出改动见 [NOTICE](NOTICE)。

## 内容

201 个库模块、107 个严格消费者，按研究单元组织：

| 单元 | 模块 | 内容 |
| --- | ---: | --- |
| `InverseFreeAmplitudeEstimation` | 190 | 逆自由振幅估计：有限原生 CP 仪器与工作空间机器、Ramsey 读出与仪器、五阶段读出、相位展开、泄漏修复、已知目标的校准与恢复、逐点与期望查询下界 |
| `InvFreeAmpRate` | 1 | 相位估计的成对制备接口（`PhaseEstimation`） |
| `InverseFreeAmplitudeAmplification` | 3 | 精确已知振幅的无逆放大：`G31` 上下界与阻碍实例、任意深度有限反馈树（`Feedback`）、有理分块模型（`BlockedRational`） |
| `OrderedSearch` | 3 | 有序搜索的 SDP 桥（`TiSdpBridge`） |
| `OrderedSearchConstants` | 1 | 有序搜索具体常数的消费者（`TiSdpConsumer`，结论以 SDP 可行性为前提） |
| `HybridQueryCounting` | 1 | 有界相干查询块下的有限总体分块计数（`FinitePopulationBlock`） |
| `MarkedCollisionQuery` | 1 | 标记碰撞小工具的边界证书（`WitnessBoundary`），只含组合恒等式与小维数精确证书，不含查询下界 |
| `WeldedTreePath` | 1 | 焊接树路径的见证重构（`Witness`） |

各单元的形式化范围与未覆盖边界见 [docs/formalization.md](docs/formalization.md)。`verification/QuantumAlgorithmResearchTests/` 下是严格消费者：它们以独立模块导入库接口，核对公开定理的类型、定义展开与小实例结论。`AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理会使构建失败。

## 构建

```bash
lake exe get_cache   # 取公开库与其依赖的预编译产物
lake build           # 构建库与全部严格消费者（含公理审计）
```

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 维护方式

本仓是按主线冻结的快照，来源提交与逐处改动记录在 `NOTICE`。研究本身（问题卡、研究稿、后续增量）仍在原研究仓进行；本仓的模块路径与命名空间已按 `NOTICE` 所述改写，回原仓对照时请以该提交为准。
