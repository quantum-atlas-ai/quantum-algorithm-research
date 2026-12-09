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

## `ExplicitQLSQueryToGateGap`（26 个模块）

命名空间 `ExplicitQLS`，不带回公共前缀。

- 下界侧：`complementary_degrees`、`upper_mask_degree`、`lower_mask_degree` 给出固定重量图包含边的度数；`fixed_weight_budget` 在正重量差与组合数形式的进度预算下推出整数查询不等式；`triangular_solution` 核验非零缩放下的显式三角块解；`sign_error_budget` 把错行数转换为平方二范数误差下界；`final_overlap_bound` 把加权重叠上界定为 `31 / 32`；`query_charge_of_edge_overlap` 用每次查询的进度损失推出累计查询下界。
- 上界侧：`BatchedLookupRichardson`（`richardson_relative_error` 从零迭代到相对误差合同）、`RichardsonMatrixPromise`（由原矩阵的双侧欧氏范数承诺得到转置的收缩性与 `1 - c²` 收缩界）、`PaidScan`、`BitonicCorrectness` 与 `BitonicWords`（递归 Batcher 日程对任意自然数键排序）、`ScanWords`（前缀扫描编译为 X、CNOT、Toffoli，`n` 条记录、`w` 位键时门数与串行深度至多 `3n(14w+8)`）、`BatchLookupWords`、`BatchLookupRegisters`、`PhaseWindow`、`GuardedRichardson`、`FinitePhaseReadout`（折叠窗的概率误差至多 `1/32`）、`QueryProgress`。

边界：上界侧仍需为有限精度 QPE 发射固定基本门序列，并把实际量子乘法的联合估计与总账接到全承诺类的同次迭代；`FinitePhaseReadout` 的门数只计参考线路的局部矩阵。

## `QlsParallelDepth`（86 个模块）

命名空间 `QuantumAlgorithmResearch.QlsParallelDepth`。

- 历史与收缩：`HistoryCompensation`（分段历史的几何补偿时钟，`history_segment_budget`、`compensated_amp_recovers`、`history_success_at_least_half`）、`BellContraction`（归一化 Bell 桥的有限坐标收缩，`three_segments` 按原算子乘积的次序合成两座桥）、`ContractiveHistory`（实与复 Schur 界、Bell 预权消去、试验成功率）。
- 滤波与谱：`FilterLcu`（平方 sinc 乘积的非负系数包络与有限尾的一致界）、`FourierMass`（Parseval 归一化）、`PeriodicFilter`、`WalkSpectrum`（掩码核的两个扇区与奇异值下界）、`MaskedFrame`、`SparseRefinement`、`ScheduledFilter`。
- 线路与记账：`FixedGates` 与 `ThresholdWord`（固定 Hadamard、Pauli X、相位与 CNOT 字母表；SELECT 使能守卫在数值宽度 `w` 下至多 `34w + 2` 个门）、`TicketClock`、`NativeWeights` 与 `NativePlan`（有理 Bell 补偿傅里叶权重）、`PackedRouter`、`PhysicalTape`、`EndpointLower`。
- 端点：`AsymptoticEndpoint` 以 Chia 等的 Theorem 18 作为显式外部估计，在一个具体族上给出二次深度下界。

边界：完整的固定门深度与工作量界仍缺可逆路由器、经认证的票系数生成器、相干票解码器，以及连到最终成功块的受控游走与可变 Bell 激活。

## `SumQLSMinimumEnergyLift`（22 个模块）

命名空间 `SumQLSRound2`、`SumQLSRound3` 与 `SumQLSSat`（含 `Classical`、`Encoded`、`BitStack` 子命名空间），均不带回公共前缀。

- 行空间与谱：`SumQLSRowSpace`（`rowProjection` 表示 `L†RL`，`rowProjection_hermitian`、`rowProjection_idempotent` 在语句写明的 Hermitian 或 Gram 逆假设下成立）、`SumQLSSat`（`satEigenvalue_eq_floor_iff`、`satEigenvalue_nonwitness_gap`：布尔赋值下的谱底等价与单位非见证谱隙）、`SumQLSPrecision`（`regularized_tail_energy` 等有限谱能量不等式）、`SumQLSRound3`。
- 3-CNF 归约：`SumQLSLocalSAT`（坏子句投影的局部秩一张量积与 Hadamard 对角化）、`SumQLSSATFactor`（矩形因子与解码验证的 Born 质量等式）、`SumQLSSATReduction`（单次验证成功率严格大于 `1/5`，独立五次严格大于 `2/3`，无解时必拒）、`SumQLSSATReadout`（`verified_sat_density`）、`SumQLSSATCircuit` 与 `SumQLSSATComplexity`（`nativeSAT_correct`）。
- 编码输入上的统一判定器：`SumQLSBitStack`、`SumQLSBitEncoding`、`SumQLSLiftPacket`、`SumQLSSATCompiler`（`compilation_paid`：成功回复中的工作位与门字都由实际执行付费）、`SumQLSClassical*`、`SumQLSSATUniform`（`encoded3SAT_decider`：有解时接受概率严格大于 `2/3`，无解时必拒）。

边界：在语句写明的混合线路模型中，Lean 的统一结论以编码 3-SAT 的非成员假设为前提；以 3-SAT 完备性推出包含关系的解析论证不在本仓。

## `SymmetricQSPNewton`（1 个模块）

`Basic`：对称 QSP 的受限零初值 Newton 族。形式化精确实旋转乘积、稀疏 Jacobi 候选、标量 Newton 收缩，以及对偶 Chebyshev 支集为 `{0, 2(n+1)}` 的目标的一致残余界。

边界：一般 Chebyshev 系数的 Fréchet 映射、规范的相位与符号约定、有限精度位复杂度未覆盖。

## `QuasistaticQSP`（7 个模块）

命名空间 `QuasistaticQSP`。信号取 `W(x) = e^{i arccos(x) X}`，相位字按完整的 `2×2` 复矩阵在正交归一基 `(|+⟩, i|-⟩)` 下求值，范数为欧氏算子范数。

- `Drift`：`block_error` 给出三次前向查询替换误差的精确范数。
- `Compiler`：`reconstruct`、`Word.hardware_correct`、`compile_quadratic`。对每个奇数查询长度与任意实相位，一个见证给出字面名义等式、实际矩阵导数为零、一致误差界与显式资源计数；编译器使用 `2d+1` 次前向查询、`2d+2` 个物理相位脉冲与 `2d+2` 个直接理想 `X` 门。
- `Parity`：`physical_query_congruence`（查询数模 4 余 3）、`oneQuery_optimal`（三次查询对任意一次查询目标必要且充分）。
- `Spectral`、`Reduction`、`TopFactors`、`Optimal`：`fullDegree_iff_internal_cos`、`fullDegree_robust_gap`、`threeQuery_optimal`、`fiveQuery_optimal`。满 Laurent 次时更长的字是必要的；三次与五次查询目标的最优值分别为 7 与 11，这两条下界要求所有内部名义相位处的余弦非零。

边界：更紧的理想 `X` 门预算、尖锐的二次系数、完整的三次查询分类与任意有限阶构造不在本 Lean 接口内。

## `HamTExtension`（11 个模块）

命名空间 `HamTExtension`。

- `Extension`：`periodic_extension_of_representative` 以全轴光滑代表元构造周期 2、逐点保值的 Banach 值延拓；`periodic_extension_jet` 给出拼接处的全部导数。
- `Clock`、`Residual`：`clock_potential_residual` 控制绕回短弧上的采样误差，积分估计以搬运后导数的形式作为前提使用。
- `Gram`、`Grid`、`EndpointLeverage`、`Obstruction`、`GridGrowth`：归一化的半开样点见证与查询混合界；渐近指数增长依赖语句中写明的网格规模与多项式次数条件。
- `Markov`、`Reflection`、`Oracle`：两种符号输入在时间地址与 Pauli-Z 标签上的 Hermitian 酉补全，以及算子范数差界。

## `LocalLindbladCircuits`（1 个模块）

`FiniteDilation`：来源为 arXiv:2610.05362v1 的 Theorem 3.7 与 §5.4。模块记录一个有限日程（一个系统比特、一个跳跃项、两个周期，每个周期各有一个初始化为真空的永久浴比特），时间有序膨胀是两个显式 Stinespring 酉的乘积。核验的整数账本包括：半跳跃（`p = 1/2`）与全跳跃（`p = 1`）下 `|1⟩` 的激发布居（`full_jump_population_ledger`）、永久标签辅助线路与复用浴的访问计数、单位参数下 Theorem 3.7 的权重形状 `Σ = ν λ τ v_*`、§5.4 的截断（`η = 1/16`、`r = 1`，故 `δ = 1/64`）、枚举深度 `2` 与 Eq. (33) 的宽度参数 `Z_* = 12`。

边界：不证明算子范数占据界、菱形范数信道估计或论文中的换能器。

## `BooleanSemiringMatmul`（1 个模块）

`PromiseFamily`：来源为 Belovs arXiv:2604.05133v1 的 Definitions 4.3、4.7、4.8，Proposition 4.4 与 Theorem 6.16。在松弛的等元素输入上，被计分的指定块不总是 oracle 串的函数，而“是否存在重复字母”这一布尔问题在下面的单元素族上恒真。这里的定理给出严格与松弛模型之差的精确计数，不带渐近包络：读完全部输入符号后仍有至少 `q * (n - 1)` 个隐藏类型未被命中，且全串的一个显式函数达到该计数。`elementDistinctness_n3_q2` 是 `n = 3`、`q = 2` 的精确证书。

边界：不解决布尔半环矩阵乘法，不展开 Theorem 6.16 之后的搜索到判定句，也不去掉查询下界的字母表假设。

## `CouplingQsampleLifting`（7 个模块）

命名空间 `QuantumAlgorithmResearch.CouplingQsampleLifting`。维数 `N = n + 3`，状态类型 `State n = Fin (n+3)`。链以概率 `3/4` 重置到零、以概率 `1/4` 循环前移；量子通道是同一 grand coupling 的平稳比 Kraus 提升，时间费用指该通道的调用次数。

- `allowed_reset_shift n` 证明 `AllowedResetShift n`：实际链、平稳律、耦合条件、源 Kraus 对应、CPTP 与 qsample 不动点；合法性不含慢混合假设。
- `reset_shift_counterexample m`：对任意预定时间 `m`，给出经典合流阈值时间恰为一、而实际密度输入经 `m` 次通道后半迹距离至少为 `3/8` 的合法族成员。`no_uniform_fixed_error_time`：不存在对整个族与所有密度初态统一满足误差 `1/4` 的时间。
- `classicalSurvival_eq`（实际矩阵幂下的未合流概率）、`stationary_last_formula`（最后状态的平稳质量恰为 `3 / (4^N - 1)`）。
- `complement_mass_inverse_mass_witness`、`complement_mass_prefactor_lower`：对全部时间与全部密度输入的补质量比较推出 `C ≥ (9/64) / π_min`。

## `SinglePairResistance`（27 个模块）

命名空间 `QuantumAlgorithmResearch.SinglePairResistance` 及其子命名空间。

- 见证与下界：`ResistanceWitness`（`rankOne_drop` 给出秩一更新下读出的精确变化，`directWitness_card`、`paddedWitness_card` 计数分离的相对误差区间）、`ClippedDiffusion`、`ResistancePadding`、`WordQuery`（`average_step_progress`：每次查询的进度损失至多 2；`query_lower_bound`：累计进度给出查询下界）。
- 显式图：`TreeSpectrum`（`tree_mass_le`）、`GraphEnergy`、`DirectGraph`、`MatchedGraphProperties`、`GraphVoltageFlip`、`GroundedPotential`（`existsUnique_grounded`）、`TreeTrial`、`DirectResistance`（`direct_electrical_bounds`：方电流和至多 `2/q`，电阻至多 `2 - 1/q`）、`ExplicitExpander`（`mgg_gap` 把 Gabber–Galil 相关界用于简单 MGG 图的四个前向剪切；`completeMgg_gap` 给出两树图上任意比特赋值的归一化 Rayleigh 隙 `1/1440`）。
- 主结论：`completeMgg_main_lower` 在 `n = 4·4^a - 2` 的具体扩展图上，以相对精度 `1/(2n²)` 给出 `n/10368` 次字查询；`completeMgg_main_upper` 用 `13n` 次物理回复精确恢复电阻。
- 一般承诺类：`PromisedResistance`、`NetworkResistance`（`decode_scan`、`voltage_eq_resistance`）、`AdaptiveQuery`、`POVMReadout`、`MeasuredQuery`（`compile_probability`）、`ComplexQuery`、`ControlledQuery`、`ScanCircuit`、`UniformComplexity`（`fullClass_main_bounds`：全承诺类上测量型复数量子程序的查询下界与扫描上界）。

`MGG/` 下的傅里叶证明改编自 Apache-2.0 项目 `girving/aks`（提交 `c7fb62ed80a4a610f87f34db0082cadbd7c00c9f`，目录 `AKS/MGG`），各模块的说明注明了来源文件；许可文本保留在 `MGG/LICENSE`。

## `FiniteFieldZeroSum`（6 个模块）

命名空间 `QuantumAlgorithmResearch.FiniteFieldZeroSum`。问题模型：给定 `M` 个显式向量 `v i ∈ (ZMod p) ^ d`，输出非空指标集 `I` 使 `∑ i ∈ I, v i = 0`，系数限于 `0/1`，所以域上的任意线性相关不是合法答案。

- `Basic` 固定形式化问题模型，并证明任何均匀搜索算法都必须尊重的阈值事实：`zeroSumFreeFamily_not_hasZeroSumSubsetOn`（`d * (p - 1)` 个向量的极值族没有非空零和指标集，故 `D ((ZMod p) ^ d) ≥ 1 + d * (p - 1)`）、`exists_not_hasZeroSumSubsetOn_of_lt_threshold`、`exists_zeroSumSubset_of_card_le`（有限交换群中至少 `#G` 个向量必有非空零和指标集，即 Davenport 界 `D(G) ≤ #G`，用前缀和的抽屉原理证明）。
- `Olson`（Olson 非消失引理：`∏ (X ^ g i − a i)` 的常数项）、`OlsonFiltration`（Olson 理想幂过滤 O2 与阈值装配）。
- `EGZSearch`（EGZ 块搜索的可计算外壳及其枚举成本模型）、`R1Recursion`（递归状态机与单步合并成本账本）、`Selection`（由抽屉原理的证明得到的可计算选择规则，`firstCollision_isSome`）。

边界：均匀 `poly(np)` 时间内求解的问题仍未解决。

## `GibbsParentHamiltonian`（393 个模块）

命名空间 `QuantumAlgorithmResearch.GibbsParentHamiltonian` 及各模块声明的子命名空间。研究对象是 Gibbs 父 Hamiltonian：把 KMS 对称的 Gibbs 生成元写成非交换一阶算子的正平方积分，比较替换积分权重（CKG 连续权重、DLL 时间平均，以及各自的阻尼形式）后各父算子的能量与最小正谱隙。有限模型与证书复用公开库的 `Qatlib.Concepts.GibbsSource.*` 与 `Qatlib.Papers.GibbsSampl26.*`。

- 有限字证书与单节点谱隙：`FiniteCellWordRecovery`、`FiniteCellWordGap`、`FiniteCellWordClockGap`（`actual_damped_gap_floor`、`diagonal_actual_damped_gap_floor`）与 `DiagonalCellWordCertificate`。
- 三能级固定投影族：`ThreeLevelWordDual`、`ThreeLevelPhysicalBridge`、`ThreeLevelThermalBridge`、`ThreeLevelClockInvariantForm`（`physicalTimeAverage_comparison`）、`ThreeLevelCollisionGap`、`ThreeLevelCollisionCoverage`（`physical_gap_interval`、`spectral_gap_interval`）与 `ThreeLevelOrder201Gap`。
- 三能级完整五变量立方体：`ThreeLevelFullCubeFiniteReduction` 把正性义务化为显式残差矩阵的有限正性；`ThreeLevelFullCubeGap` 的 `clockGap_comparison_twenty_of_finite_PSD`、`physicalGap_interval_twenty_of_finite_PSD` 在该前提下给出 20 倍时钟比较与物理谱隙区间。
- 时钟与有限节点规则：`HarmonicClockLowerBound`（`harmonicClock_card_lower_bound`）、`HarmonicClockAttainment`、`HarmonicThreeNode`、`GaussianClockTrace`、`GaussianClockRayleigh`、`DimerClockGapFloor`、`PairedShellClock`、`CentroidConvolvedRuleData`、`SechDyadicRuleData`、`DllCertifiedNodeSpectrum`（`physicalLocalPauliDllNodePositiveGap`）、`CenteredCkgNodeSpectrum`、`IncrementalCkgNodeSpectrum`、`SymmetricCkgNodeSpectrum`。
- 交换 Pauli 积模型与完整对角模型：`CommutingPauliComparison`（`physicalPauliProductDll_comparison`、`physicalPauliProductCkg_comparison`）、`CommutingPauliEvenComparison`、`CommutingPauliSupportComparison`、`FullDiagonalPauliExactGap`（`fullDiagonalPauli_gaps_eq_population`）、`FullPopulationSpectrum`（`fullPopulationGap_pos`）、`OneAtomGaussianComparison`、`OneAtomQuadraticAccuracy`。
- 阻尼核与跨族比较：`DampedCrossFamilyComparison`（`physicalCkgDampedEnergy_le_dllDampedEnergy`）、`GeneralDllDampedKernel`、`DllDampedKernelGeneral`、`GeneralDllDampedSpectrum`（`physicalLocalPauliDllDampedPositiveGap_formGap`）、`DampedGap`。
- 真正非交换的 Pauli 积 Hamiltonian：`NoncommutingPauliGradient`、`HermitianCommutatorSeries`、`NoncommutingSharpModular`、`IteratedPauliSourceGradient` 给出局部模乘子与嵌套交换子估计；`NoncommutingHighTemperatureComparison`、`NoncommutingCenteredComparison`、`NoncommutingEvenComparison`（`physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime`）、`NoncommutingTenthComparison`、`NoncommutingCkgNodeBounds` 给出 DLL 与 CKG 的能量及谱隙比较。
- 平方梯度恢复：`BalancedCarGradientGap`、`TemperatureCarGradientGap`、`NonorthogonalCarRecovery`、`PartialPolarRecovery`（`partialPolar_gibbs_recovery`）、`LocalRecoveryPhysicalGap`（`physicalDll_positiveGap_of_recoveryFrame`）。
- 能带与慢子空间泄漏：`EnergyBandLeakage`、`LowSpectralBandLeakage`、`LowSpectralTraceLeakage`、`BlockResidualLeakage`、`BlockSpectralCertification`、`CenteredResidualProjection`、`GaussianModeIsolation`。
- 单站点支配与两比特胞元：`ProductStateDomination`（`twoLevelRatio_lt_three_halves` 给出两能级模型的 `3/2` 上界）、`SplitPairDomination`、`EntangledCellGeometry`、`EntangledSchurKernel`、`ExchangeCellFrame`、`ParityCellWordTwo`。

边界：若干结论以语句中写明的有限证书、有限正性或参数窗口为前提，例如三能级立方体的结论只在显式残差矩阵半正定时成立，非交换比较只在各自陈述的参数窗口内成立；完整立方体的数值正性、普遍字证书的构造与问题级的一般谱隙下界没有在本单元内闭合。各模块的假设以其声明为准。

## `GibbsParentForm`（2 个模块）

命名空间 `QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra`。`PauliCommutant` 给出 CSS Pauli 矩阵的基本恒等式，并用 `singleSitePauli_commutant_scalar` 证明与全部单站点 Pauli X、Z 矩阵交换的矩阵是标量；`PauliCommutantFin` 是公开库对应结论的相容命名（`singleSitePauli_commutant_scalar_fin`、`card_regIndexEquiv`），为既有消费者保留原声明名。
