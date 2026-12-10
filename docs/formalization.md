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

## `QSPZeroMarginDeflation`（625 个模块）

命名空间 `QuantumAlgorithmResearch.QSPZeroMarginDeflation`，不回收口径的部分在子命名空间 NoReclaim。研究对象是量子信号处理多项式在单位圆上裕量为零时的谱分解：输入是整数或有理系数的多项式 P，在单位圆上满足 |P| ≤ 1 且有接触点；目标是可执行的有限算法，它返回互补因子 W 的 dyadic 数组，使原多项式的全圆残差不超过 2^-s。各模块围绕同一批实际程序给出正确性、数值精度、扫描费用与空间结论。

- 边界 Cayley 块：`BoundaryCayleyModel` 识别二次整数系数的整个边界块；`BoundaryCayleyClassification` 把有界的二次零裕量输入分成三类（`boundary_cayley_classification_certificate`）；`boundary_cayley_general_source_endpoint` 对每个这样的输入与每个精度给出实际运行的 dyadic 输出，`BoundaryCayleyRotationEndpoint` 把结果旋回原坐标，`BoundaryCayleyKnownPoleComplete` 与 `BoundaryCayleyTailEndpoint` 处理已知极点与严格仿射尾两个子类；`boundary_cayley_rotation_signed_source_endpoint` 另证单位圆上每点的单侧亏量 0 ≤ 1 − ‖P‖² − ‖W‖² ≤ 2^-s。
- 边界根的缩减与重插入：`BoundaryDeflationSweep`（`boundary_deflation_sweep_certificate`）、`BoundaryDeflationMultiplicity`、`BoundaryReinsertionEndpoint`（`boundary_reinsertion_residual_certificate`）；`WrongRoot` 说明换位的根给不出精确剖面；`exact_completion_sharpness` 说明所给输入族的每个精确补全都有平方根型的端点敏感性，单位球边界处不存在一致的 Lipschitz 补全界，`saturated_completion_not_lipschitz` 在饱和的二次输入类上给出同样的障碍。
- 剖面与四次 FFT 生成：`ConvexCertificate`（`convex_input_certificate`）、`ZeroMarginFFT`（`convex_zero_margin_fft_residual`）、`CountedCorrectness`、`CountedCost`、`ProfileFFTModel`（`positive_profile_fft_accuracy`）、`ProfileLogSeries`（`positive_profile_log_series_exp`）、`ProfileSchwarz`、`HalfSpectrumModel`、`RegularizedFFTResidual`、`AnnulusFFTError`。
- 环带界：`gram_chebyshev_maximal_open` 与 `gram_strict_cheb_optimal_certificate` 证明 Cauchy 环带剖面在环带上有正实部当且仅当环带半径不超过相应的 Chebyshev 宽度（`gramChebyshevWidth`、`gramStrictChebyshevWidth`），并给出恰好达到边界的饱和输入；`gram_sharp_annulus_obstruction` 对合法的饱和输入给出闭环带内的零点，说明宽度之外没有一致的无零保证。
- 严格零下限的有限算法：`StrictFiniteFourierEndpoint`（`strict_finite_residual`）、`StrictFiniteRatioEndpoint`、`StrictRootSafeEndpoint`、`StrictGramFFTAnnulus`、`StrictGramUniformGrid`、`PaidFiniteRatioEndpoint`（`paid_finite_ratio_resource_endpoint`）；有理点查询 `StrictRationalPointCorrectness`、`CompactRationalPointCorrectness`、`RationalPointSensitivityEndpoint`。
- Gaussian dyadic 整数流水线：`GaussianDyadicAccuracy`（`gaussian_dyadic_round_error`）、`GaussianDyadicOptimized`（基于实部的有限四次 FFT 流水线）、`GaussianDyadicDivision`（`gaussian_natural_division_correct`、`gaussian_natural_division_work_bits`）、`GaussianDyadicReduction`（`gaussian_phase_reduction_correct`）、`GaussianDyadicSplitExp`（`gaussian_split_exp_error`）、`GaussianDyadicSplitResources`（`gaussian_split_all_work_bits`）；NoReclaim 子目录在不回收的位竞技场口径下给出除法、乘法、FFT 与源转换的空间界，例如 `gaussian_division_arena_peak` 与 `gaussian_source_arena_peak_bound`。
- 噪声输入：`NoisyContactLocator`、`NoisyContactProfile`、`NoisyProfileBounds`、`NoisyQuotientBounds`（`noisy_power_quotient_lipschitz`）、`NoisyProfileGamma`（`noisy_profile_gamma_correct`）、`NoisyLocatorGapFamily`、`RetainedInputRobust`（`table_exp_retained_input_robust`）、`NoisyTableOutput`（`table_exp_noisy_output`），以及 NoisyTable 开头的各阶段费用账本模块。
- Hermitian 原生采样链：`HermitianNativeSampling`（`hermitian_native_samples_error`）、`HermitianNativeLog`（`hermitian_native_log_correct`）、`HermitianNativeHalf`、`HermitianNativeExp`（`hermitian_native_exp_correct`）、`HermitianNativeCircle`、`HermitianNativeCompletion`、`HermitianNativePrecision`、`HermitianNativeSelectedSource`、`HermitianNativeSplitExp`（`hermitian_native_split_series_parameter_bound`）与 `HermitianNativeSplitSource`（`noisy_profile_native_split_completion_correct`）。
- 参考求解与 QSP 对应：`RHWHankelSolve`（`rhw_hankel_real_inverse`）、`RHWHankelStability`（`rhw_hankel_solution_stability`）、`RHWHankelEndpoint`、`RHWFixedSolveModel`、`RHWParameterModel`、`RHWFiniteAtanModel`；`rhw_qsp_bridge_original_response` 在实偶 Chebyshev 响应在区间 [0, 1] 上的幅值小于 1 且外因子规格给定时，把该响应等同于 QSP 桥接算子的虚部。
- 表生成与费用账本：`TableExpLifetime`、`TableExpRetained`（`table_exp_retained_certificate`）、`TableGenerationLifetimeModel`。

边界：多数结论以语句中写明的精度条件、网格、字长或剖面前提成立，例如 `hermitian_native_log_correct` 要求首变换的误差小于剖面的正下界；从目标精度自动选出全部参数，以及任意次数与一般噪声输入下的完整资源界，没有在本单元内闭合。各模块的假设以其声明为准。

## `RitzAccess`（10 个模块）

命名空间 `QuantumAlgorithmResearch.RitzAccess.CircuitPipeline`。五个模块各配一份数据模块，都是带 module 头的文件，只对外导出公开的部分。它们接续公开库 `Qatlib.Concepts.MatrixAccess.RitzPipeline` 的布尔 DAG 线路层：`BooleanDAGRoot`（`boolean_root_value`、`boolean_root_resources`）是平方根字，`BooleanDAGSignedExpression`（`boolean_signed_expr_value`）是带符号表达式，`BooleanDAGTableThreshold`（`boolean_table_threshold_value`）是查表阈值，`BooleanDAGWordEncoding`（`boolean_word_encode_value`、`boolean_signed_word_encode_exact`）与 `BooleanDAGSignedLowWord`（`boolean_signed_word_low_value`）是字编码与低位字。每个部件都证明数值读回、资源与相干合法性。

## `MultivarQsp`（3 个模块）

命名空间 `QuantumAlgorithmResearch.MultivarQsp.EncodingCore`。`PositiveCoefficientScaling` 证明系数乘以正常数 u 后，总质量、相位制备与 LCU 酉按同一因子缩放（`coefficientMass_positive_scale`、`coefficient_lcu_positive_scale`）；`RationalWeightBitWidth` 给出有理权重数据的 dyadic 取值与位宽（`rational_weight_data_actual_bit_width`）；`PairedPrepareConsumers` 是成对制备读出的消费者（`paired_readout_hadamard`、`testPhase_unitary`）。

## `RitzQuantumAccess`（325 个模块）

命名空间 `QuantumAlgorithmResearch.RitzQuantumAccess`。研究对象是二维周期网格上 Q1 有限元离散的算子，以及访问这些算子所需的量子线路；网格规模记为 N，多数结论对任意正 N 成立，块编码结论主要限于 N = 2^n。

- 网格与 Fourier 坐标：`Q1GridCoordinates`、`Q1GridRitz`（`q1_grid8_ritz_inverse_difference`）、`Q1GridSchur` 从装配矩阵出发；`Q1PeriodicFourier`（`q1_grid_fourier_diagonal`）给出周期 Q1 矩阵的完整 Fourier 对角化，`Q1PeriodicTensor` 给出二维张量框架；`Q1ReducedTransfer`（`q1_periodic_reduced_transfer_2d_norm`）证明约化转移是压缩映射并保持常数模。
- 块编码：`Q1GlobalFrequencyRitz`（`q1_global_frequency_ritz_approximate_block_encoding`）在频率坐标下编码 Ritz 修正；`Q1NodalDirectAccess`（`q1_nodal_direct_access_block_encoding`）在节点坐标下编码约化 Ritz 算子 `q1PeriodicReducedRitz2D`；`Q1NodalGreenAccess`（`q1_nodal_green_access_block_encoding`）、`Q1NodalNewNodeAccess`（`q1_nodal_new_node_access_block_encoding`）、`Q1MassAmplitudeAccess`（`q1_mass_amplitude_access_block_encoding`）、`Q1TransferAccess`（`q1_transfer_access_block_encoding`）与 `Q1TransferTensorAccess`（`q1_transfer_tensor_block_encoding`）以同一方式给出 Green 算子、新节点提升、质量振幅与转移算子的块编码。线路由 `Q1LSBQFT`（`q1_lsb_qft_positive_matrix`）、`Q1NodalQFT`（`q1_nodal_qft_original_W`）的傅里叶字和 `Q1ComputedMean`（`q1_computed_mean_corner`）的均值字组成。
- 资源：`Q1GeneralAccessResources`、`Q1NodalDirectComplexity`（`q1_nodal_direct_access_polynomial_resources`、`q1_nodal_direct_access_absolute_precision`）、`Q1NodalGreenComplexity`、`Q1NodalNewNodeComplexity` 与 `Q1MassOriginalAbsolutePrecision` 给出全部门数与线宽的多项式界，以及达到绝对精度 2^-b 的参数选择。
- 加权胞元与 Schur 补：`Q1WeightedCellAssembly`、`Q1WeightedCellTransfer`（`q1_weighted_cell_mass_galerkin`）、`Q1WeightedCellEnergy`（`q1_weighted_cell_mass_posDef`、`q1_weighted_cell_pencil_posDef`）、`Q1WeightedCellParity`、`Q1WeightedCellHarmonic`（`q1PairedCellHarmonic`）与 `Q1WeightedCellRitzCorrection` 从逐胞元的 Gram 和出发，经奇偶坐标与调和延拓得到 Schur 补、它的正定性与 Ritz 修正；`Q1LayeredCellFourier`（`q1_layered_transverse_unitary`）处理分层矩形装配与横向 Fourier 变换；`Q1NodalNewNodeSchurStability`（`q1_nodal_new_node_schur_stability`）证明节点 Schur 矩阵正定、范数不超过 4 且其逆的范数不超过 108。
- 移位 Schur 与参考根：Q1ShiftedSchur 开头的模块给出移位 Schur 权搜索、概率稳定性（`q1_shifted_schur_actual_probability_error`）与逆目标，`Q1ReferenceRootPower`、`Q1ReferenceRootPhysicalError` 给出参考根与付费幂，`Q1GeometricStoppingLaw` 与 `Q1GeometricSelectorMiddle` 给出几何停止律与选择器。

边界：块编码的归一化与误差以各自语句为准；任意 N 上的廉价 QFT、完整的线路工厂与图灵机费用、输入输出的物理转换，以及一般三维或非均匀系数的情形不在覆盖范围内。各模块的假设以其声明为准。

## `Concepts/GraphDecomposition`（6 个模块）

四个模块在命名空间 CircuitSimulationCostFrontier 中，两个在 `QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder` 中。`SignatureBound` 研究 GF(2) 上的割签名：`natCard_range_mulVecLin` 给出矩阵值域大小的基数码形式，`signature_card`（`signature_card_le`）给出割矩阵的秩与签名像大小的关系，`cutRank_le_fullRank` 比较子图割与全图割的秩。`BagDPBound`（`stepCost_le`、`totalCost_le`）界定袋动态规划单个节点的转移费用，`JoinCostBound`（`tableSize_le`、`joinCost_le_leaf`）界定分解树的汇合费用，`UpperBoundLaw`（`tableEntries_le`、`total_table_le`）证明内部节点割秩不超过 w、兄弟叶两两不相交且叶集合于 A 时，表项总数不超过 |A|·2^w。`FiniteShellSums`（`localized_pair_sum_le`、`geometric_shell_norm_sum_le`）与 `SymmetricIncidenceCommutatorBudget`（`norm_nested_sum_le_of_overlap_rows`）给出对称乘积三次缺陷的局部化壳层和与关联界。

边界：这些是上界与组合恒等式，不包含把图实际分解成给定割秩的树的算法，也不包含下界。

## `DenseHistory`（300 个模块）

命名空间 `QuantumAlgorithmResearch.DenseHistory`。滤波、求积与时钟部分在子命名空间 FilteredEvolution 与 Clock，二进制时钟、边界 Majorana、Taylor 字和付费振幅估计各在自己的子命名空间，另有少量声明直接位于根命名空间。研究对象是密度矩阵在 Heisenberg 演化下对可观测量的时间积分 J = ∫ tr(O(t) ρ) dt：目标是误差 ε 下的可执行估计算法、它的误差预算与查询和门费用，以及在相同访问模型下的查询下界。

- 零频密度增广：`ZeroFrequency`（`density_generator_identity`、`zero_mode_readout`）指出恒等算子是密度生成元不可避免的零频模；`ZeroModeNormalForm`（`densityLiftMatrix`、`zeroAwareAugment`）给出密度提升的增广正规形，`AugmentedZeroMode`（`augmented_zero_mode_not_diagonalizable`）证明零频增广块不能对角化；`ZeroModeExponential`（`zero_aware_normal_exponential`）给出增广传播子的分块指数，`ZeroModeNorm`（`block_shear_norm`）与 `ZeroModePropagationNorm`（`density_canonical_propagator_norm`）给出它的范数；`ZeroModeCanonical`、`DensityCanonicalEnvelope`（`density_kernel_norm_le_one`）与 `DensityCanonicalReadout`（`density_canonical_integral_readout`）给出含零频贡献的典范积分读出。
- 谱积分与滤波：`SpectralIntegral`（`phaseIntegral`、`mode_integral_zero_split`）把单个频率的积分写成闭式并把零频部分分开，`SpectralStability`（`phase_integral_norm_le_gap`、`phase_integral_frequency_error`）给出它对时长与间隔的范数界和频率扰动误差，`DiagonalReadout`（`diagonal_readout_mode_signal`）把它接到对角 Hamiltonian；`BohrGapFilter`（`spectralCoordinates`、`energyProjector`）定义谱坐标、能量投影与可观测量的 Bohr 间隔；`TentFourier`（`tent`）、`SincKernel`（`sincPower`）与 `SincClockBounds` 建立正 sinc 幂核，`FilteredQuadrature`（`scaledSincKernel`）、`PolynomialNormalizer`（`rationalSincPolynomial`、`rationalNormalizer`）与 `ClockWeightThreshold` 给出它的有理多项式近似、归一化与阈值。
- 有限窗与中点时钟：`FilteredEvolution`（`timeIntegral`、`windowEstimate`）在实 Banach 空间中定义时间积分与有限窗估计，`FilteredHamiltonian`（`hamiltonian_window_error`）证明 Hamiltonian 系统的时间积分与窗估计之差不超过 3|T|(1 − 窗质量)‖O‖，`MidpointQuadrature`（`midpointMean_error`、`uniformMean_error`）给出 Lipschitz 被积函数的中点求积误差 L/(4N)；`FilteredClock`、`FilteredClockAccuracy`（`hamiltonian_local_polynomial_clock_budget`）、`NormalizedClockAccuracy`、`RationalClockAccuracy`（`rational_clock_error_bound`）与 `FiniteInputConsumer`（`hamiltonian_finite_input_clock_budget`）把局部多项式时钟、有理归一化和有限输入下的误差预算接到原积分。
- 局域性：`LocalIsingModel`（`localZZHamiltonian`、`local_zz_readout_integral`）给出三站点的 Z/ZZ 模型并证明估计目标就是实时间的 Hamiltonian 积分，`ChainRegroup`、`ChainReadout`（`chain_readout_integral`）与 `IsingReadout`（`ising_integral_eq_real`）处理开链的重组与对角 Pauli 积分；`PauliChainLocality`（`locality_bound`）证明任意长开 Pauli 链上截断链与全链的 Y 期望之差随截断半径 R 按 2^(1 − R) 衰减，`WeightedLocality` 与 `LocalityComparison`（`hamiltonian_comparison`）给出交换子界下的 Duhamel 比较，`bohrGap_clock_budget` 把它合成只用静态局域证书的时钟预算。
- 二进制与 Pauli 时钟字：`DyadicClockPulses`、`DyadicClockPulseFlow` 与 `DyadicPauliClockEvolution` 给出 dyadic 脉冲描述符和原 Hamiltonian 的有限相干中点时钟演化；`ClockHorner`、`ClockHornerData`、`ClockIntegerPolynomial`、`ClockThresholdData`、`ClockNativeDiscrete`、`ClockNativeInstructions`、`ClockPaidReadout` 与 `ClockReadout` 把时钟系数字实现为有限指令并给出付费读出；`BinaryClockSignalWord`、`BinaryClockSingleCU`、`BinaryClockPhysicalTime`（`evolution_physicalTime`）、`BinaryClockPurifier` 与 `BinaryClockSignalCost` 给出 q + 1 个有理时间片的二进制中点 history 字、单层受控 oracle 接线、原 Hamiltonian 的物理时间、任意 purifier 上的提升和查询账本。
- Pauli 演化字与读出：`FinitePauliPlacement`、`FinitePauliSourceWord`、`FinitePauliSelectAction`、`FinitePauliTotalEvolution`、`FiniteKnownControlWord` 与 `FinitePredicateControl` 给出三线 Pauli 放置、源字与 SELECT 作用、总演化以及外控和谓词控制字；`PauliFiniteInputEvolution`、`PauliFiniteControlledEvolution`、`PauliFinitePulseSequence` 与 `PredicatePauliPulseSequence` 给出脉冲序列及其受控版本；`PauliEstimator`（`fairPauliLaw`）、`ObservedPauliTrial`、`CertifiedPauliReadout`（`local_pauli_certified_integral_median_error`）、`PreparedPauliReadout`、`SequentialReadout` 与 `WireReset` 给出公平 Pauli 基测量的 Born 律、单次试验、证书表读出、顺序重复与导线重置；`PauliClockIntegralAlgorithm`、`PauliClockThreeAEMedian`、`PauliClockThreeReadout`、`PauliClockReadoutPrecision` 与 `RoundedPauliClock` 把 Pauli 时钟信号接到三次振幅估计的中位数及其精度调度。
- Taylor LCU 字：`TaylorHamiltonianPolynomial`（`matrix_exp_remainder`）给出矩阵指数的 Taylor 余项，`TaylorLengthWeights`、`TaylorLengthFlags`、`TaylorPrefixMasses`、`TaylorPrefixNode`、`TaylorTreeAddresses` 与 `TaylorMassTreeWord` 给出长度分布与概率树字，`TaylorActualLCU`（`prepareWord`、`selectMatrix`）、`TaylorReferenceLCU`、`TaylorSelectWord`、`TaylorPreparationOperator` 与 `TaylorQueryZipper` 给出实际的 PREPARE、SELECT、制备算子与查询方向，`TaylorCoherentOAA`（`amplify`）、`TaylorCoherentRepeat`（`repeatWord`）、`TaylorFiniteEvolution` 与 `TaylorRationalEvolution` 给出相干放大、重复以及有限精度下的演化。
- 边界 Majorana 积分：`BoundaryMajoranaAlgebra`（`gamma`、`gamma_productMatrix`）给出开链 X 场与 ZZ 键基下的 Majorana 代数，`BoundaryMajoranaGenerator`、`BoundaryMajoranaIntegral` 与 `BoundaryMajoranaFlow` 给出行生成元、Bochner 矩阵积分与连续流。稠密 ODE 路线由 `BoundaryMajoranaTaylorTable`、`BoundaryMajoranaDyadicKernel`、`BoundaryMajoranaDoublingStability`、`BoundaryMajoranaGivensWord`、`BoundaryMajoranaTailWord`、`BoundaryMajoranaIntegralAlgorithm` 与 `BoundaryMajoranaODEAccuracy`（`observable_integral_error`）组成，稀疏作用路线由 `BoundaryMajoranaSparseAction`、`BoundaryMajoranaSparseStep`、`BoundaryMajoranaSparseOrbit`、`BoundaryMajoranaSparseIntegralAlgorithm` 与 `BoundaryMajoranaSparseAccuracy` 组成；`BoundaryMajoranaAEStatistics`、`BoundaryMajoranaAECost`（`grid_power_bound_rat`）与 `BoundaryMajoranaSparseAECost` 给出原生振幅估计的统计与规模界。
- 振幅估计与付费字：`PaidAEProgram`、`PaidAEMedian`、`PaidAEPhysicalStatistics`、`PaidAEThreshold`、`PaidAEPrecision` 与 `PaidNumericalQFT` 给出共同布局下的振幅估计程序、中位数、统计与数值 QFT，`SmallProbabilityAEBudget` 与 `PaidOracleSmallProbabilityAE` 给出小概率的调度与有理解码；`PaidFreshWordProduct`、`PaidThreeWordProduct`、`PaidKnownHadamard`、`PaidKnownReadout`、`PaidFiniteFreshMedian`、`PaidClockPurifierPreparation`、`PaidControlledSeedReflection`、`PaidLocalY`、`PaidPredicatePhase`、`PaidReadoutMark`、`ProjectorSuccessFlag`、`NativeProjectorFlag`、`NativeProjectorFlagBorn` 与 `ProjectorHistoryBorn` 给出不相交物理块上的字乘积、已知字的制备与读出、投影成功标志及其 Born 律。
- 查询下界：`LowRankPositivePhysicalIntegral`、`LowRankPositiveSignal` 与 `LowRankPositiveEstimatorLower`（`forced_integral_estimator_queries`）对正秩一可观测量的单量子比特困难族给出积分估计在块访问模型下的查询下界；`OneSiteHalmosOracle`、`OneSiteHalmosGap`（`eigenvalue_distance`）、`OneSiteHalmosIntegral`、`OneSiteHalmosReadout`、`OneSiteHalmosEstimatorLower`（`integral_estimator_queries`）与 `OneSiteHalmosGappedLower` 对单站点的 Halmos oracle 族给出同样的下界，`OneSiteHalmosGappedParameters` 给出固定间隔情形的参数选择。

边界：这些模块给出的是同一积分在不同访问模型下的有限程序、误差预算与费用账本，多数结论以语句中写明的间隔、精度、局域半径或剖面前提成立；从原输入的制备、物理读出与多个程序接成同一次执行的完整算法，以及对演化时间的改进或不可改进性论证，没有在本单元内闭合。各模块的假设以其声明为准。

## `LCHSCommutatorScaling`（431 个模块）

命名空间 `QuantumAlgorithmResearch.LCHSCommutatorScaling`，图余项部分在子命名空间 GraphRemainder，控制器在 HybridController 等子命名空间。研究对象是交换子敏感的 LCHS 模拟：一对反对易的酉对合 P、Q 在 ν² = ω² − a² > 0 下的重标度制备及其实现，以及联合选择核、求积与内模拟时的率、比较与障碍。

- 重标度线路：`Evolution`（`physical_evolution_closed_form`）给出带衰减因子的矩阵指数闭式，`Structure`（`anticommuting_loss_structure`）刻画每对反对易对合的损失结构，`Circuit`（`rescaled_lcu_blockEncoding_and_counts`）、`Bounds`（`rescaled_norm_and_inverse_bound`）与 `Success`（`rescaled_lcu_time_uniform_success`）给出显式三项重标度 LCU 线路、质量与范数界和对时间一致的成功概率，`Dissipation`（`physical_evolution_norm_bound`）给出物理指数衰减；`ExactGramModel` 与 `ExactGram`（`exact_gram_bounds`）证明非空寄存器上正向与逆向传播子的 L2 算子范数都等于 √(1 + d²) + |d|。
- 数值前端：`PointwiseWindow` 给出可计算的逐点放大窗口，`CoefficientGeneration`（`rational_rescaled_coefficient_generation`）、`CoefficientError` 与 `Precision`（`rescaled_lcu_approximate_physical_output`）给出有理系数生成、系数扰动与近似输出；`Amplification`（`rescaled_lcu_amplification_budget`）、`ActualAmplification`、`RationalCircuit` 与 `RationalWord`（`rational_rescaled_expanded_amplification`）给出放大预算、有理制备线路与展开的放大字；`TightRadius` 给出与物理半径只差常数因子的可计算半径，`HyperbolicFrontend`（`critical_hyperboloid_identity`）与 `CriticalFrontend`（`critical_radius_rough_bounds`）给出临界相与过阻尼相的前端调度。
- 联合率与障碍：`AmplifiedMPFBlock`（`raw_fourth_order_mpf_gram_identity`、`amplified_mpf_single_branch_error`）与 `ActualAmplifiedMPFProfile`（`rawFourthOrderMPF_noncontraction_and_strang_witness`）给出四阶多乘积公式组合的精确 Gram 恒等式与放大后的误差界；`JointRateConsumers`（`JointKernelQuadratureInnerSpecification`、`joint_kernel_quadrature_inner_comparison`）把核、求积与内模拟的联合率和障碍打包成一个比较规格，`GlobalCertificateBarrier` 与 `JointCertificateBarrier`（`second_moment_barrier_of_error`）给出核矩与正证书的障碍；`JointOptimalSourceQueries`（`expectedSourceQueries`、`recordDistance_le_expectedSourceQueries`）、`JointOptimalCommonSource`（`common_source_resource_lower`）与 `JointOptimalKnownOperations` 给出有限自适应协议中源查询的期望费用下界；`StripExponentialSchedule`、`TensorRealAxisSchedule`（`realAxis_factorial_schedule_bound`）与 `ThresholdArithmeticOuter`（`arithmetic_outer_scaled_block_error_budget`）给出核矩调度与外层块编码。
- 分析结论：`BanachScaleFlow`、`RegularizedCoreFlow`、`NormalFormPicardDefect`、`QuadraticNormalForm`、`AllOrderJetGevrey`、`ZeroFieldFilter`、`TruncatedFilterLocality`、`GeneratorErrorFlow`、`InverseFilterTransport`、`ConditionalGronwallParseval` 与 `PropagatorDuhamelTransfer` 给出连通核 Banach 尺度上的交换子界、有限时域流映射、旋转正规形及其 Picard 残差；`PauliCommutatorProfile`（`pauliDissipator`、`pauliProfileOddFactor`）、`PauliWeightShells`、`AnchoredInfluenceBootstrap`、`InfluenceSchurDecoupling`、`PairedClusterGenerating`、`DarkSemigroupSchur`、`DarkSurvivalCorrelation`、`CoherentBlocks` 与 `DynamicalConditioningComparison` 给出 Pauli 交换子剖面、权重壳层、影响界与暗子空间的 Schur 约化；`OutputWindowScaling`、`PathGaussianWindow`、`CutStateCompiler`、`GaussianPathCompiler`、`InteractionStarPatching`、`SuzukiGeometricBaseline` 与 `LocalityProfileComparator` 给出输出窗、态编译器与 Suzuki 比较基线。
- 图余项：`GraphRemainderOrbit`（`gram_orbit_commutator`）、`GraphRemainderCutQuotient`（`norm_cut_quotient_sub_one_le`）、`GraphRemainderMatchedHorizon`（`compensated_orbit_integral_le`）、`GraphRemainderRelativeLayer` 与 `GraphRemainderWeightedDuhamel` 给出相对 Gram 轨道、割商的范数界与匹配视界下的抵消积分估计。
- 逐位栈机器：`BitStackModel`（`bitStackStep`、`bitStackRun`）定义有限控制位栈程序的执行模型，`BitStackAssembly`、`BitStackMacro` 与 `BitStackComposition` 给出装配、宏与复合；`BitStackArithmetic`、`BitStackMultiplication`、`BitStackLongDivision`（`binary_stack_long_division_execution`）、`BitStackSignedDivision`、`BitStackDyadic`（`binary_stack_signed_dyadic_execution`）与 `BitStackCompare` 实现带符号算术、恢复除法与 dyadic 舍入；`BitStackHornerRound`（`binary_stack_horner_round_execution`）、`BitStackTaylorRecord`、`BitStackGeneratedPhase`（`binary_stack_generated_phase_execution`）、`BitStackPhaseParameters`、`BitStackIntegerCoefficient` 与 `BitStackWeightPrepare`（`binary_stack_weight_prepare_execution`）生成 Taylor 与 Horner 记录、相位、系数和权重数据；`BitStackPreparedWord`（`binary_stack_prepared_word_execution`）把它们接成 PREPARE 与 SELECT，`BitStackTM2`（`program_nodes`、`real_step`）把指令下降到图灵机模型；`BitStackHornerLoopCost` 与 `BitStackRawPhaseCost` 等给出指令步数与位宽界。
- native 字与控制器：`NativeWordBuilderExecution`、`NativeWordMachineExecution`、`NativeWordStackExecution`、`NativeWordCodec`、`NativeWordPlan` 与 `NativeWordResources`（`run_steps_le_clock`）给出把五个有理输入与 Pauli、基态、轮数元数据编译成逐门 native 字的固定程序及其步数和栈高界；`NativeControllerTrialForest`、`NativeControllerLoopTermination`（`original_input_stabilizes`）、`NativeControllerLoopResources`、`NativeControllerSpace`（`step_storage_le_charge`）与 `NativeControllerWholeController`（`whole_controller_specification`）给出带重试上限的控制器及其终止、资源和空间界；`LocalLabelPreparation`（`rational_three_label_prepare_local`）、`LocalPauliSelect`、`LocalSourceReflection`（`local_source_reflection_actual`）与 `LocalWord`（`local_physical_word_actual`）把数值字展开成局部有限门表，`NativeInitializedWord`、`BornTrial`（`rational_born_trial_actual_law`）与 `SampledPhysical`（`rational_sampled_physical_consumer`）给出初始化试验的 Born 律与物理输出；`RetryBudget`、`RetryExpected`（`rational_generated_retry_expected_resources`）、`RetryTail`、`LocalRetry` 与 `InitializedRetry` 给出首次成功重试的燃料与期望资源。
- 测量型多乘积公式与原调度：`MeasuredMPFConsumer`（`measured_frequency_simulation`）对 Hermitian LCHS 频率族给出测量型多乘积公式模拟的联合成功与解码输出，`MeasuredMPFDepthBudget` 以及 MeasuredMPF 开头的其余模块给出深度预算与各项修正；`RawSchedule`（`raw_generated_schedule_correct_and_work`）以及 RawScheduleProducer、RawScheduleDAG 开头的模块给出原输入的无归一化参数前端及其整数调用账。

边界：本单元闭合的是反对易对合族的重标度制备及其实现链。一般 LCHS 任务下核、求积与内模拟的联合最优率及匹配下界没有在本单元内闭合，`JointRateConsumers` 与 `JointCertificateBarrier` 给出的是比较规格与障碍；测量型频率模拟本身不证明外层的耗散积分和频率一致的求积界。各模块的假设以其声明为准。

## `QuantumMaxCut`（1 个模块）

命名空间 `QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair`。`Basic` 只有引理 `map_withDensity_measurableEquiv`：对可测等价 e，带密度的测度沿 e 推移等于推移后的测度带上密度 f ∘ e⁻¹。

## `QuantumMaxCutConstructive`（447 个模块）

命名空间 `QuantumAlgorithmResearch.QuantumMaxCutConstructive`。研究对象是无权简单图 G = (V, E) 上的 Quantum Max-Cut：在量子态上最大化 H_G = ∑ (I − X_iX_j − Y_iY_j − Z_iZ_j)/ 4 的期望，并求可制备态的近似比。本单元属于优化应用的机具，不是通用算法研究的对象；它随 LCHS 分量一起发布，因为随后一批加入的 Trotter 交换子收紧单元引用它的内部机具。

- 模型与边项：`Model` 定义目标比值 `targetRatio`、候选路线的理想比值 `idealRatio`（7679/12500）、有限精度比值 `finiteRatio`（61431/100000）以及 `localGain`、`correlationLower` 与 `certificateGap`；`SingletHamiltonian`（`qmcEdgeTerm`、`qmcEdgeTerm_eq_outerProduct_singlet`）证明按 1/4 归一化的边项恰是单重态投影子；`ScalarCertificate`（`certificateGap_inner`、`idealCertificateGap_left`）与 `MixtureCertificate`（`negativeCorrelation_mixture_bound`）给出标量与混合的代数证书，`PriorCertificate`（`priorCap`）给出一类已有标量证书的上界。
- 小图谱界：`TriangleSpectralBound`（`triangleGramDet`）给出三顶点 Bloch 向量的 Gram 行列式与三角形 `K₃` 的精确谱界；`CliqueCasimirAndBipartiteDecomposition`、`StarBoundsAndGramRounding`（`embeddedTriangleHamiltonian_sq`）、`CompleteFiveAndSubcubicApproximation`、`FiveCycleUnconditionalAndSubcubic`、`SevenCycleUnconditionalAndSixVertex`、`NineCycleUnconditionalAndCutVertex`、`BlockGraphAndSevenVertexApproximation`、`OctahedronAndCompleteSixClassification`、`FiveWheelAndSixVertexClassification`、`SixPageBookAndDoubleRoofedNonagon` 与 `TriangularPrismAndOddCycleChords` 给出圈、完全图、块图和其他小图的谱上界与匹配多面体分解；`PhysicalMatchingSpectralBound`（`weighted_singlet_norm_le_matching_bound`）在每个匹配的权不超过 B 的前提下给出加权单重态和的范数界。
- 舍入与松弛：`GaussianPairModel`、`GaussianDirectionCap`、`GaussianLaplaceRepresentation` 与 `GaussianSameLawMoments` 建立高斯对测度与方向均值，`JointRoundingAndPrecisionBridge` 给出三行 Gram 舍入；`MatchingAugmentedSDP` 给出匹配增广的 Gram SDP 松弛，`MatchedPairEnergy`、`MatchingRelaxationRounding`、`ConservativeMatchingRounding`、`ApproximateMatchingRounding`、`WholeGraphMatchingEnergy`、`SupportFunctionRounding` 与 `GeneralGraphStateRounding`（`generalGraph_quantumState_idealRatio`）把松弛解舍入到匹配与图态，`EndToEndQuantumApproximation` 给出 Pauli-Gram 因子分解、可测匹配选择与无条件比较，`BoundedMatchingSearch`、`MatchingConflictGraph` 与 `RegularizedConflictCycles` 处理匹配的冲突图。
- 态与线路：`PairState`（`canonicalPairState`）与 `PairWordResources` 给出部分纠缠对及其字，`PhysicalGlobalState` 给出真正的 n 比特全局 UPM 态与两比特约化密度矩阵，`UPMMacroPreparation`、`UPMMacroAssembly`、`UPMDensityError` 与 `ExecutableUPM` 给出 UPM 宏的局部线路、装配与密度误差，`LocalMacroCompiler`（`oneWordMatrix`）与 `FixedGateExecution` 给出宏编译器与固定门字母表；`SpinorFrame`、`RationalFrameCoordinates` 与 `PellMeshCoverage`（`meshCodes_cover_su2`）给出自旋框架与覆盖 SU(2) 的有限 Pell 网格。
- 精确有理机器：`PaidDyadicSqrtStep`、`PaidScaledDyadicSqrt`、`PaidClogCeilStep`、`PaidMachinAtan`、`PaidMachinPiSource`、`PaidCayleyPhaseSource`、`PaidRedundantFractionAddition`、`PaidRedundantFractionDivision`、`PaidPellSearchStep` 与 `PaidSchmidtSpinors` 等模块在栈机器上实现平方根、对数、Machin 与 Cayley 相位、分数运算、Pell 搜索与 Schmidt 分解，`PellSelectedR05Word` 与 `PellReciprocalR05Word` 生成固定门的 R05 字，并逐项给出费用与位宽界。
- 有限算法合同：`FiniteAlgorithmContract` 定义 `graphHamiltonian`、操作码解码与目标命题 `CompleteFiniteAlgorithmClaim`。

边界：`CompleteFiniteAlgorithmClaim` 只有定义，没有证明；从图输入出发的生产程序、它的全部费用以及任意简单图上的无条件比值没有在本单元内闭合，候选路线的常数是解析推导值，不是已证的算法保证。把 5/8 的存在性变成有效构造，或严格提高无条件的构造性保证，仍是未解决的问题。各模块的假设以其声明为准。

## `CouplingWarmStart`（62 个模块）

命名空间 `QuantumAlgorithmResearch.CouplingWarmStart`。研究对象是经典耦合的量子提升的 warm start：给定严格正的平稳律 π 与列随机的耦合矩阵 C，`Kernel`（`couplingLift`、`qsampleMatrix`）定义平稳加权的伴随映射，证明它的 m 次幂等于 C^m 的提升，并在加权对角平稳的条件下证明迹保持。完全正性是显式的合法性假设，不是结论。

- 误差界：`Potential`（`survival_le_uniform_potential_exp`）用势函数给出成对存活概率的上界 B·exp(−κm)；`Main`（`paid_coupling_implemented_bound`）给出实现输出与 qsample 矩阵的迹距离界，右端是经典 TV 距离、存活概率、装载误差与每步实现误差之和；`Consumers`（`implemented_paid_preheat_linear`）把经典预热与量子调用分别计费，`OperatorWarm`（`operator_warm_implemented_bound`）处理相干的 warm 参考，`CenteredChi`、`CenteredSupport`、`ChiTrace`、`PureChi` 与 `LaplacianTransport` 给出中心化输入的范数与迹界。
- 硬核模型：`HardCoreModel`、`HardCoreGibbs`（`hcGibbs`）、`HardCoreWeights` 与 `HardCoreRaw` 定义合法位形、Gibbs 律与热浴更新，`HardCoreContraction` 给出 Hamming 距离收缩，`HardCoreEndpoint`（`hcMarginal_stationary`）证明站点平均边缘以 Gibbs 律为平稳律，`HardCoreSchedule`（`hcStageBudget`）给出更新预算，`HardCoreWord`、`HardCoreRegister` 与 `HardCorePhysical` 给出相干更新的门字与物理寄存器。
- 付费实现：`FiniteController`（`hcFiniteController_integer_budget`）给出有界公平比特的预热控制器，`GrandCoupling`（`grandKernel`）给出共享随机映射，`ComparatorFactory`、`FactoryPrecision`（`factoryRationalAmplitude_bounds`）与 `FactoryNativeAttempt` 给出比较器工厂及其舍入误差，`NativeGraph`、`NativeMeasuredRun` 与 `NativePreheatedController` 给出原生图更新字与测量运行，`PhysicalRun`（`hcFullRun_step_error`）给出全 n 比特寄存器上的 CPTP 执行。

边界：迹距离界以装载误差和每步实现误差为前提，不包含这些误差自身的来源；完全正性何时成立由 `CouplingCPCharacterization` 单元研究。各模块的假设以其声明为准。

## `CouplingCPCharacterization`（467 个模块）

命名空间 `QuantumAlgorithmResearch.CouplingCPCharacterization`，一般源的部分在子命名空间 General。研究对象是经典耦合的量子提升何时完全正，以及把这样的提升做成可执行的量子程序。

- 字面耦合：`Core`（`sourceLift`、`IsGrand`）定义三态耦合及其平稳比提升，`Channel`（`sourceLift_eq_measurePrepare`）证明该提升等于测量–制备表达式并由此证明 Choi 正性，`Classical`（`binaryWitness_coupling`）给出经典合法性与 grand 耦合阈值的充要条件，`GrandObstruction`（`gibbs_not_grand`）证明两个字面的五态耦合不容许任何有限共享随机映射。
- 一般源：`GeneralSource`（`IncrementLawEndpoint`）定义一般耦合源，`GeneralWeightedSource`（`weightedLift`、`reshuffled`、`choiWeight`）与 `GeneralWeightedChannel`（`weightedLift_trace`）给出平稳比提升、它的 Choi 运输与迹保持，`GeneralDiagonal`（`weightedLift_fixed_diagonal`）证明不动矩阵的对角元是 π 乘以它的迹，`GeneralPureFixed`（`pure_fixed_phase_representation`）证明每个纯不动密度都是相位调制的 qsample，`GeneralPhaseQuotient`、`GeneralPhaseCharacters` 与 `GeneralPhaseStability` 刻画相位商与相位特征。
- 混合与谱：`GeneralPairSurvival`（`survival`）、`GeneralCoalescenceMixing`、`GeneralDiagonalMixingCriterion` 与 `GeneralDoeblinCouplingCharacterization` 把经典的成对存活与对角目标的亏量联系起来，`GeneralUnifiedMixingDecomposition` 给出相位与合并的统一分解；`GeneralReversibleRayleighQuotientAndSpectralGap`、`GeneralReversibleSpectralAndLazyRefreshBridge`、`GeneralFullQuantumRayleighQuotientAndSpectralGap`（`centeredFullOperator`）、`GeneralQuantumKMSInnerProductAndDetailedBalance` 与 `GeneralFullQuantumDirichletAndPoincareInequality` 给出可逆层面与全算子层面的 Rayleigh 商、KMS 内积、细致平衡、Dirichlet 与 Poincaré 不等式，`GeneralCesaroMixingAndProjectorSynthesis`（`stationaryProjector`）给出 Cesàro 平均与平稳投影子，`GeneralLazyAndRefreshCouplingBridge`、`GeneralUniformMinorizationAndErgodicBridge` 与 `GeneralQuantitativeStepComplexity`（`quantitativeMixingSteps`）给出惰性与刷新耦合、Doeblin 小化与显式步数。
- 图上的源：`GraphModel`、`GraphWeights`、`GraphSource`（`originalGraphCoupling`）与 `GraphSite` 给出色硬核位形、Gibbs 权、热浴耦合与站点 Kraus 算子，`AugmentedLift`、`AugmentedSource`、`FreshStepSemantics` 与 `OriginalTraceDistance` 给出增广提升、重试与迹距离收敛。
- 可执行判定与实现：`RationalGram`、`RationalLDLSource` 与 `RationalLDLComplex` 给出有理 LDL 判据，`DyadicCompiler`、`DyadicSelectWord`、`DyadicOAA` 与 `DyadicScheduleHybrid` 给出 dyadic 有理旋转编译器，`GrandBooleanExecution`、`GrandDAGBuilder` 与 GrandDAG 开头的其余模块给出 grand 源前端、计数数组、清理扫描器及其复杂度账本，`RegisteredScanController` 与 RegisteredScan 开头的其余模块给出登记扫描的控制器与测量续接，`ContextualProgram`、`ContextualImplementation` 与 `ContextualApproximation` 给出上下文步程序及其误差。

边界：多数结论以语句中写明的合法性、不可约、间隔或精度前提成立；`SharedRationalFullQuantumRayleighAndCenteredBridge` 只证明了它列出的第一节。各模块的假设以其声明为准。

## `Concepts/QuantumCircuit`（7 个模块）

`Bennett` 在命名空间 `QuantumAlgorithmResearch.Concepts.QuantumCircuit.Bennett` 中，给出可逆反计算的提升、复制与复制排列；其余六个模块在 `QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget` 中：`KrausWorkspaceReadout`（`complete_kraus_has_unitary_readout`）与 `SuccessReadoutRank`（`choi_rank_eq_successKraus_columns_rank`）给出完全 Kraus 族的工作区读出与成功读出的 Choi 秩，`WeightedChoiCalibration`、`PolarWorkspaceAlignment`（`polar_three_pass_corner`、`polar_three_pass_leakage`）、`DirectionalTargetPrecision` 与 `NormalizedTargetPrecision` 给出加权 Choi 探测、两能级成功角的极对齐与目标精度。

## `Concepts/TrotterCircuitAlgebra`（56 个模块）

各模块在自己的研究子命名空间中（如 TrotterConnectedIsingResearch、TrotterLongRangeResearch、TrotterNearOppositeResearch），这些子命名空间不带公共前缀；多数模块带 module 头，只导出公开部分。`RealMatrixCoordinates`（`realExpProduct`）定义实矩阵坐标与指数字；`ConnectedIsingCoefficientSeries`、`ConnectedIsingFifthLie`（`fifthLieCombination`）、`WeightedFifthLie`（`fourth_fifth_defect_lie`）与 `WeightedFifthCoefficient` 给出连通 Ising 链的规范系数与五阶缺陷的 Lie 恒等式，`ConnectedIsingComplexifiedNorm`、`ConnectedIsingSpectralLog` 与 `ConnectedIsingTraceAlgebra` 给出复化范数、谱对数与迹的循环约化；`LongRangeExpInterval`、`LongRangeLogInterval`、`LongRangeLogExpDecay`（`logExpDecayInterval_spec`）、`LongRangeSuzukiPath`、`LongRangeSegmentSelector` 与 `LongRangeShellBudget` 给出长程相互作用的衰减包络、有理区间与 Suzuki 路径；`NearOppositePolynomialMass`、`NearOppositePolynomialEval` 与 `NonquadraticExponentialStability` 等给出近对角字的多项式质量与非二次族的中心。

边界：这些模块为 `TrotterCommutatorTightness` 提供端点，本身不含该单元的两侧界。各模块的假设以其声明为准。

## `TrotterDissipation`（67 个模块）

命名空间 `QuantumAlgorithmResearch.TrotterDissipation`，全部模块带 module 头。研究对象是由 Hermite 矩阵 H 与半正定矩阵 L 给出的耗散演化。

- 稳定性：`DissipativeSpectrum`（`imaginary_eigenvector_iff`、`spectrum_re_neg_of_no_darkState`）给出耗散特征值与虚轴暗态的判据，`DarkState`（`not_exponentiallyStable_of_darkState`）与 `Stability`（`exponentiallyStable_iff_no_darkState`）证明指数稳定当且仅当没有暗态，`DarkStateModel` 给出相应的词汇。
- 成功模型：`Model`（`PreservesTargetRays`、`TraceContractive`、`UniformSuccess`、`conditionNumber`）定义精确投影模拟的单输入成功模型；`PureOutput`、`PureOutputConsumers`（`pureOutput_success_le_conditionNumber`）、`RayRigidity`（`rayCorrect_iff_scalar`）与 `Consumers`（`achievable_uniform_success_iff`）刻画单支模型中可达的一致成功率：它不超过条件数的平方的逆，并且这个界可以达到。
- 确定性近似：`DeterministicQubitModel`、`DeterministicQubitLower`（`deterministic_error_lower_bound`）与 `DeterministicQubitUpper`（`explicit_channel_optimal_error`）给出单份量子比特目标的尖锐确定性近似误差及其显式信道，`DeterministicQubitMatrixModel`（`euclideanConditionNumber`）把它推广到任意可逆矩阵目标，`DeterministicQubitFamilyModel` 给出整个对角族的版本，`DeterministicQutritModel`（`algebraicParameter`）给出一个固定的 qutrit 目标及其代数参数。
- 有限重数与 Kraus 仪器：`FiniteMultiplicity`（`finite_elimination`）、`FiniteMultiplicityBlock`、`FiniteMultiplicityTransport`、`FiniteMultiplicityKraus`、`FiniteMultiplicityKrausConsumers`（`lift_instrument_physical`）与 `FiniteMultiplicitySuccess` 给出有限误差下的重数消去、固定的 Kraus 仪器及其成功概率。
- 归一化目标：`NormalizedTargetLCHS`（`structured_readout_target_precision`）、`NormalizedTargetTwirl`（`quarterPhaseTwirl`）、`NormalizedTargetFourRailDomination`、`NormalizedTargetReadout`、`NormalizedTargetSqrt`、`NormalizedTargetPurification` 与 `NormalizedTargetNativePostprocess` 给出 LCHS 读出、相位 twirl、四轨返回与各种精度；`StructuredLCHSModel` 与 `StructuredLCHSConsumer` 给出结构化的 LCHS 目标，`RationalHardFamily` 给出条件数很大的有理实例。

边界：确定性近似的结论只覆盖写入语句的目标族，是多份、后选择与门费用之外的单份模型；各模块的假设以其声明为准。

## `TrotterCommutatorTightness`（229 个模块）

各模块在自己的研究子命名空间中（如 TrotterConnectedIsingResearch、TrotterPauliResearch、TrotterNearOppositeResearch、TrotterNonquadraticResearch、TrotterLongRangeResearch），合同模块在 `QuantumAlgorithmResearch.TrotterDissipation` 之下。研究对象是二阶 Suzuki（Strang）字与精确指数之差的范数：对若干词族证明误差由首项交换子给出，并在小时间窗内给出相互匹配的上界与下界。

- Pauli 词：`PauliFourthOrderCoefficient`、`PauliBudgetExact`（`budgetPolynomial`）、`OrderedBlockBudget`（`actual_pauli_ordered_upper`）与 `PauliAccuracyVisits` 给出五个 XZZX 块的词的系数、误差与访问次数；`ActualPauliTensorLowerBound`（`actual_pauli_tensor_saturation`、`actual_pauli_tensor_necessary_steps`）在张量幂上给出饱和下界与必要的步数。
- 连通 Ising 链：`ConnectedIsingMajorana`、`ConnectedIsingQuadratic` 与 `ConnectedIsingFrame` 给出 Jordan–Wigner 矩阵、典型反交换关系与 Majorana 二次算子；`ConnectedIsingFifthCoefficient`、`ConnectedIsingFifthLie` 与 `ConnectedIsingFifthNorm`（`actual_fourth_fifth_norm`）给出五阶缺陷的 Lie 恒等式与范数界；`ConnectedIsingUniformLower`（`original_ising_uniform_lower`）与 `ConnectedIsingUniformUpper`（`original_ising_uniform_two_sided`）证明当 n ≥ 2 且 |t| ≤ 1/60000 时，r 步字的误差不小于 n|t|⁵/(40πr⁴)（与 1 取最小），且不超过 6n|t|⁵/r⁴（与 2 取最小）。
- 近对角 Strang 字：`NearOppositeBase`、`NearOppositeLeading`、`NearOppositeTangent`、`NearOppositeErrorSeries`、`NearOppositeBudgetEnvelope` 与 `NearOppositeTensor`（`near_tensor_saturated_lower`）给出一阶变分、收敛的误差级数、前缀预算包络与全 N 饱和。
- 非二次链：`NonquadraticInput`、`NonquadraticLeadingCommutator`、`NonquadraticNoncancellation`、`NonquadraticSaturationWindow`（`saturation_center_error_le`）与 `NonquadraticFullCenter` 给出纵向场链的首项交换子、不消去性与饱和时间窗。
- 长程相互作用：`LongRangeCutoffSelector`、`LongRangeLatticeTruncation`、`LongRangeLatticeSources`、`LongRangeNativeFamilyResources` 与 `LongRangeCertifiedLatticeSimulation`（`certified_lattice_full_target`）给出衰减包络下的截断、原生字与有限格点上的完整目标误差。
- 合同：`Contracts`、`StabilityContracts`（`stability_iff`）、`PureOutputContracts` 与 `DeterministicQubitContracts` 等模块以命题的形式重述耗散单元的结论，供独立的消费者核对。

边界：两侧界只在各语句写明的窗口与词族上成立，常数不是最优的；一般偶阶、局部 observable、非酉乘性、时变高阶与有限门、位、空间等情形仍是残余。各模块的假设以其声明为准。

## `Concepts/BitWordCompiler`（3 个模块）

字位词编译器的三个部件。`NativeRotationSearch` 是被作用旋转块的精确有界经典搜索。`PaidPointwiseScale` 是逐点公共尺度的付费二进移位：二进制倒计数把低位零比特放到已有的幅值库上，同一程序清除耗尽的计数器并写正号。`StackMaterializationCost` 给出在按实际栈扫描时钟计费的库上物化缓存的成本。
## `Concepts/DissipativeDynamics`（5 个模块）

耗散动力学的概念部件。`DarkSpace` 是实际耗散演化的有限暗空间，其相位障碍与实部论证沿用 `TrotterDissipation.DarkState` 与 `TrotterDissipation.Stability` 的证明，有限核交集的归约只用公开依赖。`CayleyDissipation` 是有限 Cayley 能量与谱隙证书。`DarkObservationRank` 是有限暗观测的维数敏感稳定化。`DarkLyapunovMetric` 是耗散度量的中心二次修正。`DarkSquareZeroMetric` 是实平方零链的尖锐度量障碍。
## `Concepts/Probability`（5 个模块）

概率论的概念部件。

- `AdaptiveGaussianInformation`：一批线性观测的核与每个有限谱子空间的交集，其维数损失以观测维数为界；由此得到自适应记录上 Rayleigh 极小极大论证所用的子空间见证。
- `ConditionalDensityBias`：归一化乘积有精确的二阶余项；在条件胞元内取平均消去线性部分，只付出加权的余项。
- `FiniteConditionalEnergy`：有限字母表上的联合参考 `PairRef` 记录边缘与相对于乘积的参考密度；密度缺陷控制交叉相关与两个条件能量之和。本模块还给出正乘积参考的相对熵因子分解。
- `FiniteRelativeEntropyChain`：严格正有限数组的相对熵链式法则，保留纤维提升所用的原名。
- `GaussianPrefixPreparation`：相干新息标签的相对区间质量误差；双侧相对界给出线性于独立标签个数的平方振幅误差，归一化步骤直接使用未归一的区间质量。
## `Concepts/Scheduling`（2 个模块）

两台经典机器的调度与划分的互推。`M1PartitionForward` 由调度提取划分：每条链有专用的量子机器、一次紧接单位反馈操作的单位测量，以及两台经典机器之一上的一个作业，经典截止期为 `B + 2`；这是混合工作流研究稿第 6c 节定理 7 的整数时间族。`M1PartitionBackward` 由两机划分构造调度：见证按原下标顺序从时刻 2 起在每台机器上包装作业，测量从时刻 0 起在各自的量子机器上进行，单位反馈操作从时刻 1 运行到时刻 2。
## `AdaptiveTwoSourceQuantumInverse`（24 个模块）

自适应双源量子求逆的查询下界。各模块的假设以其声明为准。

- 源与预言机：`SourceFamily`、`RotationOracle`、`MatrixRotation`、`RareModeMixture`。
- 有限仪器树：`InstrumentDensity`、`InstrumentDilation`、`AdaptiveCompilation`、`FreeInstrument`、`FreeSchedule`、`HistoryControl`。
- 记录：`RecordAccuracy`、`RecordEnvelope`、`RecordSelection`、`EndpointHybrid`。
- 预算与外推：`QueryBudget`、`InstrumentBudget`、`ActualBudget`、`ActualLowerBound`、`DyadicHardBudget`、`QueryDerivatives`、`ExtrapolationScale`、`GridInterpolation`、`PurifiedExtrapolation`。
- 下界：`OperationalLowerBound`。

## `BlaschkeBaxterExtension`（1 个模块）

`OneFactorCoefficient` 是单因子标量 Baxter 系数，来源为 arXiv:2603.02021v1 第 3.3 节。在外层假设下，标量 Baxter 提取使用 `[z^0](A⁻¹) = A⁻¹(∞)`；本模块在一个显式两点符号上核对该识别，其反射因子在 `1/2` 处有单零点。符号是势 `(F₀, F₁) = (2, 1)` 的归一化外因子 `A(z) = 1 - 2z⁻¹`，故 `A⁻¹(z) = z/(z - 2)`；无穷远处的值是 `X` 与 `X - 2` 首系数之比，等于 `1`；在 `0` 处的 Taylor 展开常数项为 `0`、线性项为 `-1/2`。本模块不假设、也不证明该文定理 1 的有限 Blaschke 扩张。
## `BlochDispersionQuantumPhaseCertification`（55 个模块）

周期材料的 Bloch 色散与量子相位认证。

- 搜索：`BlochSearch` 的线路生成器枚举线与迭代，唯一的材料操作是原始 XOR 读（含逆与终端验证）；`BlochGateIR` 的 IR 与原始位运算使用 Lean 的可执行核心，独立于谱证明；`BlochSearchLaw` 给出已执行搜索的精确 Born 律。
- 证书与分离：`BlochCertificate` 是原代数相位预算，以外部给定的谱分支为前提；`BlochSeparation` 把量子带与同一物理材料预言机上任意固定的自适应随机经典程序作比较，经典正确性只在端点处作为前提，它由完整的相位要求得到。
- 变分问题与能量空间：`BlochCell`、`BlochCellFields`、`BlochCellQuadratic`、`BlochCellPoincare`、`BlochTensorFields`、`BlochTensorWeak`、`BlochReflection`、`BlochHalfIntegral`、`BlochGauge`、`BlochEnergySpace`、`BlochEnergyOperators`、`BlochRayleighCoordinates`、`BlochStackFlow`、`BlochPhysical`、`BlochPhysicalSymmetry`、`BlochCoordinateComparison`。
- 模态与 Schur 消去：`BlochNormalSolve`、`BlochNormalMaximum`、`BlochNormalZero`、`BlochModes`、`BlochModeBounds`、`BlochActualModes`、`BlochActualSchur`、`BlochSchur`、`BlochSchurRayleigh`、`BlochMaterialSchur`、`BlochModalVariational`、`BlochGap`、`BlochTail`。
- 源与层：`BlochSourceEnergy`、`BlochSourceApproximation`、`BlochSourceStep`、`BlochSeparatedEnergy`、`BlochOddCosines`、`BlochSliceFourier`、`BlochTangentialFold`、`BlochTangentialModeField`、`BlochTangentialPairing`、`BlochLayerBinding`、`BlochLayerEnergy`、`BlochLayerFlow`、`BlochLayerIntervals`、`BlochZeroLayerEnergy`、`BlochCutoffGenerator`、`BlochRaw`、`BlochPeriodicFlux`。
- 搜索线路与读出：`BlochSearch`、`BlochGateIR`、`BlochGateExecution`、`BlochReadout`、`BlochSearchLaw`、`BlochDiffusion`。
- 证书与经典比较：`BlochCertificate`、`BlochClassical`、`BlochSeparation`。

## `ConstrainedQaoaMixerAdvantage`（1 个模块）

`K4DepthOne` 是 `K₄` 上两种独立集混合器的深度一 Taylor 账本。可行独立集是空集与四个单点集（下标 `0` 为空集，`i > 0` 为单点集）；flip-or-void 是星形邻接，flip-or-stay 保留这些非对角翻转并在每个单点集上放对角权重 `3`。`quadCoeff` 是深度一期望基数的二次 Taylor 系数，`degreeFourNumerator` 是四次系数的 `12` 倍。两种混合器的二次系数都是 `4`，四次项分子为 `-64` 与 `-100`，故四次间隙为 `3` 且有利于 flip-or-void。本文件不证明闭式与预算上确界。
## `DynamicFixedCoreResistanceReuse`（75 个模块）

复用固定核心的动态电阻计算。各模块的假设以其声明为准。

- 图与树结构：`BreadthTree`、`RootedTreeCycles`、`HeavyChainLayout`、`WeightedBlockTree`、`PreparedTreeSolve`。
- 精确参考实现：`GroundedGraphEnergy`、`GroundedGreen`、`GroundedResistance`、`RationalGreen`、`ElectricalFlowOptimum`、`RealMatrixForms`、`ReferenceResistanceMetric`、`GreenWordRound`。
- 环更新与缓存：`CycleConvergence`、`BlockCycleExecution`、`CycleAccessTrace`、`IntegerCycleSolver`、`IntervalCycleCache`、`CachedCycleRun`、`WordCachedSolver`、`FlowCorrection`、`CoupledElimination`。
- 电阻与电压读出：`CachedResistanceEnergy`、`CachedVoltageError`、`TreeVoltageReadout`、`ThreeSolveReadout`、`GluedReadout`、`ShiftedBuckets`、`ResistanceParity`、`ResistanceRound3`。
- 消去：`StarElimination`、`WordStarForest`、`WordStarSpectrum`、`IndexedPivotGraph`、`IndexedPivotHistory`、`PivotCliqueAverage`、`PivotConditionalVariance`、`PivotSpectralHistory`、`WordPivotSpectrum`。
- 随机种子与票据抽样：`FiniteSeedProbability`、`FiniteTicketSampling`、`FiniteWordRejection`、`BoundedTicketLaw`、`CappedModuloDraw`、`AdaptiveTicketRun`、`TicketCoupling`、`FloatingTickets`、`FloatingHarmonic`、`FloatingSchedule`、`FloatingTicketCoupling`、`FloatingEliminationTape`、`RationalTicketAlignment`。
- 集中与谱抽样：`SketchConcentration`、`SignedSketch`、`AllPairsSketch`、`SpectralSampling`、`StarSamplingConcentration`、`TicketSpectralSampling`、`IndexedSpectralSampling`、`BoundedSeedConcentration`、`AdaptiveSpectral`、`LayeredEnergy`、`LayeredSeedRun`。
- 执行与存储：`BatchHierarchy`、`SizedBatchExecution`、`OnlineTableExecution`、`ScoreTree`、`CountedSparseReadout`、`IndexedRoundedOutput`、`IndexedMatchedStar`、`DyadicInterval`、`DyadicWordEmbedding`、`IndexedPrefix`、`CandidateWords`、`GridSearch`。

## `GibbsSampling`（1 个模块）

单元只有 `GibbsSampling/SamplingCost/QuantumMixingSourceBounds` 一个模块，给出吉布斯采样费用部分所引用的量子混合源界：参考纯化吉布斯向量（前两个分量是两个 Gibbs 权重的平方根）、参考代理判别式作用在该向量上的两行取值，以及参考密度到零哈密顿量 Gibbs 密度的 Schatten 一范数距离不能为零等辅助结论。模块没有整体的模块说明；各结论的范围以其声明为准。
## `KoopmanPopulationResidualQuantumCertification`（45 个模块）

Koopman 算子剩余布居的量子认证。`ExecutionTape` 中理想执行与原始查询计数共用一条带，每个输运指令是填充二进地址上的可逆 XOR 字；`DoubleReflection` 把两个正交投影的游走分解为二维旋转平面；`KoopmanDeviceCertificate` 给出付费设备的有限一致输运与投影相位检验合同；`KoopmanPopulationThreshold` 的布居阈值取在实际字典上，并完整换基到设备读出所依据的奇异方向。各模块的假设以其声明为准。

- 游走与读出：`DoubleReflection`、`LCUWalk`、`InputReflection`、`InputStart`、`InverseFourier`、`FourierOutcome`、`PhaseEstimation`、`PhaseMark`、`SingularWeights`、`ProjectedLCU`、`ProjectedModes`。
- 设备合同：`KoopmanDeviceCertificate`、`KoopmanPopulationThreshold`、`IdealDetector`、`PhysicalDetector`、`KoopmanComplexGap`、`KoopmanTransparentRound3`。
- 原生字与可逆输运：`BooleanNative`、`NativeWord`、`PaidNativeWord`、`WordExecution`、`ExecutionTape`、`DeviceXor`、`FlaggedTransport`、`XorNative`、`PrefixControl`、`ClockNative`、`ClockCircuit`、`Synthesis`。
- 制备与旋转编译：`PreparationNative`、`PreparationSemantics`、`PreparedReflection`、`RotationNative`、`PaidRotation`、`TreePreparation`、`PackedArithmetic`、`SeedConversion`。
- 检测器与谱界：`MargulisDetector`、`MargulisFrequency`、`MargulisKeep`、`MGG/Correlation`、`MGG/DFT`、`MGG/Young`、`MGG/YoungAssembly`、`MGG/YoungDefs`。

## `LCHSNormalizedPreparation`（48 个模块）

归一化 LCHS 制备。

- 下界：`G14SprintLower` 给出自适应制备预言机在物理奇异标架下的下界，`G14SprintLowerExpected` 是制备控制器实际的最坏情形期望费用，`G14SprintLowerProtocol` 是实际前向–伴随仪器协议的查询截断。
- 编译障碍：`G14SprintObstruction` 说明当目标概率不是二进环元素时，搜索公用的三字母 Clifford+T 字母表 `{H, T, T†}` 的编译器不可能是多项式位工作的编译器：长度 `ℓ` 的字矩阵的每个元素形如 `(X + Y√2)/2^ℓ`，对目标 `1/3` 概率与 `1/3` 的距离至少为 `1/(6·16^ℓ)`，故满足认证误差 `6/2^b` 的字满足 `2^b ≤ 36·2^(4ℓ)`。
- 比较：`G14SprintComparison` 在同一编译方案、同一预言机对与同一测量缓存控制器下，与同输入的三项 LCU 实现作比较，不对其他 LCU 实现声称最优性；有限 shot 精度与成功概率下限仍是前提。
- 制备查询下界：`G14SprintLower`、`G14SprintLowerAdaptive`、`G14SprintLowerControlled`、`G14SprintLowerExpected`、`G14SprintLowerLimit`、`G14SprintLowerMachineTarget`、`G14SprintLowerPair`、`G14SprintLowerPhysical`、`G14SprintLowerProtocol`、`G14SprintLowerReadout`、`G14SprintLowerTarget`。
- 设置与旋转综合：`G14SprintSetup`、`G14SprintSetupCompile`、`G14SprintSetupRaw`、`G14SprintSetupRotation`、`G14SprintSynthesis`、`G14SprintSynthesisAccuracy`、`G14SprintSynthesisAssembly`、`G14SprintSynthesisBisection`、`G14SprintSynthesisLedger`、`G14SprintSynthesisNode`、`G14SprintObstruction`、`G14SprintObstructionBridge`。
- 发射字与反射布局：`G14SprintReflectionLayout`、`G14SprintReflections`、`G14SprintReplay`、`G14SprintTotalShot`、`G14SprintExecutionWord`、`G14SprintExecutionState`、`G14SprintActiveObstruction`、`G14SprintActiveObstructionCompiler`、`G14SprintSourceMask`。
- 测量型执行与 LCU 比较：`G14SprintExecutionCache`、`G14SprintExecutionLCU`、`G14SprintExecutionLCUNative`、`G14SprintExecutionLCUShared`、`G14SprintExecutionRetry`、`G14SprintExecutionTrace`、`G14SprintCoherentBlocks`、`G14SprintComparison`、`G14SprintComparisonCharges`、`G14SprintComparisonFrames`、`G14SprintComparisonWindow`。
- 原生帧费用与缓存：`NativeCachedDataInput`、`NativeStaticFrameCost`、`NativeTemplatePairLoad`、`PointwiseCachedBootComparison`、`SequentialCacheTape`。

## `MultivarNorm`（286 个模块）

以原始预言机访问合成多变量多项式的范数与费用，共 286 个模块，按前缀分为八族；各族的模块名如下，族的说明取自各模块的模块说明。各模块的假设以其声明为准。

- 变幅与列对偶证书（6 个模块）：可变幅值证书、原查询滤波与不带固定 Frobenius 覆盖的直接算子范数证书；列访问与行访问的伴随对偶。模块：`AdaptiveQuadraticCertificate`、`AdaptiveQuadraticData`、`AdaptiveQuadraticFilter`、`AdaptiveQuadraticNorm`、`ColumnDualData`、`ColumnDuality`。
- 联合访问、单查询宏与多项式反馈（23 个模块）：四个转移角、单一原始身份通道的存储布局、证书条件化的原始查询多项式线路与滤波、带辅助数值门的一次原始查询宏、实现整个 NC 多项式的系数反馈与实际 heralded 滤波。模块：`JointAmplification`、`JointAmplificationData`、`JointCircuitData`、`JointMemory`、`JointMemoryData`、`JointMemoryFilter`、`JointPacking`、`JointPackingData`、`JointPackingFrames`、`JointPolynomialCircuit`、`JointPolynomialFilter`、`LedgerBitAddition`、`MatrixNormalizationError`、`NormalizationData`、`NormalizationError`、`OneQueryConstructed`、`OneQueryData`、`OneQueryMacro`、`OneQuerySignal`、`OneQuerySignalData`、`PolynomialFeedback`、`PolynomialFeedbackWord`、`PolynomialPostselection`。
- 二次证书与尖锐范数（34 个模块）：非交换二次型的有理证书、xy 与混合字在原联合域上的尖锐范数与物理可达者、两种混合符号的一致尖锐上界、加权混合范数、归一化与压缩下界、两查询混合变换。模块：`QuadraticBinomialCertificate`、`QuadraticBinomialData`、`QuadraticBinomialFilter`、`QuadraticBinomialNorm`、`QuadraticCertificate`、`QuadraticConsumer`、`QuadraticData`、`QuadraticFamilyCertificate`、`QuadraticFamilyData`、`QuadraticFamilyFilter`、`QuadraticFilter`、`QuadraticGuardBarrier`、`QuadraticJointNorm`、`QuadraticMixedBound`、`QuadraticMixedNorm`、`QuadraticMixedObstruction`、`QuadraticMixedPhysical`、`QuadraticMixedSharpData`、`QuadraticMixedSharpNorm`、`QuadraticMixedSharpObstruction`、`QuadraticMixedSharpPhysical`、`QuadraticMixedWitnessData`、`QuadraticNormAttainer`、`QuadraticNormData`、`QuadraticRaw`、`QuadraticScaledFilter`、`QuadraticScaling`、`QuadraticTwoQuery`、`QuadraticTwoQueryData`、`QuadraticWeightedData`、`QuadraticWeightedFamily`、`QuadraticWeightedNorm`、`QuadraticWeightedObstruction`、`QuadraticWeightedPhysical`。
- 可执行的二项有理证书（102 个模块）：常数加有序 xy 族的理想证书、布尔长除法与分数归约、有限网格上的有理平方根、Gauss 有理证书、标量 Julia 门、三个标量包与反馈 grade 门，以及逐条的算术工作与存储界。模块：`RationalBinomialAddData`、`RationalBinomialArithmeticCost`、`RationalBinomialBoundaryCalls`、`RationalBinomialBoundaryCodecs`、`RationalBinomialBoundaryData`、`RationalBinomialBoundaryNormalization`、`RationalBinomialBoundaryRatData`、`RationalBinomialCeil`、`RationalBinomialCeilData`、`RationalBinomialCertificate`、`RationalBinomialComplexCertificate`、`RationalBinomialComplexCheck`、`RationalBinomialComplexData`、`RationalBinomialComplexFilter`、`RationalBinomialComplexNorm`、`RationalBinomialComplexScale`、`RationalBinomialConstructedFilter`、`RationalBinomialData`、`RationalBinomialDilationData`、`RationalBinomialDilationPair`、`RationalBinomialDivisionBudget`、`RationalBinomialDivisionData`、`RationalBinomialDivisionProgram`、`RationalBinomialErasedArithmetic`、`RationalBinomialErasedCore`、`RationalBinomialErasedData`、`RationalBinomialErasedProducer`、`RationalBinomialErasure`、`RationalBinomialFilter`、`RationalBinomialFloorDivision`、`RationalBinomialFrameExtension`、`RationalBinomialGateAccuracy`、`RationalBinomialGcdData`、`RationalBinomialGradeCircuit`、`RationalBinomialGradeCircuitData`、`RationalBinomialGradeData`、`RationalBinomialGradeEmitData`、`RationalBinomialGradeEmittedWord`、`RationalBinomialGradePermutation`、`RationalBinomialGradeProjectors`、`RationalBinomialGradeSpaces`、`RationalBinomialGridProgram`、`RationalBinomialInterfaceData`、`RationalBinomialInterfaceGrid`、`RationalBinomialInterfaceInteger`、`RationalBinomialInterfaceRational`、`RationalBinomialInterfaceSemantics`、`RationalBinomialNormArithmetic`、`RationalBinomialNormData`、`RationalBinomialNormProgram`、`RationalBinomialNumericalData`、`RationalBinomialNumericalGate`、`RationalBinomialPacketArithmeticData`、`RationalBinomialPacketAssembly`、`RationalBinomialPacketBounds`、`RationalBinomialPacketData`、`RationalBinomialPacketEncoding`、`RationalBinomialPacketInputBounds`、`RationalBinomialPacketProgram`、`RationalBinomialPacketRational`、`RationalBinomialPacketRoot`、`RationalBinomialPacketSize`、`RationalBinomialParameterArithmetic`、`RationalBinomialParameterData`、`RationalBinomialParameterProgram`、`RationalBinomialPrecisionPreprocess`、`RationalBinomialProgramPacket`、`RationalBinomialProgramPacketData`、`RationalBinomialProgramPacketSize`、`RationalBinomialProgramTrace`、`RationalBinomialReduction`、`RationalBinomialRegisterData`、`RationalBinomialRegisterProgram`、`RationalBinomialRegisterRoot`、`RationalBinomialScalarAccuracy`、`RationalBinomialScalarArithmetic`、`RationalBinomialScalarAssembly`、`RationalBinomialScalarAssemblyData`、`RationalBinomialScalarCircuit`、`RationalBinomialScalarData`、`RationalBinomialScalarGeometry`、`RationalBinomialScalarMatrix`、`RationalBinomialScalarPlanes`、`RationalBinomialScalarTransport`、`RationalBinomialSignedData`、`RationalBinomialSmallDilation`、`RationalBinomialSourcePreprocess`、`RationalBinomialSqrt`、`RationalBinomialSquareCost`、`RationalBinomialStructuralBounds`、`RationalBinomialStructuralConsumers`、`RationalBinomialStructuralData`、`RationalBinomialStructuralLoops`、`RationalBinomialStructuralProduct`、`RationalBinomialStructuralSemantics`、`RationalBinomialUpperBounds`、`RationalBinomialUpperCalculus`、`RationalBinomialUpperData`、`RationalBinomialUpperPrimitives`、`RationalBinomialUpperResources`、`RationalBinomialUpperSemantics`、`RationalBinomialUpperWidths`。
- 重入、三角与两查询路线（18 个模块）：经端口一重入以使用原加权 y 角、三角反馈与每个有限三角收缩字的饱和刚性、两次无条件原始查询之间的已知收缩、有限窗的定量阻碍。模块：`ReachableFeedback`、`ReenteredQuadraticCertificate`、`ReenteredQuadraticData`、`ReenteredQuadraticFilter`、`ReenteredQuadraticNorm`、`ResponsePortData`、`ResponsePorts`、`SupportedPath`、`SupportedResponse`、`TriangularBoundary`、`TriangularBoundaryData`、`TriangularFeedback`、`TriangularFeedbackData`、`TriangularPostselection`、`TwoQueryRoute`、`TwoQueryRouteData`、`WindowData`、`WindowObstruction`。
- 反馈字与账本（26 个模块）：零结点与有序幂零层的反馈字、全幺正反馈给出的可达传递多项式、固定标量账本加法及其驱动。模块：`ErasedAddSemantics`、`FeedbackClosure`、`FeedbackData`、`FeedbackLayers`、`FeedbackLayersData`、`FeedbackMacro`、`FeedbackMacroData`、`FeedbackNode`、`FeedbackPathConsumers`、`FeedbackPathData`、`FeedbackPaths`、`FixedLedgerAddition`、`FixedLedgerBitDriver`、`FixedLedgerBitJoin`、`FixedLedgerBitRun`、`FixedLedgerCodecDriver`、`FixedLedgerCodecJoin`、`FixedLedgerCodecRoot`、`FixedLedgerCodecRun`、`FixedLedgerCodecStep`、`FixedLedgerObservedBounds`、`FixedLedgerObservedDriver`、`FixedLedgerRootDriver`、`FixedLedgerStepDriver`、`FixedLedgerStepJoin`、`FixedLedgerStepRun`。
- 高斯源算术与账本（31 个模块）：原操作数下的精确高斯源算术、带付费折叠的保存表、数值尾程序与带缓存的初始化。模块：`GaussianIndexGeneration`、`GaussianLedgerAssembly`、`GaussianLedgerCommonCap`、`GaussianLedgerCommonFamily`、`GaussianLedgerFold`、`GaussianLedgerHead`、`GaussianLedgerInitialization`、`GaussianLedgerPaidStep`、`GaussianLedgerReturnDriver`、`GaussianLedgerReturnRun`、`GaussianLedgerStageProducers`、`GaussianLedgerStepTables`、`GaussianLedgerTableDriver`、`GaussianLedgerTableRun`、`GaussianLedgerTabulate`、`GaussianSourceArithmetic`、`GaussianSourceArithmeticData`、`GaussianSourceFold`、`GaussianSourceIndices`、`GaussianSourceSum`、`GaussianSourceTables`、`GaussianSourceTabulate`、`GaussianValueBridge`、`GaussianValueProgram`、`GaussianValueRefinement`、`IndexedTailObservedDriver`、`InitializedLedgerDriver`、`ReturnedLedgerAccounting`、`ReturnedLedgerDriver`、`SourceCertificateFilter`、`StagedLedgerDriver`。
- 紧致尾程序与响应 grade（46 个模块）：原输入上存储度量投影的多项式高度与宽度上界、响应 grade 的认证谱范数求值、保存的尾程序及其算术预算。模块：`CompactCertificateFilter`、`CompactCoordinateHeight`、`CompactCoordinateHeightData`、`CompactGradeEvaluation`、`CompactGradeEvaluationData`、`CompactGradeProgram`、`CompactGradeProgramData`、`CompactOriginalMetric`、`CompactOriginalMetricData`、`CompactScalarHeight`、`CompactScalarHeightData`、`CompactSourceFactor`、`CompactSourceFactorData`、`CompactSourceGradeHeight`、`CompactSourceGradeHeightData`、`CompactSourceGrades`、`CompactSourceGradesData`、`CompactSourceOutputHeight`、`CompactSourceOutputHeightData`、`CompactSourcePacketHeight`、`CompactSourcePlanHeight`、`CompactSourcePlanHeightData`、`CompactTailGram`、`CompactTailGramData`、`CompactTailHeight`、`CompactTailHeightData`、`CompactTailLedgerBounds`、`CompactTailLevelHeight`、`CompactTailList`、`CompactTailObservedDriver`、`CompactTailObservedStages`、`CompactTailProgram`、`CompactTailProgramData`、`CompactTailRunTrace`、`CompactTailSharedCost`、`CompactTailSharedData`、`CompactTailSharedIndices`、`CompactTailSharedStages`、`CompactTailSharedValue`、`CompactTailSourceProducts`、`CompactTailTrace`、`CompactTailTraceData`、`TailGradeData`、`TailGradeFrameData`、`TailGradeFrames`、`TailGrades`。

## `NonlinearFourierBaxter`（23 个模块）

加权 Wiener 代数上的非线性 Fourier 展开。`Pinned` 以 `WienerSummable` 记输入质量的绝对可和性，并证明绝对收敛的 Neumann 级数解加权钉住方程；`Coefficients` 把各阶系数写成投影行、列路径上的和；`Cut` 给出归一化 Wiener 外因子及其解析逆的边界数据；`Witness` 在固定逐点裕度下给出谱矩见证。各模块的假设以其声明为准。

- 级数、系数与迭代：`Coefficients`、`Iterates`、`Regression`、`Bridge`。
- 外因子与边界数据：`Cut`、`Outer`、`CircleSeries`、`Frequencies`。
- 谱层、频率与路径：`Layers`、`Grid`、`Paths`、`Words`、`Margin`。
- 矩、质量与 Wiener 范数：`Moments`、`Mass`、`Wiener`、`WienerSeries`、`Bounds`、`Signs`。
- 钉住解与见证：`Pinned`、`Sharpness`、`Witness`、`WitnessLimits`。

## `NormalizedKroneckerDequantization`（1 个模块）

`StandardFamily` 认证归一化 Kronecker 问题所用标准表示族的有理算术。对 `n ≥ 4`，`S_n` 标准表示的张量平方的四个成分维数为 `1`、`n - 1`、`n(n - 3)/2` 与 `(n - 1)(n - 2)/2`；它们的归一化质量与精确恢复阈值是与加性容差比较的量。这些维数与 Kronecker 重数的表示论识别在研究稿中证明，不在本模块。本模块不声称一般分拆三元组的经典算法或困难性结果。
## `NsdeWiener`（74 个模块）

Wiener 噪声驱动的非线性随机微分方程，共 74 个模块，按名称分为八族；族的说明取自各模块的模块说明。`WienerSprintBridge` 研究双轴路径强制的系统 `x₁' = (-1-y)x₁`、`x₂' = (-1-y)x₂`、`y' = -y + x₁² + x₂² + W_t`、`z' = -z`，把桥的好事件质量转化为归一化轴上的密度间隙，再转化为指数型的制备查询阻碍；其中连续 Wiener 测度、Brownian 桥的小球概率、实际 ODE 解的 Volterra 恒等式与有限网格耦合是相应定理的假设，没有在该文件中证明。各模块的假设以其声明为准。

- 带标签的条件矩与读出（8 个模块）：过滤保持的条件三角矩步、五阶条件输出的逆半径控制、两份面积与稳定的 Schmidt 截断、自适应加密的有限费用。模块：`TaggedAdaptiveRefinement`、`TaggedCharacteristicReadout`、`TaggedConditionalMomentStep`、`TaggedEndpointVarianceFloor`、`TaggedFifthMoment`、`TaggedLinearWitness`、`TaggedPolarPurification`、`TaggedSpectralTail`。
- 桥、多层与 Lévy 面积（16 个模块）：面积匹配 Wiener 胞元的二次补偿、嵌套新息与有限层修正、两个不对易噪声算子的有序二阶水平、稀疏 Carleman 提升的预言机接口。模块：`BridgeAreaCorrected`、`BridgeAreaMidpoint`、`BridgeAreaSquareVariance`、`BridgeEndpointCorrection`、`BridgeResponseVariance`、`LevyAreaSecondLevel`、`NestedBridgeMultilevel`、`NestedOddBridgeMultilevel`、`NodalBridgeFeedback`、`RankOneBridgeTransfer`、`RecenteredBridgeResidual`、`SparseOracleBridge`、`StreamingBridgeResponse`、`TerminalBridgeQueryBand`、`TriangularBridgeInformation`、`WienerSprintBridge`。
- 矩与 cubature（7 个模块）：Wiener 残差三阶与四阶矩的正 cubature、Gauss 残差多项式的有限独立性、四点协方差匹配。模块：`CovarianceDensityBias`、`CubicBridgeMode`、`GuardedFourthMomentCubature`、`GuardedInnovationMoments`、`GuardedProjectionWick`、`GuardedResidualCubature`、`GuardedThirdMomentCubature`。
- 占用与查询下界（8 个模块）：终端占用的小球界、二进占用标签前缀层的绝对误差、占用与强输出的查询下界、终值放大与制备查询预算。模块：`ContractiveOccupationFeedback`、`ItoOccupationQueryObstruction`、`LongTimeOracleObstruction`、`OccupationMatrixFourier`、`OccupationNormalization`、`OccupationPrefixMass`、`ReachableOccupation`、`StrongOutputQueryObstruction`。
- 稳定性与漂移（7 个模块）：能量保持系统中 Wiener 漂移的平衡、方向二次证书、加性 Itô 重启的积分稳定性、斜线性驱动下的参考稳定性。模块：`BalancedWienerDrift`、`DirectionalLyapunov`、`ItoIntegratedStability`、`NegativeOrdinateResponse`、`SkewDrivenStability`、`SkewMultiplicativeEnergy`、`WeightedDirectionalLyapunov`。
- Carleman 与谱补偿（4 个模块）：精确三角 Carleman 投影与耗散性、重启截断的单侧稳定性、编码 Carleman 读出与谱压缩的正三点补偿。模块：`EncodedCarlemanReadout`、`RestartedCarleman`、`SpectralCumulantCompensation`、`TriangularCarleman`。
- 密度与壳层（11 个模块）：终值密度的 Gauss 壳层界、强凸切片的径向面积贡献、带符号三角终值的网格余量与归一化。模块：`LayeredWeakMean`、`NodalContrastVariance`、`NodalDirectionDensity`、`PathwiseDensityRecovery`、`PlanarAngularCancellation`、`PlanarConditionalDensity`、`ProjectedDensityShells`、`RadialSublevelWidth`、`SignedTriangularFixedBudget`、`SignedTriangularGridBudget`、`SignedTriangularNormalization`。
- 核迹、曲率响应与读出（13 个模块）：分离核循环的单调胞元和、投影噪声曲率传递的积分、检查点振幅的比值恢复、相干路径与历史误差、带符号坐标读出、有界终值噪声切片的直径、上游方差保护与正根切线振幅的精度。模块：`CellOrderedKernelTrace`、`CoherentCheckpointReadout`、`CoherentPathOutputError`、`CoherentRestartCleanup`、`ConditionalGramInformation`、`JointCoordinateReadout`、`ProjectedCurvatureResponse`、`RankCoherentOutput`、`RankTerminalSlicing`、`SimplexProjectorReadout`、`StrongOutputSlicing`、`TangentRootVariance`、`UpstreamNormGuard`。

## `OutputMarginalsPathRankWidth`（13 个模块）

路径输出的边缘、秩与宽度。`Reduction` 把整个二部图实例接到共享的路径边缘上：每条边及其每个重复对应一个三顶点块，每个源顶点对应一根孤立线，外端口属于左端点，中心属于右端点；独立的路径块给出各自归一化相关权重的乘积。`Fourier` 给出所用的有限 Walsh 展开，`WidthZero` 与 `ExactWidthZero` 给出无边路径图的精确分量求值与有理坐标。各模块的假设以其声明为准。

- 归约与边缘：`Reduction`、`PathMarginal`、`Fourier`、`Phases`。
- 秩证书与宽度零：`Cuts`、`WidthZero`、`ExactWidthZero`。
- 显式线路与布局：`ExplicitCircuit`、`ExplicitLayout`、`Gates`。
- 费用、读出与计数：`ExplicitCosts`、`Readout`、`Counting`。

## `QaoaClassicalSurrogates`（1 个模块）

单元只有 `QaoaClassicalSurrogates/Pi8PhaseParity` 一个模块，给出 QAOA 中间混合器角 `π/8` 处的宇称算术。
## `RestrictedMQSPCompletion`（1 个模块）

单元只有 `RestrictedMQSPCompletion` 一个模块：受限单辅助量子比特 M-QSP 模型的两查询角点证书。信号为 `A(z)` 的二乘二分块形式，处理门是对角 Z 旋转。所给的 `P` 的角点系数表满秩，因而不是 `z₁` 的单变量 Laurent 多项式与 `z₂` 的单变量 Laurent 多项式之积；`cornerCircuit_top_row` 说明该角点输入实际由受限两查询线路实现，这强于环面范数恒等式。这是部分证书，不是 P-only 补全的刻画，也不是稳定性定理。
## `StructuredSdpPrecision`（1 个模块）

`RationalCertificate` 给出单量子比特结构化族的原始–对偶有理证书，来源为 arXiv:2510.08292v1 的归一化 Goemans–Williamson 形式 (5) 与定义 4 的单约束松弛。对每个有理 `t ≥ 1`，费用是 Pauli 组合 `C(t) = x(t)X + z(t)Z`，坐标在单位圆上，故 `C(t)² = I`。精确约束 `⟨Z, ρ⟩ = 0` 的最优值为 `x(t)`；放松预算 `|⟨Z, ρ⟩| ≤ z(t)` 的最优值为 `1`。两个端点都有匹配的有理原始与对偶矩阵，故值差 `(t-1)²/(t²+1)` 是约束预算依赖而优化间隙为零；中间预算 `z(s)` 下的最优值为 `x(t)x(s) + z(t)z(s)`，间隙同样为零。`t = 2` 与 `t = 4` 处两个正有理数的大小关系互换，顶本征态越出预算的量严格大于其目标超出认证值的量。本模块不形式化 Gibbs 制备、矩阵乘法权重迭代、舍入或命题 17 的一般 `ε^(1/3)` 连续性界。
