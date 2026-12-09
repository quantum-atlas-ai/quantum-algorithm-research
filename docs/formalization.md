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
