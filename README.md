# QuantumAlgorithmResearch

通用量子算法研究主线的 Lean 4 形式化，单元覆盖量子振幅估计与搜索、量子线性系统求解、量子信号处理、开放系统与 HAM-T 模拟、图上查询、有限域搜索、Gibbs 父 Hamiltonian 的谱隙比较，量子信号处理多项式的零裕量谱分解和周期 Q1 有限元算子的量子访问，历史态的时间积分估计、交换子敏感 LCHS 的联合率与重标度制备、经典耦合的量子提升及其 warm start 与可执行实现，随之发布的无权 Quantum Max-Cut 机具，以及耗散 LCHS 模拟和 Trotter 产品公式交换子误差界的紧性。本仓是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照：只含 Lean 源码、严格消费者与一份简要的形式化笔记，不含问题卡、研究稿或内部评审记录。

- 包名：`QuantumAlgorithmResearch`；测试库：`QuantumAlgorithmResearchTests`。
- 工具链：`leanprover/lean4:v4.35.0`，`autoImplicit = false`。
- 依赖：公开库 [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) 锁定在 `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7`（及其传递依赖 Mathlib、Physlib 等），无其他私有依赖。
- 许可证：Apache-2.0；来源与导出改动见 [NOTICE](NOTICE)。

## 内容

4492 个库模块、1711 个严格消费者，按五十个研究单元组织。前三十行是此前各批的单元，后二十行是 2026-12-10 增量的单元：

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
| `ExplicitQLSQueryToGateGap` | 26 | 显式高精度线性系统解：固定重量图的掩码度数、三角块解与进度预算给出的查询下界；上界侧的批查找、Batcher 排序、前缀扫描与付费扫描的字级线路及门数，有限精度相位读出与 Richardson 迭代的守卫误差账本 |
| `QlsParallelDepth` | 86 | 高精度量子线性系统解的并行查询深度：分段历史的几何补偿时钟、Bell 桥收缩、傅里叶滤波 LCU 的系数包络与尾界、掩码点游走的谱框架、票时钟与原生有理权重，以及物理带模型上的门数记账 |
| `SumQLSMinimumEnergyLift` | 22 | Sum-QLS 右端的近最小能量提升：行空间投影与谱底等价、正则化尾能量、3-CNF 局部 Hamiltonian 与矩形因子、固定门解码、编码输入上的统一有界误差判定器 |
| `SymmetricQSPNewton` | 1 | 对称 QSP 的受限零初值 Newton 族：实旋转乘积、稀疏 Jacobi 候选、标量 Newton 收缩与一致残余界 |
| `QuasistaticQSP` | 7 | 准静态漂移下的一阶算符鲁棒 QSP：三次查询替换误差、任意奇数相位表的编译与物理脉冲预算、查询数的同余与三、五次查询的最优值 |
| `HamTExtension` | 11 | 标准 HAM-T 访问的周期延拓：Seeley 延拓算子、周期二时钟上的 Fourier 位置概率、半开网格的 Gram 多项式与端点杠杆乘积 |
| `LocalLindbladCircuits` | 1 | 时变局部 Lindblad 动力学的有限时间有序膨胀：布居账本与截断常数 |
| `BooleanSemiringMatmul` | 1 | 布尔半环矩阵乘法的松弛单元素承诺族：严格与松弛查询模型之差的精确计数 |
| `CouplingQsampleLifting` | 7 | 量子化耦合的 qsample 提升：重置与循环移位族的固定误差反例、平稳质量公式与逆最小质量前因子的必要阶 |
| `SinglePairResistance` | 27 | 有界度扩展图上单对有效电阻的量子查询：秩一电流见证、截断扩散、显式 MGG 扩展图的谱隙、字查询下界与 `13n` 次扫描的上界 |
| `FiniteFieldZeroSum` | 6 | 有限域向量零和搜索：问题模型与阈值界、Olson 非消失引理与理想幂过滤、EGZ 块搜索、递归状态机与可计算选择规则 |
| `GibbsParentHamiltonian` | 393 | Gibbs 父 Hamiltonian 的保谱权重简化：CKG 连续权重、DLL 时间平均及各自阻尼形式下父算子的能量和最小正谱隙比较；含有限字证书与单节点谱隙、三能级固定投影族的碰撞面谱隙、谐波与有限节点时钟、交换和真正非交换的 Pauli 积模型、CAR 平方梯度恢复、慢子空间泄漏与两比特胞元支配 |
| `GibbsParentForm` | 2 | Pauli 交换子的有限指标相容命名：`FormAlgebra.PauliCommutantFin` 转发公开库的三个声明，`FormAlgebra.PauliCommutant` 证明单站点 Pauli 交换子是标量 |
| `QSPZeroMarginDeflation` | 625 | 量子信号处理多项式的零裕量谱分解：单位圆 Cayley 边界块的精确识别、二次输入的三分分类与有限 dyadic 输出，边界根的缩减与重插入；凸剖面与正 Laurent 剖面的四次 FFT 系数生成、Gram–Cauchy 与 Chebyshev 环带的最优宽度；Gaussian dyadic 整数流水线（除法、对数、指数、相位归约、分离指数）的扫描费用与空间界；带噪接触定位、Hermitian 原生采样链，以及实偶 Chebyshev 响应的 Hankel 参考求解与 QSP 线路对应 |
| `RitzAccess` | 10 | Ritz 数值流水线的布尔 DAG 部件：平方根、带符号表达式、查表阈值与字编码的数值读回、资源与相干合法性，接续公开库的同名线路层 |
| `MultivarQsp` | 3 | 多变量 QSP 编码核心的补充结论：系数按正常数缩放时质量、制备与 LCU 酉的缩放，有理权重数据的 dyadic 值与位宽，成对制备读出的 Hadamard 与相位字 |
| `RitzQuantumAccess` | 325 | 周期 Q1 有限元算子的量子访问：质量与刚度矩阵的 Fourier 对角化；约化 Ritz、Green、新节点提升、质量振幅与转移算子的块编码及其 QFT、均值线路；门数与线宽的多项式界和绝对精度；加权胞元装配、Schur 补的稳定性与逆；移位 Schur 权搜索、参考根与付费幂、几何选择器 |
| `Concepts/GraphDecomposition` | 6 | 图分解的费用界：GF(2) 割签名的秩界、袋动态规划转移与汇合费用的上界、分解树表规模界，以及对称乘积三次缺陷的局部化壳层和关联界 |
| `DenseHistory` | 300 | 历史态的局部截断与稠密输出：局部 Z/ZZ 链上时间积分 J = ∫⟨ψ(t), O(t)ψ(t)⟩dt 的估计。零频密度增广与正 sinc 幂核的有限窗滤波、Bohr 间隔与中点求积、光锥截断的局域性比较；二进制与 Pauli 时钟字、Taylor LCU 字、边界 Majorana 积分的稠密 ODE 与稀疏作用两条路线、带费用账本的振幅估计与读出，以及两类困难族的查询下界 |
| `LCHSCommutatorScaling` | 431 | 交换子敏感 LCHS 的联合率与重标度制备：一对反对易酉对合的重标度三项 LCU 线路及其精确 Gram 范数与成功概率；核、求积与内模拟联合率的比较与正证书障碍；连通核 Banach 尺度流、旋转正规形、Pauli 权重壳层与暗子空间 Schur 约化等分析结论；逐位有限栈机器上的 Taylor/Horner 记录、相位与系数生成；native 字编译器、带重试的控制器及其时空界；测量型多乘积公式消费者 |
| `QuantumMaxCut` | 1 | 无权 Quantum Max-Cut 单元使用的一个辅助引理：把密度沿可测等价推移时，密度与逆映射的复合 |
| `QuantumMaxCutConstructive` | 447 | 无权 Quantum Max-Cut 的可构造近似（优化应用的机具）：按 1/4 归一化的单重态边项与标量模型，三角形、星、圈与块图等小图的谱界，高斯方向与三行 Gram 舍入，匹配增广 SDP 松弛与混合证书，部分纠缠对与 UPM 宏的局部线路，以及 Pell 网格、Machin 与 Cayley 相位、dyadic 平方根等精确有理机器。完整有限算法的目标命题只有定义，没有证明 |
| `CouplingWarmStart` | 62 | 量子化耦合的可制备 warm start 与实际费用：经典耦合矩阵的平稳加权提升及其迹保持，经典预热、相干 warm 参考与逐步实现误差的迹距离界，势函数给出的存活概率指数衰减，图上硬核 Gibbs 律的站点更新与 Hamming 收缩，以及选择器、比较器工厂和原生线路等付费实现 |
| `CouplingCPCharacterization` | 467 | 经典耦合量子提升的完全正性分类与可执行实现：三态与五态耦合的字面提升及 grand 耦合阈值，一般耦合源的平稳比提升、Choi 运输与固定对角刚性，纯不动点的相位调制 qsample 表示，成对存活、合并与量子混合的联系，相位商与谱综合（可逆 Rayleigh 商、KMS 内积与细致平衡、量子 Dirichlet 与 Poincaré 不等式、Cesàro 平均），惰性与刷新耦合、Doeblin 小化与步数，图上的色硬核源，以及 dyadic 旋转编译器、grand 源前端、登记扫描控制器与上下文程序等付费字 |
| `Concepts/QuantumCircuit` | 7 | Bennett 反计算与成功读出的仪器代数：可逆反计算的提升与复制、完全 Kraus 族的工作区读出、成功读出的 Choi 秩、加权 Choi 探测、两能级成功角的极对齐与目标精度 |
| `Concepts/TrotterCircuitAlgebra` | 56 | Trotter 线路代数的通用端点：实矩阵坐标与指数字，连通 Ising 链的规范系数与五阶缺陷的 Lie 恒等式，长程相互作用的衰减包络、有理指数与对数区间及 Suzuki 路径，近对角字的多项式质量，以及非二次族的中心与稳定性 |
| `TrotterDissipation` | 67 | 耗散 LCHS 模拟：虚轴暗态的谱判据与指数稳定的充要条件，单份量子比特与 qutrit 目标的确定性近似的尖锐误差（由 Euclidean 条件数给出），精确投影模拟的成功模型与可达的一致成功率，有限误差下的重数消去与固定 Kraus 仪器，以及归一化目标的精度（LCHS 读出、相位 twirl 与四轨返回） |
| `TrotterCommutatorTightness` | 229 | Trotter 产品公式交换子误差界的紧性：四个词族上相互匹配的上下界——Pauli 词的系数、配对相位与张量幂饱和，连通 Ising 链的 Jordan–Wigner 表示与一致小窗两侧界，近对角 Strang 字的一阶变分与全 N 饱和，非二次链的首项交换子与饱和时间窗；长程相互作用的衰减截断与原生格点模拟，以及重述耗散单元结论的合同 |
| `Concepts/BitWordCompiler` | 3 | 字位词编译器的三个部件：被作用旋转块的精确有界经典搜索、逐点公共尺度的付费二进移位、按实际栈扫描时钟计费的缓存物化成本 |
| `Concepts/DissipativeDynamics` | 5 | 耗散动力学的概念部件：实际耗散演化的有限暗空间、有限 Cayley 能量与谱隙证书、有限暗观测的维数敏感稳定化、耗散度量的中心二次修正、实平方零链的尖锐度量障碍 |
| `Concepts/Probability` | 5 | 概率论的概念部件：线性高斯观测后的剩余子空间、归一化密度一阶项的中心化、带密度缺陷的有限参考的条件能量、正有限数组的相对熵链式法则、相干新息标签的相对区间质量误差 |
| `Concepts/Scheduling` | 2 | 两台经典机器的调度与划分的互推：由调度提取划分（混合工作流研究稿定理 7 的整数时间族），由划分构造调度 |
| `AdaptiveTwoSourceQuantumInverse` | 24 | 双源量子求逆的自适应查询下界：容许的二进源族与旋转酉预言机、有限仪器树的经典–量子语义与相干膨胀、延迟测量与自由仪器折叠、记录包络与外推、实际概率预算下的硬查询下界 |
| `BlaschkeBaxterExtension` | 1 | 单因子标量 Baxter 系数：在一个显式两点符号上核对 `[z^0](A⁻¹) = A⁻¹(∞)` 的识别（arXiv:2603.02021v1 第 3.3 节）；不假设也不证明该文定理 1 的有限 Blaschke 扩张 |
| `BlochDispersionQuantumPhaseCertification` | 55 | 周期材料的 Bloch 色散与量子相位认证：Bloch 胞元与能量空间、Schur 消去与连续色散隙的几何、模态与通量界、周期规范变换；可执行的单次交换相干搜索（线路 IR、相干解释器、读出与 Born 律）及其有理区间包围，以及在同一材料预言机上与自适应随机经典程序的分离 |
| `ConstrainedQaoaMixerAdvantage` | 1 | K₄ 上两种独立集混合器的深度一 Taylor 账本：二次系数相同，四次项分子为 −64 与 −100，间隙为 3 且有利于 flip-or-void；不证明闭式与预算上确界 |
| `DynamicFixedCoreResistanceReuse` | 75 | 复用固定核心的动态电阻计算：广度优先生成树的可行证书、基本环与取整环更新、电潮流与接地 Green 嵌入、重链布局与缓存的树求解、精确有理参考实现；随机游走票据抽样、有限字拒绝抽样、带签名 sketch 与谱抽样的集中不等式，以及由电阻差距作宇称译码 |
| `GibbsSampling` | 1 | 吉布斯采样费用部分引用的量子混合源界：参考纯化吉布斯向量、参考代理判别式与两权重 Gibbs 密度的 Schatten 一范数距离等辅助结论 |
| `KoopmanPopulationResidualQuantumCertification` | 45 | Koopman 算子剩余布居的量子认证：相位寄存器与种子游走的振幅解释器、两个正交投影的反射游走、输入反射与逆 Fourier 读出、付费设备的有限一致输运与投影相位检验合同；到 X、CNOT、Toffoli 的原生字降低、算术 DAG 的布尔降低与旋转制备编译，以及 Margulis 检测器和 MGG 图上经 DFT 与 Young 不等式的谱界 |
| `LCHSNormalizedPreparation` | 48 | 归一化 LCHS 制备：物理奇异标架下的制备预言机对与自适应制备查询下界（期望费用、受控调用、有限步前缀）、有理输入的精确设置与受限编译、精确有理旋转搜索及其算子范数精度、Clifford+T 核的二进长度下界、发射字的反射布局与付费原生反射、带重试的测量型封顶执行与缓存重放，以及与同输入三项 LCU 实现的测量比较 |
| `MultivarNorm` | 286 | 以原始预言机访问合成多变量多项式的范数与费用：非交换二次型的有理证书、xy 与混合字的尖锐一致范数及其物理可达者、归一化阻碍、两查询路线与三角收缩的饱和刚性、有限窗的定量阻碍；证书条件化的原始查询滤波与反馈字、可执行的二项有理证书（布尔算术、分数归约、平方根与标量 Julia 门）、高斯源算术与付费账本、紧致尾程序的高度与算术预算 |
| `NonlinearFourierBaxter` | 23 | 加权 Wiener 代数上的非线性 Fourier 展开：反射符号与卷积散射、容许字与路径系数、Neumann 级数与钉住解、Wiener 外因子的边界数据、谱层与频率选择、谱矩见证与固定逐点裕度下的尖锐性 |
| `NormalizedKroneckerDequantization` | 1 | 标准表示的分母边界：对 n ≥ 4 核对 S_n 标准表示张量平方四个成分的维数、归一化质量与精确恢复阈值的有理算术；不声称一般分拆三元组的经典算法或困难性结果 |
| `NsdeWiener` | 74 | Wiener 噪声驱动的非线性随机微分方程：二次能量守恒系统中 Wiener 漂移的平衡与方向 Lyapunov 证书、布朗桥面积与 Lévy 面积的二阶水平、三阶与四阶矩的正 cubature、三角 Carleman 投影与重启稳定性、占用时间与终端分布的壳层界、相干检查点读出，以及占用、强输出与长时间终值估计的查询下界 |
| `OutputMarginalsPathRankWidth` | 13 | 路径输出的边缘、秩与宽度：把整个二部图实例接到共享路径边缘上的归约、三顶点相位块森林的秩证书、精确八次根相位与无边和三顶点的局部恒等式、有限 Walsh 展开、显式线路与原生门字、读出链以及单查询整数译码的费用界 |
| `QaoaClassicalSurrogates` | 1 | QAOA 中间混合器角 π/8 处的宇称算术 |
| `RestrictedMQSPCompletion` | 1 | 单辅助量子比特受限 M-QSP 的两查询角点证书：所给的 P 的角点系数表满秩，因而不是 z₁ 与 z₂ 的两个单变量 Laurent 多项式之积；这是部分证书，不是 P-only 补全的刻画，也不是稳定性定理 |
| `StructuredSdpPrecision` | 1 | 单量子比特结构化族的原始–对偶有理证书（arXiv:2510.08292v1 的归一化 Goemans–Williamson 形式）：精确、放松与中间预算下的最优值与零优化间隙、值差 `(t-1)²/(t²+1)`，以及顶本征态越出预算与目标超出之间的严格比较；不形式化 Gibbs 制备、矩阵乘法权重迭代、舍入或一般的连续性界 |

各单元的形式化范围与未覆盖边界见 [docs/formalization.md](docs/formalization.md)。`verification/QuantumAlgorithmResearchTests/` 下是严格消费者：它们以独立模块导入库接口，核对公开定理的类型、定义展开与小实例结论。`AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理会使构建失败。`GraphDecomposition/AxiomAudit.lean` 另对图分解单元的 33 个具名定理逐条列出 `#print axioms`。2026-12-10 的增量来自同一研究仓主分支的一个快照，范围与改动见 `NOTICE`。

## 构建

```bash
lake exe get_cache   # 取公开库与其依赖的预编译产物
lake build           # 构建库与全部严格消费者（含公理审计）
```

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 维护方式

本仓最初是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，来源提交与逐处改动记录在 `NOTICE`。原研究仓已移除本仓所含单元的 Lean 源码与严格消费者，它们此后在本仓维护：改动向本仓提 PR，由本仓的 GitHub Actions 判定；问题卡与研究稿留在原研究仓，不进本仓。本仓的模块路径与命名空间已按 `NOTICE` 所述改写，回原仓对照快照时请以来源提交为准。
