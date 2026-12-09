module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedGap
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! # R78 分裂配对组的 3/2 支配（split-pair group domination）

本模块把 R3 支配 `E_g ≤ (3/2)·E₀` 从两**频率**族（R48/R54）推广到两**配对**的
分裂频率组：一个组由 `(M₁, N₁) @ ±δ₁` 与 `(M₂, N₂) @ ±δ₂` 及其 ±i 旋转孪生
（Y 型 proposal）构成，频率 `δ₁ ≠ δ₂` 时跨频交叉不再相消（R74 耦合破缺的根源）。

**结构定理（本模块主结果）**：CKG 源权重下，对任意 `δ₁, δ₂`（含负值与相等）、
任意维数、任意 `ρ` 与任意算符，组+孪生满足精确分解
`E₀ = D + 2X`、`E_g = D + 4h·X`（`h = phaseKernel β (δ₁−δ₂)`，`D` 为四对角项，
`X = S(δ₁,δ₂)·re⟨ℬ_{N₁}O, ℬ_{N₂}O⟩ + S(−δ₁,−δ₂)·re⟨ℬ_{M₁}O, ℬ_{M₂}O⟩`），
且 `(3/2)E₀ − E_g = D/2 + (3−4h)·X ≥ 0` 由三层初等界闭合：

1. `re⟨U,V⟩ ≥ −√(re⟨U,U⟩·re⟨V,V⟩)`（缩放 Young + 零情形分拆）；
2. `S(x,y)²·e^{(β²/8)(x−y)²} = S(x,x)·S(y,y)`（权重比值恒等式）；
3. `(3−2/cosh τ) ≤ e^{τ²}`（R46 sech 不等式，`τ = β(x−y)/4`）与 AM-GM。

**物理实例**：耦合两比特 `H = (g/2)(Z₁+Z₂) + J·Z₁Z₂`（本征值
`![g+J, −J, −J, −g+J]`，Bohr 频率分裂 `δ± = g∓2J`）的完整单站点 Pauli
分组装配每站恰为两对（k=2）⟹ **无条件 3/2 支配**——首个超过两个不同频率的
物理族实例（数值对照 `experiments/res_splitpair_coupled.txt`：全 (β,g,J) 网格
0 违背，含 `J > g/2` 强耦合的负 `δ₂` 情形）。 -/
 /- 注：n=3 链（每站 k=4 对）的行条件失败但直接扫描 sup ≈ 1.006 ≪ 3/2
（数值前沿）；一般 k 的解析化是下一轮目标。 -/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open QuantumAlgorithm

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### R78.1 定义 -/

/-- 分裂配对组的系数向量：`M ↦ +i`、`N ↦ −i`（Y = iM − iN 的分量符号）。 -/
def splitPairCoef : Fin 4 → ℂ := ![Complex.I, -Complex.I, Complex.I, -Complex.I]

/-- 分裂配对组的频率表（`M₁, N₁, M₂, N₂` 顺序）。 -/
def splitPairNu (δ₁ δ₂ : ℝ) : Fin 4 → ℝ := ![-δ₁, δ₁, -δ₂, δ₂]

/-- 分裂配对组（四分量族 `![M₁, N₁, M₂, N₂]`）。 -/
def splitPairFam {D : ℕ} (M₁ N₁ M₂ N₂ : Operator D) : Fin 4 → Operator D :=
  ![M₁, N₁, M₂, N₂]

/-- 组的 ±i 旋转孪生（按系数向量逐分量缩放）。 -/
def splitPairTwinFam {D : ℕ} (fam : Fin 4 → Operator D) : Fin 4 → Operator D :=
  fun a => splitPairCoef a • fam a

/-- 组+孪生的 CKG 源权重（频率只依赖 `splitPairNu`）。 -/
noncomputable def splitPairW (β δ₁ δ₂ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (splitPairNu δ₁ δ₂ a) (splitPairNu δ₁ δ₂ b)

/-! ### R78.2 孪生 Gram 与逐项合并 -/

/-- **孪生 Gram 引理**：孪生分量的一阶因子 HS 内积 = 系数符号 × 原内积
（`star (coef a) * coef b = +1` 同型、`−1` 跨型）。 -/
theorem splitPairTwinFam_hsInner {D : ℕ} (ρ : Operator D) (fam : Fin 4 → Operator D)
    (O : Operator D) (a b : Fin 4) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (splitPairTwinFam fam a) O)
        (parentFactor ρ (splitPairTwinFam fam b) O)
      = star (splitPairCoef a) * splitPairCoef b
        * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (fam a) O) (parentFactor ρ (fam b) O) := by
  rw [splitPairTwinFam, splitPairTwinFam, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, ← mul_assoc]

/-- **HS 内积共轭对称**：`⟨V,U⟩ = conj ⟨U,V⟩`（矩阵迹的伴随转置）。 -/
theorem hsInner_swap_star {D : ℕ} (U V : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V U = star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V) := by
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, ← Matrix.conjTranspose_conjTranspose U, ← Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose]
  simp

/-! ### R78.3 组+孪生的精确恒等式 -/

/-- **平坦形式分解（R78 恒等式 A）**：组+孪生的 `E₀` = 四对角项 + 跨频同型对
`S·(G + conj G)`。跨型（M–N）项在孪生间精确相消；同型项翻倍后按
`G + conj G` 成对。 -/
theorem splitPair_plain_sum {D : ℕ} (β δ₁ δ₂ : ℝ) (ρ : Operator D)
    (M₁ N₁ M₂ N₂ O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairFam M₁ N₁ M₂ N₂) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O)
    = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₂ O) (parentFactor ρ M₂ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₂ O) (parentFactor ρ N₂ O))
      + (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)))
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂)
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)))) := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, ← Finset.sum_add_distrib, splitPairTwinFam_hsInner]
  simp only [Fin.sum_univ_four, splitPairW, splitPairNu, splitPairFam, splitPairCoef,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β (-δ₂) (-δ₁), Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β δ₂ δ₁,
    hsInner_swap_star (parentFactor ρ M₁ O) (parentFactor ρ M₂ O),
    hsInner_swap_star (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)]
  simp only [Complex.star_def]
  ring

/-- **阻尼形式分解（R78 恒等式 B）**：组+孪生的 `E_g` = 四对角项（与 `E₀`
相同）+ `2h·[S⁺·(G_N + conj G_N) + S⁻·(G_M + conj G_M)]`，其中
`h = phaseKernel β (δ₁−δ₂)`（`phaseKernel` 偶性吸收 `δ₂−δ₁`）。 -/
theorem splitPair_damped_sum {D : ℕ} (β δ₁ δ₂ : ℝ) (ρ : Operator D)
    (M₁ N₁ M₂ N₂ O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂) (splitPairFam M₁ N₁ M₂ N₂) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂)
            (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O)
    = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₂ O) (parentFactor ρ M₂ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₂ O) (parentFactor ρ N₂ O))
      + (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)))
        + 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂)
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)))) := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, splitPairTwinFam_hsInner,
    Fin.sum_univ_four, splitPairW, splitPairNu, splitPairFam, splitPairCoef,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
  rw [show -δ₂ - -δ₁ = δ₁ - δ₂ from by ring,
    show -δ₁ - -δ₂ = -(δ₁ - δ₂) from by ring, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg,
    show δ₂ - δ₁ = -(δ₁ - δ₂) from by ring, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  norm_num
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β (-δ₂) (-δ₁), Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β δ₂ δ₁,
    hsInner_swap_star (parentFactor ρ M₁ O) (parentFactor ρ M₂ O),
    hsInner_swap_star (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)]
  simp only [Complex.star_def]
  ring

/-! ### R78.4 支配的三层初等界 -/

/-- **层 2：源权重平方比值恒等式**：
`S(x,y)² · e^{(β²/8)(x−y)²} = S(x,x) · S(y,y)`（对角积 = 非对角平方乘指数因子）。 -/
theorem ckgSourceWeight_sq_ratio (β x y : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y
        * Real.exp ((β ^ 2 / 8) * (x - y) ^ 2)
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y := by
  have hprod3 : ∀ a b c : ℝ,
      Real.exp a * Real.exp b * Real.exp c = Real.exp (a + b + c) := by
    intro a b c
    rw [← Real.exp_add, ← Real.exp_add]
  set E : ℝ := -(β ^ 2 / 16) * ((x - y) ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) with hE
  set F : ℝ := (β ^ 2 / 8) * (x - y) ^ 2 with hF
  set G : ℝ := -(β ^ 2 / 4) * x ^ 2 with hG
  set H : ℝ := -(β ^ 2 / 4) * y ^ 2 with hH
  have key : E + (E + F) = G + H := by
    rw [hE, hF, hG, hH]; ring
  have hL : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y * Real.exp F
      = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) * Real.exp (E + (E + F)) := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight, ← hE,
      show Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp E * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp E) * Real.exp F
        = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Real.exp E * (Real.exp E * Real.exp F)) from by ring,
      ← Real.exp_add, ← Real.exp_add]
  have hR : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y
      = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) * Real.exp (G + H) := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self β x, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self β y, ← hG, ← hH,
      show Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp G * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp H)
        = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Real.exp G * Real.exp H) from by ring,
      ← Real.exp_add]
  rw [hL, hR, key]

/-- **层 3：跨频系数上界**：`(3−4h)·S(x,y) ≤ √(S(x,x)·S(y,y))`，其中
`h = phaseKernel β (δ₁−δ₂)`、`x−y = ±(δ₁−δ₂)`。由层 2 比值恒等式 +
R67 sech 不等式 `e^{−τ²}(3−2/cosh τ) ≤ 1`（τ = β|δ₁−δ₂|/4）经平方比较。 -/
theorem splitPair_crossCoef_le (β δ₁ δ₂ x y : ℝ)
    (hxy : x - y = δ₁ - δ₂ ∨ x - y = -(δ₁ - δ₂)) :
    (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y
      ≤ Real.sqrt (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y) := by
  have hc : 0 ≤ 3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂) := by
    have h := Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_le_half β (δ₁ - δ₂)
    linarith
  have hSxy : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β x y
  have hSxx : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β x x
  have hSyy : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β y y
  -- 指数换元：E = (β²/8)(x−y)² = 2τ²，τ = β(δ₁−δ₂)/4
  have hE : (β ^ 2 / 8) * (x - y) ^ 2 = 2 * (β * (δ₁ - δ₂) / 4) ^ 2 := by
    rcases hxy with h | h <;> rw [h] <;> ring
  have hτ : 0 ≤ |β * (δ₁ - δ₂) / 4| := abs_nonneg _
  have habs2 : |β * (δ₁ - δ₂) / 4| ^ 2 = (β * (δ₁ - δ₂) / 4) ^ 2 := sq_abs _
  have hcosh : Real.cosh (|β * (δ₁ - δ₂) / 4|) = Real.cosh (β * (δ₁ - δ₂) / 4) :=
    Real.cosh_abs _
  -- sech 不等式（R67）
  have hsig := sigma_three_two_sech_le_one (τ := |β * (δ₁ - δ₂) / 4|) hτ
  have hcle : Real.exp (-((β * (δ₁ - δ₂) / 4) ^ 2))
      * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) ≤ 1 := by
    rw [show (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂))
        = 3 - 2 / Real.cosh (|β * (δ₁ - δ₂) / 4|) from by
        rw [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel, hcosh]; ring,
      ← habs2]
    exact hsig
  have hexp_pos : 0 < Real.exp (-((β * (δ₁ - δ₂) / 4) ^ 2)) := Real.exp_pos _
  -- c ≤ e^{τ²}
  have hcle2 : 3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)
      ≤ Real.exp ((β * (δ₁ - δ₂) / 4) ^ 2) := by
    have hprod : Real.exp ((β * (δ₁ - δ₂) / 4) ^ 2)
        * Real.exp (-((β * (δ₁ - δ₂) / 4) ^ 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have he2 : 0 ≤ Real.exp (-((β * (δ₁ - δ₂) / 4) ^ 2)) := Real.exp_nonneg _
    nlinarith [hcle, hprod, hexp_pos, hc, he2]
  -- 平方比较
  have hsq : ((3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y) ^ 2
      ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y := by
    have hratio := ckgSourceWeight_sq_ratio β x y
    rw [hE] at hratio
    have hstep : (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) ^ 2
        ≤ Real.exp (2 * (β * (δ₁ - δ₂) / 4) ^ 2) := by
      have hexp2 : Real.exp (2 * (β * (δ₁ - δ₂) / 4) ^ 2)
          = Real.exp ((β * (δ₁ - δ₂) / 4) ^ 2) * Real.exp ((β * (δ₁ - δ₂) / 4) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      have he1 : 0 ≤ Real.exp ((β * (δ₁ - δ₂) / 4) ^ 2) := Real.exp_nonneg _
      nlinarith [hcle2, hc, he1]
    calc ((3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y) ^ 2
        = (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) ^ 2 * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y) ^ 2 := by ring
      _ ≤ Real.exp (2 * (β * (δ₁ - δ₂) / 4) ^ 2) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y) ^ 2 :=
          mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y
            * Real.exp (2 * (β * (δ₁ - δ₂) / 4) ^ 2) := by ring
      _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y := hratio
  have hfin := Real.sqrt_le_sqrt hsq
  rwa [sq, Real.sqrt_mul_self_eq_abs,
    abs_of_nonneg (mul_nonneg hc hSxy.le)] at hfin

/-- **分裂配对组支配（R78 主定理）**：任意 `δ₁, δ₂`、任意维数、任意 `ρ`
与算符，组+孪生的 CKG 源权重形式满足 `E_g ≤ (3/2)·E₀`。
等价形式 `0 ≤ D/2 + (3−4h)·X` 由层 1（平方根 CS）+ 层 2（权重比值）+
层 3（sech 系数界）+ AM-GM 闭合；逐对 AM-GM 在 k=2 恰好无需额外间距条件。 -/
theorem splitPairGroup_domination {D : ℕ} (β δ₁ δ₂ : ℝ) (ρ : Operator D)
    (M₁ N₁ M₂ N₂ O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂)
        (splitPairFam M₁ N₁ M₂ N₂) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂)
          (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O).re
    ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairFam M₁ N₁ M₂ N₂) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O).re := by
  classical
  set u₁ := parentFactor ρ N₁ O with hu₁
  set u₂ := parentFactor ρ N₂ O with hu₂
  set w₁ := parentFactor ρ M₁ O with hw₁
  set w₂ := parentFactor ρ M₂ O with hw₂
  have hc : 0 ≤ 3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂) := by
    have h := Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_le_half β (δ₁ - δ₂)
    linarith
  have hcoefN := splitPair_crossCoef_le β δ₁ δ₂ δ₁ δ₂ (Or.inl rfl)
  have hcoefM := splitPair_crossCoef_le β δ₁ δ₂ (-δ₁) (-δ₂) (Or.inr (by ring))
  have hGN := Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_re_ge_neg_sqrt u₁ u₂
  have hGM := Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_re_ge_neg_sqrt w₁ w₂
  have hamm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ (a + b) / 2 := by
    intro a b ha hb
    have h1 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    have h2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have h3 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
    rw [h1]
    have h4 := sq_nonneg (Real.sqrt a - Real.sqrt b)
    nlinarith [h2, h3]
  -- N 型跨频下界与 M 型跨频下界
  have hXN : (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂))
        * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₂).re)
      ≥ -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re
          + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re) / 2 := by
    have h2 := hamm (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re)
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re)
      (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₁ δ₁).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg u₁))
      (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₂ δ₂).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg u₂))
    have hsqrt : Real.sqrt (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂)
        * Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re)
        = Real.sqrt ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re)
            * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re)) := by
      rw [Real.sqrt_mul (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₁ δ₁).le
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg u₁)) (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂
            * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re),
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₁ δ₁).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re,
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₂ δ₂).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re,
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₁ δ₁).le (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂),
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg u₁) (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re]
      ring
    have h3 : (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂
        * Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re)
        ≤ Real.sqrt ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₁ u₁).re)
            * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner u₂ u₂).re)) := by
      rw [← hsqrt]
      exact mul_le_mul_of_nonneg_right hcoefN (Real.sqrt_nonneg _)
    have hnn : 0 ≤ (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂ :=
      mul_nonneg hc (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β δ₁ δ₂).le
    have hmul := mul_le_mul_of_nonneg_left hGN hnn
    linarith
  have hXM : (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂))
        * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₂).re)
      ≥ -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re
          + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re) / 2 := by
    have h2 := hamm (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re)
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re)
      (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₁) (-δ₁)).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg w₁))
      (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₂) (-δ₂)).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg w₂))
    have hsqrt : Real.sqrt (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂))
        * Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re)
        = Real.sqrt ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re)
            * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re)) := by
      rw [Real.sqrt_mul (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₁) (-δ₁)).le
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg w₁)) (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂)
            * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re),
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₁) (-δ₁)).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re,
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₂) (-δ₂)).le (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re,
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₁) (-δ₁)).le (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂)),
        Real.sqrt_mul (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg w₁) (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re]
      ring
    have h3 : (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂)
        * Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re)
        ≤ Real.sqrt ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₁ w₁).re)
            * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner w₂ w₂).re)) := by
      rw [← hsqrt]
      exact mul_le_mul_of_nonneg_right hcoefM (Real.sqrt_nonneg _)
    have hnn : 0 ≤ (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (δ₁ - δ₂)) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂) :=
      mul_nonneg hc (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β (-δ₁) (-δ₂)).le
    have hmul := mul_le_mul_of_nonneg_left hGM hnn
    linarith
  -- 组装：恒等式取实部 + 上述下界
  have hsum_re : ∀ z : ℂ, (z + star z).re = 2 * z.re := by
    intro z
    rw [Complex.star_def, Complex.add_conj]
    simp
  have hsum_im : ∀ z : ℂ, (z + star z).im = 0 := by
    intro z
    rw [Complex.star_def, Complex.add_conj]
    simp
  rw [splitPair_damped_sum β δ₁ δ₂ ρ M₁ N₁ M₂ N₂ O,
    splitPair_plain_sum β δ₁ δ₂ ρ M₁ N₁ M₂ N₂ O]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hsum_re, hsum_im]
  norm_num
  -- 实数目标：D + 4h·(2X) ≤ (3/2)(D + 2X)，等价 0 ≤ D/2 + (3−4h)X
  have hall := add_le_add hXN hXM
  nlinarith [hall, hc]

/-! ### R78.5 物理实例：耦合两比特完整单站点 Pauli 分组族 -/

/-- 耦合两比特 Hamiltonian `H = (g/2)(Z₁+Z₂) + J·Z₁Z₂` 的本征值表
（基序 `00,01,10,11`）。 -/
def coupledLam (g J : ℝ) : Fin 4 → ℝ := ![g + J, -J, -J, -g + J]

/-- 耦合两比特的 Bohr 频率分裂：`δ± = g ∓ 2J`（`λ₀−λ₂ = g+2J`、`λ₁−λ₃ = g−2J`）。 -/
def coupledDelta (g J : ℝ) : ℝ × ℝ := (g + 2 * J, g - 2 * J)

/-- 耦合两比特两站的分裂配对族：
site-1 `X₁ ↦ (E₂₀,E₀₂)@±δ₁ ∪ (E₃₁,E₁₃)@±δ₂`；
site-2 `X₂ ↦ (E₁₀,E₀₁)@±δ₁ ∪ (E₃₂,E₂₃)@±δ₂`。 -/
def coupledSites : Fin 2 → Fin 4 → Operator 4 :=
  ![splitPairFam (matUnit 2 0 1) (matUnit 0 2 1) (matUnit 3 1 1) (matUnit 1 3 1),
    splitPairFam (matUnit 1 0 1) (matUnit 0 1 1) (matUnit 3 2 1) (matUnit 2 3 1)]

/-- `coupledSites` 的分量是耦合 Gibbs 态的 sharp 特征向量（R78 物理桥）：
E₀₂ 的 sharp 缩放因子为 `e^{−βδ₁/4}`（频率 `λ₀−λ₂ = g+2J`）。 -/
theorem sharp_coupled02 (β g J : ℝ) :
    sharp (gibbsDiag (coupledLam g J) β) (matUnit 0 2 (1 : ℂ))
      = ((Real.exp (-(β * ((g + J) - (-J))) / 4) : ℝ) : ℂ) • matUnit 0 2 (1 : ℂ) :=
  sharp_matUnit (coupledLam g J) β 0 2 1

/-- E₁₃ 的 sharp 缩放因子：频率 `λ₁−λ₃ = g−2J = δ₂`（可为负——强耦合 J>g/2）。 -/
theorem sharp_coupled13 (β g J : ℝ) :
    sharp (gibbsDiag (coupledLam g J) β) (matUnit 1 3 (1 : ℂ))
      = ((Real.exp (-(β * ((-J) - (-g + J))) / 4) : ℝ) : ℂ) • matUnit 1 3 (1 : ℂ) :=
  sharp_matUnit (coupledLam g J) β 1 3 1

/-- 物理 proposal 桥：`X₁ = X⊗I` 恰为四分量之和
`E₀₂+E₂₀+E₁₃+E₃₁`（耦合情形 Bohr 分解按单元分裂）。 -/
theorem coupled_X1_eq :
    (coupledSites 0 1 + coupledSites 0 0) + (coupledSites 0 3 + coupledSites 0 2)
      = matUnit 0 2 1 + matUnit 2 0 1 + matUnit 1 3 1 + matUnit 3 1 1 := by
  simp only [coupledSites, splitPairFam, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  abel

/-- **耦合两比特完整单站点 Pauli 分组族的 3/2 支配（R78 物理主定理）**：
`H = (g/2)(Z₁+Z₂) + J·Z₁Z₂`（有界度、有限范围），完整单站点 Pauli proposals
按真实 Bohr 分量分组装配（X/Y 带分裂频率 `δ± = g∓2J`、Z 单分量 @0），
在任意 `ρ`（取 `gibbsDiag (coupledLam g J) β` 即物理 Gibbs 态）下
`E_g ≤ (3/2)·E₀` 无条件成立——每站恰 k=2 对（含 `J > g/2` 的负 δ₂ 情形），
首个超过两个不同频率的物理族实例（数值对照 `experiments/res_splitpair_coupled.txt`）。 -/
theorem coupledTwoQubit_domination (β g J : ℝ) (ρ O : Operator 4) :
    (∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
            (splitPairNu (g + 2 * J) (g - 2 * J)) (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
              (splitPairNu (g + 2 * J) (g - 2 * J))
              (splitPairTwinFam (coupledSites i)) O).re
      + ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) β ρ ![0] ![tqZ1] O).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) β ρ ![0] ![tqZ2] O).re))
    ≤ 3 / 2 * (∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
            (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
              (splitPairTwinFam (coupledSites i)) O).re
      + ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) ρ ![tqZ1] O).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) ρ ![tqZ2] O).re)) := by
  -- 站级：k=2 分裂配对组支配（R78 主定理 ×2）
  have hsite : ∀ i : Fin 2,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
            (splitPairNu (g + 2 * J) (g - 2 * J)) (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
              (splitPairNu (g + 2 * J) (g - 2 * J))
              (splitPairTwinFam (coupledSites i)) O).re
      ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
            (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
              (splitPairTwinFam (coupledSites i)) O).re := by
    intro i
    fin_cases i
    · exact splitPairGroup_domination β (g + 2 * J) (g - 2 * J) ρ
        (matUnit 2 0 1) (matUnit 0 2 1) (matUnit 3 1 1) (matUnit 1 3 1) O
    · exact splitPairGroup_domination β (g + 2 * J) (g - 2 * J) ρ
        (matUnit 1 0 1) (matUnit 0 1 1) (matUnit 3 2 1) (matUnit 2 3 1) O
  -- Z 组：单分量 E_g = E₀，(3/2)E₀ − E_g = E₀/2 ≥ 0（直接展开）
  have hZ : ∀ P : Operator 4,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) β ρ ![0] ![P] O).re
      ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) ρ ![P] O).re := by
    intro P
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
    norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hnn : 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ P O) (parentFactor ρ P O)).re :=
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg _
    have hS : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0 := (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β 0 0).le
    have hSG : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0
        * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ P O) (parentFactor ρ P O)).re := mul_nonneg hS hnn
    linarith
  -- 合计：两组站级 + 两组 Z（纯实数线性组合）
  simp only [Fin.sum_univ_two]
  linarith [hsite 0, hsite 1, hZ tqZ1, hZ tqZ2]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
