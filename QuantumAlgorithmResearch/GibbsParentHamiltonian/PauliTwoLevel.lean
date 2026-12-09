module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.ParentBridge
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! Explicit two-level Pauli/diagonal-Bohr instance of the Gibbs-parent question.
The conclusions concern these finite weighted forms and FormGapAtLeast predicates;
the original source operator/filtered-proposal transport and n≥2 comparison remain open.
Public QuantumAlgorithm FQNs and all mathematical declarations are preserved. -/

namespace QuantumAlgorithm
open Matrix

/-! ### d=2 完整 Pauli 实例 -/

/-- 对角 H 本征基下 X 的 `+δ` 分量 `E_{10}`。 -/
def pauli2M : Operator 2 := !![0, 0; 1, 0]

/-- 对角 H 本征基下 X 的 `−δ` 分量 `E_{01}`。 -/
def pauli2N : Operator 2 := !![0, 1; 0, 0]

/-- Pauli Z（`ν = 0` 分量）。 -/
def pauli2Z : Operator 2 := !![1, 0; 0, -1]

/-- **d=2 完整 Pauli 恒等式**：单站点完整 Pauli proposals `{X, Y, Z}`（按 Bohr 分量装配：
X ↦ (M,N)，Y ↦ (i·M, −i·N)，Z ↦ (Z)）在任意 `ρ`、任意 `δ` 下 `E_g = E_0`。
形式消费者可代入δ=λ₁−λ₀、任意ρ与ckgWeight β；源物理解释仍须filtered分量/权重运输。 -/
theorem pauli2_identity {β δ : ℝ} {ρ O : Operator 2} (W : ℝ → ℝ → ℝ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ] ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![pauli2Z] O
    = (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![pauli2Z] O := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel W, Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq W]

/-- **R3 首个正例（常数 1）**：d=2 完整 Pauli 实例上 `E_g ≤ 1·E_0`（实为恒等）。
数值对应：`experiments/res_pauli2_identity.txt`（α\* ≡ 1.000000，30 例随机/对角 H×β）。 -/
theorem pauli2_domination {β δ : ℝ} {ρ O : Operator 2} (W : ℝ → ℝ → ℝ) :
    ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ] ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![pauli2Z] O).re
    ≤ 1 * ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![pauli2Z] O).re := by
  have h := pauli2_identity (β := β) (δ := δ) (ρ := ρ) (O := O) W
  exact le_of_eq (by rw [h, one_mul])

/-! ### d=2 实例的谱隙谓词一致（δ_g = δ_0 的谓词形式） -/

/-- d=2 完整 Pauli 实例的实值阻尼形式 E_g（三耦合装配之和的实部）。 -/
noncomputable def pauli2Eg (W : ℝ → ℝ → ℝ) (β δ : ℝ) (ρ : Operator 2) :
    Operator 2 → ℝ :=
  fun O => ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
        ![pauli2M, pauli2N] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
        ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![pauli2Z] O).re

/-- d=2 完整 Pauli 实例的实值平坦形式 E_0。 -/
noncomputable def pauli2E0 (W : ℝ → ℝ → ℝ) (δ : ℝ) (ρ : Operator 2) : Operator 2 → ℝ :=
  fun O => ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ ![pauli2M, pauli2N] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ
        ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![pauli2Z] O).re

theorem pauli2Eg_eq (W : ℝ → ℝ → ℝ) (β δ : ℝ) (ρ O : Operator 2) :
    pauli2Eg W β δ ρ O = pauli2E0 W δ ρ O :=
  congrArg Complex.re (pauli2_identity W)

/-- d=2 完整 Pauli 实例的谱隙下界谓词一致（`δ_g = δ_0` 的谓词形式；
`formGap_transfer` 在 `α = 1` 下的实例化包装）。 -/
theorem pauli2_gap_iff (W : ℝ → ℝ → ℝ) (β δ : ℝ) (ρ X0 : Operator 2) (r : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2Eg W β δ ρ) X0 r ↔ Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2E0 W δ ρ) X0 r := by
  have hfun : pauli2Eg W β δ ρ = pauli2E0 W δ ρ := by
    funext O
    exact pauli2Eg_eq W β δ ρ O
  rw [hfun]

/-! ### Bohr 分量对接：对角 2×2 H 的显式Bohr分量 -/

/-- 对角 2×2 Hamiltonian `H = diag(l₀, l₁)`（ℂ 矩阵）。 -/
noncomputable def diagH2 (l0 l1 : ℝ) : Operator 2 :=
  Matrix.diagonal ![l0, l1]

/-- Pauli X（ℂ 矩阵）。 -/
def pauli2X : Operator 2 := !![(0 : ℂ), 1; 1, 0]

/-- Pauli Y（ℂ 矩阵）。 -/
def pauli2Y : Operator 2 := !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-! ### 分量的重构与条目级辅助 -/

/-- X 的重构：`X = M + N`。 -/
theorem pauli2_X_decomp : (pauli2M + pauli2N : Operator 2) = pauli2X := by
  ext i j
  simp only [pauli2M, pauli2N, pauli2X, Matrix.of_apply, Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Y 的重构：`Y = i·M − i·N`。 -/
theorem pauli2_Y_decomp :
    (Complex.I • pauli2M - Complex.I • pauli2N : Operator 2) = pauli2Y := by
  ext i j
  simp only [pauli2M, pauli2N, pauli2Y, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauli2M_entry (i j : Fin 2) :
    (pauli2M : Operator 2) i j = if i = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli2M]

theorem pauli2N_entry (i j : Fin 2) :
    (pauli2N : Operator 2) i j = if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli2N]

theorem pauli2Z_entry (i j : Fin 2) :
    (pauli2Z : Operator 2) i j = if i = 0 ∧ j = 0 then (1 : ℂ)
      else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli2Z]

theorem diagH2_entry (l0 l1 : ℝ) (i j : Fin 2) :
    (diagH2 l0 l1 : Operator 2) i j = if i = 0 ∧ j = 0 then ((l0 : ℝ) : ℂ)
      else if i = 1 ∧ j = 1 then ((l1 : ℝ) : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagH2]

/-! ### ad_H 特征方程（Bohr 分量的定义性质） -/

/-- `M = E₁₀` 是 ad_H 的 `δ = l₁ − l₀` 特征向量（Bohr 分量 `+δ` 的定义性质）。 -/
theorem diagH2_comm_pauli2M (l0 l1 : ℝ) :
    diagH2 l0 l1 * pauli2M - pauli2M * diagH2 l0 l1
      = ((l1 - l0 : ℝ) : ℂ) • pauli2M := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_two,
    pauli2M_entry, diagH2_entry]
  fin_cases i <;> fin_cases j <;> simp

/-- `N = E₀₁` 是 ad_H 的 `−δ` 特征向量（Bohr 分量 `−δ` 的定义性质）。 -/
theorem diagH2_comm_pauli2N (l0 l1 : ℝ) :
    diagH2 l0 l1 * pauli2N - pauli2N * diagH2 l0 l1
      = (-((l1 - l0 : ℝ) : ℂ)) • pauli2N := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_two,
    pauli2N_entry, diagH2_entry]
  fin_cases i <;> fin_cases j <;> simp

/-- `Z` 与对角 H 交换（`ν = 0` 分量）。 -/
theorem diagH2_comm_pauli2Z (l0 l1 : ℝ) :
    diagH2 l0 l1 * pauli2Z - pauli2Z * diagH2 l0 l1 = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
    pauli2Z_entry, diagH2_entry]
  fin_cases i <;> fin_cases j <;> simp

/-- 对角 H 是 Hermitian。 -/
theorem diagH2_isHermitian (l0 l1 : ℝ) : (diagH2 l0 l1).IsHermitian := by
  show (diagH2 l0 l1)ᴴ = diagH2 l0 l1
  ext i j
  simp only [Matrix.conjTranspose_apply, diagH2_entry]
  fin_cases i <;> fin_cases j <;> simp

/-! ### 对角频率代入 -/

/-- 对角频率代入：`δ = l₁ − l₀` 时 `pauli2_gap_iff` 给出对角 qubit H 的完整 Pauli
装配谱隙下界谓词一致（δ_g = δ_0）；配合 `diagH2_comm_*` 即知所用分量恰为
`X/Y/Z` 的 Bohr 分量。 -/
theorem pauli2_gap_iff_diagH2 (W : ℝ → ℝ → ℝ) (β l0 l1 : ℝ) (ρ X0 : Operator 2) (r : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2Eg W β (l1 - l0) ρ) X0 r
      ↔ Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2E0 W (l1 - l0) ρ) X0 r :=
  pauli2_gap_iff W β (l1 - l0) ρ X0 r

end QuantumAlgorithm
