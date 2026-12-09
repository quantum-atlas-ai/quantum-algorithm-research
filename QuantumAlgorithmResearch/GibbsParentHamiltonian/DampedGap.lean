module

public import Qatlib.Concepts.QuantumGibbs.CkgBounds.ParentPairedForm
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliTwoLevel
public import Qatlib.Concepts.QuantumGibbs.CkgBounds.CKGWeight
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.ParentHamiltonian
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! Damped-side explicit spectral gap on the qubit ladder family (R65).

This module continues the D08 qubit-ladder story (R42–R64): the damped source
form `E_g^S` diagonalizes in the same coordinates `(|x₀₁|², |x₁₀|², |u|²)` as the
flat form, with the cross parameter `σ` replaced by `σ·κ`, where
`κ = sech(βg/2) = 2·phaseKernel β (2g) ≤ 1`. Assembling the explicit damped gap
`r_g` with the two-frequency source domination (R54, any pair of frequencies)
closes the D08 endpoint `δ₀ ≥ (2/3)δ_g` on this concrete instance. -/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open QuantumAlgorithm

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### R65.1 有效交叉参数 -/

/-- 阻尼交叉参数 `κ = 2·phaseKernel β (2g) = sech(βg/2)`。 -/
noncomputable def ckgLadderKappa (β g : ℝ) : ℝ := 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (2 * g)

theorem ckgLadderKappa_nonneg (β g : ℝ) : 0 ≤ ckgLadderKappa β g := by
  rw [ckgLadderKappa, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel]
  positivity

theorem ckgLadderKappa_le_one (β g : ℝ) : ckgLadderKappa β g ≤ 1 := by
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_le_half β (2 * g)
  rw [ckgLadderKappa]
  linarith

theorem ckgLadderSigma_le_one (β g : ℝ) :
    Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) ≤ 1 := by
  have hx : (-(β ^ 2 / 16) * (4 * g ^ 2)) ≤ (0 : ℝ) := by
    nlinarith [sq_nonneg (β * g)]
  calc Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
      ≤ Real.exp (0 : ℝ) := (Real.exp_le_exp).mpr hx
    _ = 1 := by simp

/-- 有效交叉参数 `σ·κ ≤ 1`（两因子各 ≤ 1）。 -/
theorem ckgLadderSigmaKappa_le_one (β g : ℝ) :
    Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g ≤ 1 := by
  have h := mul_le_mul (ckgLadderSigma_le_one β g) (ckgLadderKappa_le_one β g)
    (ckgLadderKappa_nonneg β g) (by norm_num : (0 : ℝ) ≤ 1)
  rw [mul_one] at h
  exact h

theorem ckgLadderSigmaKappa_lt_one {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g < 1 := by
  have hσlt : Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [sq_pos_of_ne_zero (by nlinarith [hβ, hg] : (β * g : ℝ) ≠ 0)]
  have hκle := ckgLadderKappa_le_one β g
  have hκnn := ckgLadderKappa_nonneg β g
  have hσnn : 0 ≤ Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) := Real.exp_nonneg _
  nlinarith

/-! ### R65.2 阻尼形式的显式对角化 -/

/-- **E_g^S 在阶梯坐标下的完全显式对角化（R65 主定理 1）**：
与平坦形式 E₀ 相同的对角结构，交叉参数 `σ → σ·κ`
（`κ = 2·phaseKernel β 2g`；`u := c₁X₁₁ − c₂X₀₀`）。 -/
theorem ckgSourceDampedForm_qubitLadder_re (β g : ℝ) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g / 2
          * ((Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
              * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
                - 2 * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
                    * ckgLadderKappa β g) * (star (X 1 0) * X 0 1).re)
            + 2 * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) := by
  have h10 : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag ![g, 0] β) Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower X)
      (parentFactor (gibbsDiag ![g, 0] β) Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise X)).re
      = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag ![g, 0] β) Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise X)
          (parentFactor (gibbsDiag ![g, 0] β) Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower X)).re := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap]
    simp
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.CkgBounds.wdampedForm_re]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self β, show g - (-g) = 2 * g from by ring,
    show (-g) - g = -(2 * g) from by ring, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg β (2 * g)]
  rw [h10, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_raise_raise_re, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_raise_lower_re, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_lower_lower_re]
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_cross_ratio, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β (-g) g,
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_cross_ratio, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self_neg_twoLevel,
    ← Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self_twoLevel, ckgLadderKappa]
  ring

/-! ### R65.3 阻尼侧显式谱隙 -/

/-- 阻尼侧显式谱隙 `r_g = (s(1−σκ)/2)·min(c₁²+c₂², 2/(pe^{βg/2}))`。 -/
noncomputable def ckgQubitDampedGap (β g : ℝ) : ℝ :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
      * ckgLadderKappa β g) / 2)
    * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
      (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2))

theorem ckgQubitDampedGap_pos {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    0 < ckgQubitDampedGap β g := by
  have h1σk : 0 < 1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g := by
    have := ckgLadderSigmaKappa_lt_one hβ hg
    linarith
  have hK : 0 < Real.exp (β * g / 2) + Real.exp (-(β * g / 2)) := by positivity
  have hM2 : 0 < 2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2) := by positivity
  unfold ckgQubitDampedGap
  apply mul_pos
  · exact div_pos (mul_pos (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g) h1σk) (by norm_num)
  · exact lt_min hK hM2

/-- **阻尼侧主定理（R65 主定理 2）**：`r_g·Var_{√ρ}(X) ≤ E_g^S(X)` ∀X。 -/
theorem ckgDampedFormGap_qubitLadder {β g : ℝ} (_hβ : 0 < β) (_hg : 0 < g) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g]
        ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re)
      (CFC.sqrt (gibbsDiag ![g, 0] β)) (ckgQubitDampedGap β g) := by
  intro X
  show ckgQubitDampedGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) X
      ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g]
          ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re
  rw [ckgSourceDampedForm_qubitLadder_re, Qatlib.Concepts.GibbsSource.CkgBounds.hsVar_sqrt_gibbsDiag_two]
  -- 分解恒等式（σ → σκ 同形）
  have hsplit : Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
      - 2 * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
          * (star (X 1 0) * X 0 1).re
      = (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
          * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
        + (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
          * Complex.normSq (X 0 1 - X 1 0) := by
    have hc : (X 0 1 * (starRingEnd ℂ) (X 1 0)).re
        = (star (X 1 0) * X 0 1).re := by
      rw [Complex.star_def]
      exact congrArg Complex.re (mul_comm _ _)
    rw [Complex.normSq_sub, hc]
    ring
  rw [hsplit]
  have hSnn : 0 ≤ Complex.normSq (X 0 1) + Complex.normSq (X 1 0) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hUnn : 0 ≤ Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X) := Complex.normSq_nonneg _
  have hDnn : 0 ≤ Complex.normSq (X 0 1 - X 1 0) := Complex.normSq_nonneg _
  -- 系数不等式
  have h1σknn : 0 ≤ 1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
      * ckgLadderKappa β g := by
    have := ckgLadderSigmaKappa_le_one β g
    linarith
  have hm1 : ckgQubitDampedGap β g
      ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) / 2
        * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2))) := by
    unfold ckgQubitDampedGap
    exact mul_le_mul_of_nonneg_left (min_le_left _ _)
      (div_nonneg (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g).le h1σknn)
        (by norm_num))
  have hm2 : ckgQubitDampedGap β g
      * (Real.exp (β * g / 2) / (1 + Real.exp (β * g)))
      ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) := by
    have hr : ckgQubitDampedGap β g
        ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
            * ckgLadderKappa β g) / 2
          * (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) := by
      unfold ckgQubitDampedGap
      exact mul_le_mul_of_nonneg_left (min_le_right _ _)
        (div_nonneg (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g).le h1σknn)
          (by norm_num))
    have hpos : 0 < Real.exp (β * g / 2) / (1 + Real.exp (β * g)) := by positivity
    calc ckgQubitDampedGap β g * (Real.exp (β * g / 2) / (1 + Real.exp (β * g)))
        ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
            * ckgLadderKappa β g) / 2
            * (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)))
            * (Real.exp (β * g / 2) / (1 + Real.exp (β * g))) :=
          mul_le_mul_of_nonneg_right hr hpos.le
      _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) := by
          field_simp
  -- 逐项组装
  have e1 := mul_le_mul_of_nonneg_right hm1 hSnn
  have e2' : ckgQubitDampedGap β g
      * (Real.exp (β * g / 2) / (1 + Real.exp (β * g))
        * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X))
      ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
        * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X) := by
    have hle : ckgQubitDampedGap β g * (Real.exp (β * g / 2) / (1 + Real.exp (β * g)))
        ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g :=
      le_trans hm2 (by
        have hWsk : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
            * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g) :=
          mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g).le
            (mul_nonneg (Real.exp_nonneg _) (ckgLadderKappa_nonneg β g))
        nlinarith [hWsk])
    have h0 := mul_le_mul_of_nonneg_right hle hUnn
    rw [mul_assoc] at h0
    exact h0
  have hsDnn : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
      * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
      * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g) / 2
      * Complex.normSq (X 0 1 - X 1 0) := by
    have h1 := (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g).le
    have h2 : 0 ≤ Real.exp (β * g / 2) + Real.exp (-(β * g / 2)) := by positivity
    have h3 : 0 ≤ Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g :=
      mul_nonneg (Real.exp_nonneg _) (ckgLadderKappa_nonneg β g)
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3)
      (by norm_num)) hDnn
  calc ckgQubitDampedGap β g
        * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
          + Real.exp (β * g / 2) / (1 + Real.exp (β * g))
            * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X))
      = ckgQubitDampedGap β g * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
          + ckgQubitDampedGap β g
            * (Real.exp (β * g / 2) / (1 + Real.exp (β * g))
              * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) := by ring
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) / 2
          * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
          + ckgQubitDampedGap β g
            * (Real.exp (β * g / 2) / (1 + Real.exp (β * g))
              * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) := add_le_add_left e1 _
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) / 2
          * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
          + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
            * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X) := by linarith [e2']
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * ckgLadderKappa β g) / 2
          * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
          + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
            * (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
            * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g) / 2
            * Complex.normSq (X 0 1 - X 1 0)
          + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
            * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X) := by linarith [hsDnn]
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g / 2
          * ((Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
              * ((1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
                  * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0))
                + (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
                  * Complex.normSq (X 0 1 - X 1 0))
            + 2 * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) := by
        ring

/-! ### R65.4 {g,−g} 频率对转移与 D08 实例终点 -/

/-- **阶梯频率对的源支配转移（R65 主定理 3）**：任意二频率对源支配
（R54 `ckgSourceDomination_twoFreq`）在阶梯频率 {g,−g} 上的实例化。 -/
theorem ckgSourceFormGap_ladder {D : ℕ} {β g : ℝ} (ρ : Operator D)
    (A : Fin 2 → Operator D) {W : Operator D} {r : ℝ}
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ![g, -g] A X).re) W r) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ![g, -g] A X).re) W (2 * r / 3) := by
  have hdom : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDomination β ρ ![g, -g] A :=
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDomination_twoFreq g (-g) _ (fun a => by fin_cases a <;> simp) ρ A
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer (α := 3 / 2) (by norm_num) hdom hgap
  intro X
  have hX := h X
  rwa [show r / (3 / 2) = 2 * r / 3 from by field_simp] at hX

/-- **D08 实例终点（R65 主定理 4）**：`δ₀ ≥ (2/3)δ_g` 在单比特阶梯族上
完整闭合——阻尼侧显式谱隙 `r_g` 经源支配（常数 3/2）转移为平坦形式
`E₀^S` 的 `(2/3)r_g` 谱隙下界。 -/
theorem ckgTwoThirdsFormGap_qubitLadder {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g]
        ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re)
      (CFC.sqrt (gibbsDiag ![g, 0] β))
      (2 * ckgQubitDampedGap β g / 3) :=
  ckgSourceFormGap_ladder _ _
    (ckgDampedFormGap_qubitLadder hβ hg)


/-! ### R67 直接谱隙不弱于转移链：r₀ ≥ (2/3)r_g -/

private theorem cosh_ge_one' (t : ℝ) : 1 ≤ Real.cosh t := by
  have hc := Real.cosh_pos t
  have hsq : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by
    rw [← Real.cosh_sq_sub_sinh_sq]
    ring
  nlinarith [hc, hsq]

private theorem sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  have h := (Real.sinh_le_sinh).mpr ht
  simpa using h

/-- `tanh t ≤ t`（t ≥ 0）：h = t − tanh t 在 [0,∞) 递增且 h 0 = 0。 -/
theorem tanh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t := by
  have hder : ∀ s : ℝ,
      HasDerivAt (fun s => s - Real.tanh s)
        (1 - (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s)
            / Real.cosh s ^ 2) s := by
    intro s
    have hc := Ne.symm (ne_of_lt (Real.cosh_pos s))
    have h1 : HasDerivAt (fun s => Real.sinh s / Real.cosh s)
        ((Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2) s :=
      (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
    have h2 : HasDerivAt Real.tanh
        ((Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2) s := by
      have : (fun s => Real.sinh s / Real.cosh s) = Real.tanh := by
        funext s; exact (Real.tanh_eq_sinh_div_cosh s).symm
      rw [this] at h1
      exact h1
    exact (hasDerivAt_id s).sub h2
  have hmono : MonotoneOn (fun s => s - Real.tanh s) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _
      exact (((hder x).differentiableAt).continuousAt).continuousWithinAt
    · intro x _
      exact ((hder x).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hval : deriv (fun s => s - Real.tanh s) x
          = 1 - 1 / Real.cosh x ^ 2 := by
        rw [(hder x).deriv,
          show Real.cosh x * Real.cosh x = Real.cosh x ^ 2 from by ring,
          show Real.sinh x * Real.sinh x = Real.sinh x ^ 2 from by ring,
          Real.cosh_sq_sub_sinh_sq]
      rw [hval]
      have hc := Real.cosh_pos x
      have h1 := cosh_ge_one' x
      have hc2 : 0 < Real.cosh x ^ 2 := by positivity
      have hle : 1 / Real.cosh x ^ 2 ≤ 1 :=
        (div_le_one hc2).2 (by nlinarith [h1, hc])
      linarith
  have happl := hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 ht) ht
  simpa using happl

/-- **m=2 支配核判据的单变量形式（R67 核心不等式）**：
`e^{−τ²}(3 − 2sech τ) ≤ 1`（τ ≥ 0；τ = 0 取等号）。 -/
theorem sigma_three_two_sech_le_one {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-(τ ^ 2)) * (3 - 2 / Real.cosh τ) ≤ 1 := by
  have fder : ∀ t : ℝ,
      HasDerivAt (fun t => Real.exp (-(t ^ 2)) * (3 - 2 / Real.cosh t))
        (Real.exp (-(t ^ 2)) * -(2 * t) * (3 - 2 / Real.cosh t)
          + Real.exp (-(t ^ 2)) * (2 * Real.sinh t / Real.cosh t ^ 2)) t := by
    intro t
    have hu : HasDerivAt (fun s => Real.exp (-(s ^ 2)))
        (Real.exp (-(t ^ 2)) * -(2 * t)) t := by
      have hcomp := (Real.hasDerivAt_exp (-(t ^ 2))).comp t (hasDerivAt_pow 2 t).neg
      simpa [Function.comp_def] using hcomp
    have hd : HasDerivAt (fun s => 2 / Real.cosh s)
        (-(2 * Real.sinh t / Real.cosh t ^ 2)) t := by
      have hc2 : HasDerivAt (fun _ => (2 : ℝ)) 0 t := hasDerivAt_const t 2
      have h := hc2.fun_div (Real.hasDerivAt_cosh t)
        (Ne.symm (ne_of_lt (Real.cosh_pos t)))
      have hval : -(2 * Real.sinh t) / Real.cosh t ^ 2
          = -(2 * Real.sinh t / Real.cosh t ^ 2) := by ring
      simpa [Pi.div_def, hval] using h
    have h3 : HasDerivAt (fun _ => (3 : ℝ)) 0 t := hasDerivAt_const t 3
    have hv : HasDerivAt (fun s => 3 - 2 / Real.cosh s)
        (2 * Real.sinh t / Real.cosh t ^ 2) t := by
      simpa [Pi.sub_def, Pi.div_def] using h3.sub hd
    exact hu.mul hv
  have hmono : MonotoneOn
      (fun t => -(Real.exp (-(t ^ 2)) * (3 - 2 / Real.cosh t))) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _
      exact ((((fder x).differentiableAt)).neg.continuousAt).continuousWithinAt
    · intro x _
      exact ((fder x).differentiableAt.neg).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hc := Real.cosh_pos x
      have h1c : 1 / Real.cosh x ≤ 3 - 2 / Real.cosh x := by
        have := cosh_ge_one' x
        field_simp
        linarith
      have hconv : Real.sinh x / Real.cosh x ^ 2 = Real.tanh x / Real.cosh x := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
      have hkey : Real.tanh x / Real.cosh x ≤ x * (3 - 2 / Real.cosh x) := by
        have h1 : Real.tanh x / Real.cosh x ≤ x / Real.cosh x :=
          div_le_div_of_nonneg_right (tanh_le_self hx0) hc.le
        have h2 : x / Real.cosh x ≤ x * (3 - 2 / Real.cosh x) := by
          rw [div_eq_mul_one_div]
          nlinarith [h1c, hx0]
        exact le_trans h1 h2
      have hdneg : HasDerivAt
          (fun t => -(Real.exp (-(t ^ 2)) * (3 - 2 / Real.cosh t)))
          (-(Real.exp (-(x ^ 2)) * -(2 * x) * (3 - 2 / Real.cosh x)
            + Real.exp (-(x ^ 2)) * (2 * Real.sinh x / Real.cosh x ^ 2))) x :=
        (fder x).neg
      have hconv2 : 2 * Real.sinh x / Real.cosh x ^ 2
          = 2 * (Real.tanh x / Real.cosh x) := by
        rw [show 2 * Real.sinh x / Real.cosh x ^ 2
            = 2 * (Real.sinh x / Real.cosh x ^ 2) from by ring, hconv]
      rw [hdneg.deriv, hconv2]
      have hexp : (0 : ℝ) < Real.exp (-(x ^ 2)) := Real.exp_pos _
      have hsub : 2 * (Real.tanh x / Real.cosh x)
          ≤ 2 * x * (3 - 2 / Real.cosh x) := by linarith [hkey]
      nlinarith [hsub, hexp]
  have hf0 : Real.exp (-(0 : ℝ) ^ 2) * (3 - 2 / Real.cosh 0) = 1 := by
    norm_num [Real.cosh_zero]
  have happl := hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 hτ) hτ
  change -(Real.exp (-(0 : ℝ) ^ 2) * (3 - 2 / Real.cosh 0))
      ≤ -(Real.exp (-(τ ^ 2)) * (3 - 2 / Real.cosh τ)) at happl
  rw [hf0] at happl
  linarith

/-- **直接谱隙不弱于转移链（R67 主定理）**：`r₀ ≥ (2/3)r_g`——
等价于 m=2 N-PSD 判据 `σ(3−2κ) ≤ 1`，即 R66 数值发现的解析证明。
D08 单比特实例端到端第 5 步完全 Lean 化。 -/
theorem ckgLadderGap_ge_twoThirds (β g : ℝ) :
    2 * ckgQubitDampedGap β g / 3 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g := by
  have hkey : Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
      * (3 - 2 * ckgLadderKappa β g) ≤ 1 := by
    have hτ : 0 ≤ |β * g / 2| := abs_nonneg _
    have h := sigma_three_two_sech_le_one hτ
    have hsq : (|β * g / 2| : ℝ) ^ 2 = (β ^ 2 / 16) * (4 * g ^ 2) := by
      by_cases h0 : 0 ≤ β * g / 2
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (by linarith : (β * g / 2 : ℝ) < 0)]; ring
    have hcosh : Real.cosh |β * g / 2| = Real.cosh (β * g / 2) := by
      by_cases h0 : 0 ≤ β * g / 2
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg (by linarith : (β * g / 2 : ℝ) < 0), Real.cosh_neg]
    rw [hsq, hcosh] at h
    rw [ckgLadderKappa, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel,
      show β * (2 * g) / 4 = β * g / 2 from by ring,
      show ((2 : ℝ) * (1 / (2 * Real.cosh (β * g / 2))))
          = 1 / Real.cosh (β * g / 2) from by field_simp]
    rw [show Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          = Real.exp (-(β ^ 2 / 16 * (4 * g ^ 2))) from by congr 1; ring,
      show (3 - 2 * (1 / Real.cosh (β * g / 2)))
          = 3 - 2 / Real.cosh (β * g / 2) from by field_simp]
    exact h
  -- 代数组装：r₀ − (2/3)r_g = (s·M/6)·(1 − σ(3−2κ)) ≥ 0
  have hs : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g := (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos β g g).le
  have hM : 0 ≤ min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
      (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) := by
    apply le_min
    · positivity
    · positivity
  have hsm : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
      * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) := mul_nonneg hs hM
  have key : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
      * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))) / 2
      * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2))
      - 2 * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
        * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g) / 2
        * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2))) / 3
      = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
          * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
            (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) / 6)
        * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
          * (3 - 2 * ckgLadderKappa β g)) := by
    field_simp
    ring
  have hprod : 0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
      * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
        (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) / 6)
    * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
      * (3 - 2 * ckgLadderKappa β g)) := by
    have hnn : 0 ≤ 1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
        * (3 - 2 * ckgLadderKappa β g) := by linarith
    exact mul_nonneg (by positivity) hnn
  calc 2 * ckgQubitDampedGap β g / 3
      = 2 * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
        * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g) / 2
        * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2))) / 3 := by
        rfl
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
        * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))) / 2
        * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2))
        - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
          * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
            (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) / 6)
          * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
            * (3 - 2 * ckgLadderKappa β g)) := by
        rw [← key]; ring
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
        * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))) / 2
        * min (Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
          (2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)) := by
        have := hprod
        linarith
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g := by
        rfl

/-! ### R68 min 支消去：无 min 的显式谱隙公式 -/

/-- p 支恒等于 `4cosh(βg/2)`（R66 数值发现的解析形式）。 -/
theorem ckgLadderPBranch_eq (β g : ℝ) :
    2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)
      = 4 * Real.cosh (β * g / 2) := by
  have he : (0:ℝ) < Real.exp (β * g / 2) := Real.exp_pos _
  have hexp : Real.exp (β * g) = Real.exp (β * g / 2) * Real.exp (β * g / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : (1:ℝ) = Real.exp (β * g / 2) * Real.exp (-(β * g / 2)) := by
    rw [← Real.exp_add, show β * g / 2 + -(β * g / 2) = 0 from by ring]
    exact Real.exp_zero.symm
  rw [Real.cosh_eq]
  field_simp
  rw [hexp, hexp2]
  ring

/-- **平坦谱隙的无 min 显式公式**：min 恒取 K 支 `c₁²+c₂² = 2cosh(βg/2)`。 -/
theorem ckgQubitGap_eq (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)))
          * Real.cosh (β * g / 2) := by
  have h1 : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      = 2 * Real.cosh (β * g / 2) := by
    rw [Real.cosh_eq]
    field_simp
  have hle : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      ≤ 2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2) := by
    rw [h1, ckgLadderPBranch_eq]
    nlinarith [Real.cosh_pos (β * g / 2)]
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap
  rw [min_eq_left hle, h1]
  ring

/-- **阻尼谱隙的无 min 显式公式**。 -/
theorem ckgQubitDampedGap_eq (β g : ℝ) :
    ckgQubitDampedGap β g
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
          * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
          * Real.cosh (β * g / 2) := by
  have h1 : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      = 2 * Real.cosh (β * g / 2) := by
    rw [Real.cosh_eq]
    field_simp
  have hle : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      ≤ 2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2) := by
    rw [h1, ckgLadderPBranch_eq]
    nlinarith [Real.cosh_pos (β * g / 2)]
  unfold ckgQubitDampedGap
  rw [min_eq_left hle, h1]
  ring

/-! ### R69 尺度结构：r₀ 只依赖乘积 βg——一致正常数下界 -/

/-- **尺度引理（R69 主定理 1）**：平坦谱隙只依赖乘积 `t = βg`：
`r₀ = ckgC·e^{−t²/4}(1−e^{−t²/4})cosh(t/2)`——β 与 g 无独立自由度。 -/
theorem ckgQubitGap_scale_eq (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-((β * g) ^ 2 / 4))
        * (1 - Real.exp (-((β * g) ^ 2 / 4))) * Real.cosh (β * g / 2) := by
  have hsq : (-(β ^ 2 / 16)) * (4 * g ^ 2) = -((β * g) ^ 2 / 4) := by
    have h := sq (β * g)
    nlinarith [h]
  have hexp : Real.exp (-(β ^ 2 / 16) * ((g - g) ^ 2 + 2 * g ^ 2 + 2 * g ^ 2))
      = Real.exp (-((β * g) ^ 2 / 4)) := by
    congr 1
    have h := sq (β * g)
    nlinarith [h]
  rw [ckgQubitGap_eq, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight, hexp, hsq]

/-- **一致正常数下界（R69 主定理 2）**：对任意 β > 0，取能隙间隔
`g = 1/β` 的阶梯族，平坦谱隙等于 **β-无关的显式正常数**
`ckgC·e^{−1/4}(1−e^{−1/4})cosh(1/2) ≈ 5.3e−2`——原始终点
「δ₀ ≥ c(β)Δ」在单比特实例上强化为一致常数 c。 -/
theorem ckgQubitGap_at_inv_eq (β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β (1 / β)
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(1 / 4 : ℝ)) * (1 - Real.exp (-(1 / 4 : ℝ)))
          * Real.cosh (1 / 2 : ℝ) := by
  rw [ckgQubitGap_scale_eq, show β * (1 / β) = 1 from by field_simp]
  norm_num

theorem ckgQubitGap_at_inv_pos (β : ℝ) (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β (1 / β) := by
  rw [ckgQubitGap_at_inv_eq β hβ]
  have h1 : (0 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by positivity
  have h2 : (0 : ℝ) < Real.cosh (1 / 2 : ℝ) := Real.cosh_pos _
  have h3 : Real.exp (-(1 / 4 : ℝ)) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    norm_num
  exact mul_pos (mul_pos (mul_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos h1) (by linarith)) h2

/-! ### R70 达到见证：Pauli X 使 r₀ 与 r_g 同时取等号 -/

/-- Pauli X = E₀₁ + E₁₀：r₀ 与 r_g 的共同达到见证（坐标 x₀₁ = x₁₀ = 1，
对角为零，故 u = 0）。 -/
def qubitX : Operator 2 := Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise + Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower

theorem qubitX_offdiag (k l : Fin 2) (h : k ≠ l) : qubitX k l = 1 := by
  simp [qubitX, Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower, matUnit_apply]
  fin_cases k <;> fin_cases l <;> simp_all

theorem qubitX_diag (k : Fin 2) : qubitX k k = 0 := by
  simp [qubitX, Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower, matUnit_apply]
  fin_cases k <;> simp_all

theorem ckgLadderU_qubitX (β g : ℝ) : Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g qubitX = 0 := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU, qubitX_diag, qubitX_diag]
  simp

theorem hsVar_qubitX (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX = 2 := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsVar_sqrt_gibbsDiag_two, qubitX_offdiag _ _ (by decide), qubitX_offdiag _ _ (by decide),
    ckgLadderU_qubitX]
  norm_num

theorem ckgSourcePlainForm_qubitX_eq (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g := by
  have hK : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      = 2 * Real.cosh (β * g / 2) := by
    rw [Real.cosh_eq]
    field_simp
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm_qubitLadder_re, qubitX_offdiag _ _ (by decide),
    qubitX_offdiag _ _ (by decide), ckgLadderU_qubitX, ckgQubitGap_eq]
  norm_num
  rw [hK]
  ring

theorem ckgSourceDampedForm_qubitX_eq (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = 2 * ckgQubitDampedGap β g := by
  have hK : Real.exp (β * g / 2) + Real.exp (-(β * g / 2))
      = 2 * Real.cosh (β * g / 2) := by
    rw [Real.cosh_eq]
    field_simp
  rw [ckgSourceDampedForm_qubitLadder_re, qubitX_offdiag _ _ (by decide),
    qubitX_offdiag _ _ (by decide), ckgLadderU_qubitX, ckgQubitDampedGap_eq]
  norm_num
  rw [hK]
  ring

/-- **r₀ 达到见证（R70 主定理）**：gap 不等式在 Pauli X 处取等号——
结合 `ckgSourceFormGap_qubitLadder`（∀X 下界），r₀ 是该实例的
**精确**谱隙 δ₀，而非仅下界。 -/
theorem ckgQubitGap_attained (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX := by
  rw [ckgSourcePlainForm_qubitX_eq, hsVar_qubitX]
  ring

/-- **r_g 达到见证（R70 主定理）**：阻尼 gap 不等式同样在 X 取等号——
r_g 是阻尼侧精确谱隙 δ_g。 -/
theorem ckgQubitDampedGap_attained (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = ckgQubitDampedGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX := by
  rw [ckgSourceDampedForm_qubitX_eq, hsVar_qubitX]
  ring

/-! ### R71 可达性：完整 Pauli 分组口径的 CKG 支配 -/

/-- **R71 可达性主定理**：单比特完整单站点 Pauli proposals（DLL/CKG 分组
装配：X ↦ (M,N)、Y ↦ (iM,−iN)、Z ↦ (Z)，组间无交叉）在 CKG 源权重下
`E_g ≤ 1·E₀`（`pauli2_domination` 的权重实例化，恒等）——远强于 3/2。
经核验的无约束三频负方向（`experiments/res_reachability.txt` ①）属于
全交叉分量口径，不在本分组口径内；数值确认本口径恒等（②）。 -/
theorem ckgPauli2Full_domination (β δ : ℝ) (ρ O : Operator 2) :
    ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
        (β := β) (ρ := ρ) (ν := ![δ, -δ]) (A := ![pauli2M, pauli2N]) (X := O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
          (β := β) (ρ := ρ) (ν := ![δ, -δ])
          (A := ![Complex.I • pauli2M, -Complex.I • pauli2N]) (X := O))
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![0] a) (![0] b))
          (β := β) (ρ := ρ) (ν := ![0]) (A := ![pauli2Z]) (X := O)).re
    ≤ 1 * ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
        (ρ := ρ) (A := ![pauli2M, pauli2N]) (X := O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
          (ρ := ρ) (A := ![Complex.I • pauli2M, -Complex.I • pauli2N]) (X := O))
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![0] a) (![0] b))
          (ρ := ρ) (A := ![pauli2Z]) (X := O)).re :=
  pauli2_domination (fun ν ν' => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν ν')

/-! ### R74 两比特无耦合：pauli2 恒等提升（pairFamily_cancel 组装） -/

/-- 均匀取负的族在阻尼形式下不变（|−1|² = 1）。 -/
theorem wdampedForm_neg_family {D : ℕ} {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (β : ℝ)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν (fun a => -(A a)) X = Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X := by
  have hnn : ∀ U V : Operator D, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (-U) (-V) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V := by
    intro U V
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_neg, neg_mul_neg]
  have hlin : ∀ B : Operator D, parentFactor ρ (-(B)) X = -(parentFactor ρ B X) := by
    intro B
    rw [parentFactor_apply, parentFactor_apply, sharp, sharp, flat, flat]
    noncomm_ring
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, hlin, hnn]

/-- 均匀取负的族在平坦形式下不变。 -/
theorem wplainForm_neg_family {D : ℕ} {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (fun a => -(A a)) X = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X := by
  have hnn : ∀ U V : Operator D, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (-U) (-V) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V := by
    intro U V
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_neg, neg_mul_neg]
  have hlin : ∀ B : Operator D, parentFactor ρ (-(B)) X = -(parentFactor ρ B X) := by
    intro B
    rw [parentFactor_apply, parentFactor_apply, sharp, sharp, flat, flat]
    noncomm_ring
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, hlin, hnn]

/-- N⊗I = E₀₂ + E₁₃（site-1 升分量，无耦合频率 +g）。 -/
def tqN1 : Operator 4 := Matrix.of fun i j =>
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then (1 : ℂ) else 0

/-- M⊗I = E₂₀ + E₃₁（site-1 降分量，频率 −g）。 -/
def tqM1 : Operator 4 := Matrix.of fun i j =>
  if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then (1 : ℂ) else 0

/-- I⊗N = E₀₁ + E₂₃（site-2 升分量）。 -/
def tqN2 : Operator 4 := Matrix.of fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then (1 : ℂ) else 0

/-- I⊗M = E₁₀ + E₃₂（site-2 降分量）。 -/
def tqM2 : Operator 4 := Matrix.of fun i j =>
  if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then (1 : ℂ) else 0

/-- Z⊗I = diag(1,1,−1,−1)（site-1 Z，频率 0）。 -/
def tqZ1 : Operator 4 := Matrix.of fun i j =>
  if i = j ∧ (i = 0 ∨ i = 1) then (1 : ℂ) else if i = j then (-1 : ℂ) else 0

/-- I⊗Z = diag(1,−1,1,−1)（site-2 Z，频率 0）。 -/
def tqZ2 : Operator 4 := Matrix.of fun i j =>
  if i = j ∧ (i = 0 ∨ i = 2) then (1 : ℂ) else if i = j then (-1 : ℂ) else 0

/-- **两比特无耦合恒等（R74 主定理）**：完整单站点 Pauli proposals
{X₁,Y₁,Z₁,X₂,Y₂,Z₂} 按真实 Bohr 分量分组装配（X₁ ↦ (N⊗I, M⊗I) 等，
Y 带 ∓i，Z 单分量）在任意 ρ 与任意权重 W 下 **E_g = E₀ 精确成立**——
pauli2 恒等从 n=1 提升到 n=2（无耦合）；`pairFamily_cancel` ×4 +
`singleFamily_eq` ×2 的纯代数组装，不依赖谱结构。 -/
theorem twoQubitUncoupled_pauliIdentity (β g : ℝ) (W : ℝ → ℝ → ℝ)
    (ρ O : Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g] ![tqN1, tqM1] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
          ![-Complex.I • tqN1, Complex.I • tqM1] O
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
            ![tqN2, tqM2] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
            ![-Complex.I • tqN2, Complex.I • tqM2] O)
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![tqZ1] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![tqZ2] O))
    = (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ ![tqN1, tqM1] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
          ![-Complex.I • tqN1, Complex.I • tqM1] O
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ ![tqN2, tqM2] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
            ![-Complex.I • tqN2, Complex.I • tqM2] O)
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![tqZ1] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![tqZ2] O)) := by
  have h1 := Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel (β := β) (ρ := ρ) (ν := ![g, -g]) (M := tqN1)
    (N := tqM1) (O := O) W
  have h2 := Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel (β := β) (ρ := ρ) (ν := ![g, -g]) (M := tqN2)
    (N := tqM2) (O := O) W
  have hnY1d : Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
      ![-Complex.I • tqN1, Complex.I • tqM1] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
          ![Complex.I • tqN1, -Complex.I • tqM1] O := by
    rw [show (![-Complex.I • tqN1, Complex.I • tqM1] : Fin 2 → Operator 4)
        = (fun a => -(![Complex.I • tqN1, -Complex.I • tqM1] a)) from by
        funext a; fin_cases a <;> simp,
      wdampedForm_neg_family]
  have hnY1p : Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
      ![-Complex.I • tqN1, Complex.I • tqM1] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
          ![Complex.I • tqN1, -Complex.I • tqM1] O := by
    rw [show (![-Complex.I • tqN1, Complex.I • tqM1] : Fin 2 → Operator 4)
        = (fun a => -(![Complex.I • tqN1, -Complex.I • tqM1] a)) from by
        funext a; fin_cases a <;> simp,
      wplainForm_neg_family]
  have hnY2d : Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
      ![-Complex.I • tqN2, Complex.I • tqM2] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
          ![Complex.I • tqN2, -Complex.I • tqM2] O := by
    rw [show (![-Complex.I • tqN2, Complex.I • tqM2] : Fin 2 → Operator 4)
        = (fun a => -(![Complex.I • tqN2, -Complex.I • tqM2] a)) from by
        funext a; fin_cases a <;> simp,
      wdampedForm_neg_family]
  have hnY2p : Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
      ![-Complex.I • tqN2, Complex.I • tqM2] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
          ![Complex.I • tqN2, -Complex.I • tqM2] O := by
    rw [show (![-Complex.I • tqN2, Complex.I • tqM2] : Fin 2 → Operator 4)
        = (fun a => -(![Complex.I • tqN2, -Complex.I • tqM2] a)) from by
        funext a; fin_cases a <;> simp,
      wplainForm_neg_family]
  rw [hnY1d, hnY1p, hnY2d, hnY2p,
    Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq (β := β) (ν0 := 0) (ρ := ρ) (P := tqZ1) (O := O) W,
    Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq (β := β) (ν0 := 0) (ρ := ρ) (P := tqZ2) (O := O) W]
  rw [← h1, ← h2]

/-! ### R75 任意配对装配：恒等的一般化（无耦合任意 n 的抽象形式） -/

/-- **任意配对装配恒等（R75 主定理）**：任意有限组配对族
`(M_j, N_j) @ ±δ_j` 及其 ±i 旋转孪生，加上任意单分量族，在任意权重
W、任意 ρ 下 `E_g = E₀` 精确成立——pauli2 恒等的完全一般装配形式。
无耦合 n-qubit 完整单站点 Pauli 家族是其特例（每个 X_i ↦ (N_i,M_i)、
Y_i ↦ (∓iN_i,±iM_i) 构成配对；Bohr 分解的配对结构是唯一物理输入）。 -/
theorem pairedAssembly_identity {D n k : ℕ} (δ : Fin n → ℝ)
    (MN : Fin n → Operator D) (NN : Fin n → Operator D) (P : Fin k → Operator D)
    (W : ℝ → ℝ → ℝ) (β : ℝ) (ρ : Operator D) (O : Operator D) :
    ((∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
        ![MN j, NN j] O)
      + ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
          ![Complex.I • MN j, -Complex.I • NN j] O
      + ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![P i] O)
    = ((∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
          ![MN j, NN j] O)
      + ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
          ![Complex.I • MN j, -Complex.I • NN j] O
      + ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![P i] O) := by
  have hpair : ∀ j : Fin n,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
          ![MN j, NN j] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
            ![Complex.I • MN j, -Complex.I • NN j] O)
      = (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
            ![MN j, NN j] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
            ![Complex.I • MN j, -Complex.I • NN j] O) :=
    fun j => Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel W
  have hsingle : ∀ i : Fin k,
      Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![P i] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![P i] O :=
    fun i => Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq W
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_congr rfl fun i _ => hsingle i]

/-! ### R76 Bohr 配对验证：连接 pairedAssembly_identity 与物理模型 -/

/-- sharp 的加性（相似共轭线性）。 -/
private theorem sharp_add' {D : ℕ} (ρ A B : Operator D) :
    sharp ρ (A + B) = sharp ρ A + sharp ρ B := by
  rw [sharp, sharp, sharp, ← Matrix.add_mul, ← Matrix.mul_add]

/-- tqN1 的矩阵单元分解。 -/
theorem tqN1_eq : tqN1 = matUnit 0 2 1 + matUnit 1 3 1 := by
  ext i j
  simp [tqN1, matUnit_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem tqM1_eq : tqM1 = matUnit 2 0 1 + matUnit 3 1 1 := by
  ext i j
  simp [tqM1, matUnit_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem tqN2_eq : tqN2 = matUnit 0 1 1 + matUnit 2 3 1 := by
  ext i j
  simp [tqN2, matUnit_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem tqM2_eq : tqM2 = matUnit 1 0 1 + matUnit 3 2 1 := by
  ext i j
  simp [tqM2, matUnit_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **tqN1 是 sharp 特征向量（R76）**：两比特无耦合 Gibbs 态下频率 +g。 -/
theorem sharp_tqN1 (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqN1
      = ((Real.exp (-(β * g / 4)) : ℝ) : ℂ) • tqN1 := by
  rw [tqN1_eq, sharp_add']
  have h1 := sharp_matUnit ![g, 0, 0, -g] β 0 2 1
  have h2 := sharp_matUnit ![g, 0, 0, -g] β 1 3 1
  simp at h1 h2
  rw [h1, h2, smul_add]
  congr 1 <;> push_cast <;> ring

theorem sharp_tqM1 (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqM1
      = ((Real.exp (β * g / 4) : ℝ) : ℂ) • tqM1 := by
  rw [tqM1_eq, sharp_add']
  have h1 := sharp_matUnit ![g, 0, 0, -g] β 2 0 1
  have h2 := sharp_matUnit ![g, 0, 0, -g] β 3 1 1
  simp at h1 h2
  rw [h1, h2, smul_add]
  congr 1 <;> push_cast <;> ring

theorem sharp_tqN2 (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqN2
      = ((Real.exp (-(β * g / 4)) : ℝ) : ℂ) • tqN2 := by
  rw [tqN2_eq, sharp_add']
  have h1 := sharp_matUnit ![g, 0, 0, -g] β 0 1 1
  have h2 := sharp_matUnit ![g, 0, 0, -g] β 2 3 1
  simp at h1 h2
  rw [h1, h2, smul_add]
  congr 1 <;> push_cast <;> ring

theorem sharp_tqM2 (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqM2
      = ((Real.exp (β * g / 4) : ℝ) : ℂ) • tqM2 := by
  rw [tqM2_eq, sharp_add']
  have h1 := sharp_matUnit ![g, 0, 0, -g] β 1 0 1
  have h2 := sharp_matUnit ![g, 0, 0, -g] β 3 2 1
  simp at h1 h2
  rw [h1, h2, smul_add]
  congr 1 <;> push_cast <;> ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
