import QuantumAlgorithmResearch.LCHSCommutatorScaling.ZeroFieldFilterModel
import Mathlib.Tactic
/-!
# Zero-Field Filter Locality and Extensive Fixed-Order Rotated Jet Bounds

This module proves the substantive statements of Proposition `prop:zero-field-filter-and-cubic-jet`
("Strict core preservation of the zero-field filter and extensive bounds for fixed-order rotated jets")
from `general_graph_normal_form.tex`:

1. Zero-field core-norm preservation under unitary diagonal evolution and `(1 / 12)` contraction
   under the right-logarithmic real-time filter `\mathcal{B}_{2TL}`.
2. The Cauchy exponential trade-off inequality `x * exp (-σ * x) ≤ 1 / (exp 1 * σ)` for `σ > 0`.
3. The zero-field diagonal commutator bound
   `siteCoreWeight coreSupport w_comm μ v ≤ zeroFieldCommutatorFactor Δ T σ * siteCoreWeight coreSupport w (μ + σ) v`.
4. The `(1 / 48)` contraction relating the zero-field Fréchet derivative core-norm factor
   `zeroFieldFrechetFactor` to `coreCommutatorFactor` via the first-moment bound `M₁ ≤ 1 / 96`.
5. The extensive global sum bound `∑ Q, w Q ≤ exp (-μ) * C * Fintype.card V` from an intensive
   core-norm bound `IsCoreNormBounded coreSupport w μ C` over non-empty cores.
6. The extensive `O(N)` bound for the third-order rotated jet `Q_3` at `μ = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-- Monotonicity of `siteCoreWeight` with respect to componentwise weight bounds (such as
norm-preserving zero-field real-time evolution `e^{i t (2TL)} X_Q e^{-i t (2TL)}`). -/
theorem siteCoreWeight_mono {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w₁ w₂ : CoreIdx → ℝ} (μ : ℝ) (v : V)
    (hw : ∀ Q : CoreIdx, w₁ Q ≤ w₂ Q) :
    siteCoreWeight coreSupport w₁ μ v ≤ siteCoreWeight coreSupport w₂ μ v := by
  unfold siteCoreWeight
  apply Finset.sum_le_sum
  intro Q _
  exact mul_le_mul_of_nonneg_left (hw Q) (Real.exp_nonneg _)

/-- Zero-field real-time evolution preserves the intensive core norm bound `C` whenever each
tagged core component preserves its operator norm (`w' Q ≤ w Q`). -/
theorem isCoreNormBounded_mono {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w' : CoreIdx → ℝ} {μ C : ℝ}
    (hw' : ∀ Q : CoreIdx, w' Q ≤ w Q)
    (hC : IsCoreNormBounded coreSupport w μ C) :
    IsCoreNormBounded coreSupport w' μ C := by
  intro v
  exact (siteCoreWeight_mono coreSupport μ v hw').trans (hC v)

/-- Site-wise `(1 / 12)` core-weight contraction of the zero-field right-logarithmic filter
`\mathcal{B}_{2TL}` when each core component satisfies `w' Q ≤ (1 / 12) * w Q`
(Eq. `eq:zero-field-filter-core-bounds`, part 1). -/
theorem siteCoreWeight_zeroFieldFilter_le {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w' : CoreIdx → ℝ} (μ : ℝ) (v : V)
    (hw' : ∀ Q : CoreIdx, w' Q ≤ (1 / 12 : ℝ) * w Q) :
    siteCoreWeight coreSupport w' μ v ≤ (1 / 12 : ℝ) * siteCoreWeight coreSupport w μ v := by
  unfold siteCoreWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q _
  calc
    Real.exp (μ * ((coreSupport Q).card : ℝ)) * w' Q
      ≤ Real.exp (μ * ((coreSupport Q).card : ℝ)) * ((1 / 12 : ℝ) * w Q) :=
        mul_le_mul_of_nonneg_left (hw' Q) (Real.exp_nonneg _)
    _ = (1 / 12 : ℝ) * (Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q) := by ring

/-- Intensive core-norm `(1 / 12)` contraction under the zero-field right-logarithmic filter
`\mathcal{B}_{2TL}` (`IsCoreNormBounded coreSupport w μ C → IsCoreNormBounded coreSupport w' μ ((1 / 12) * C)`). -/
theorem isCoreNormBounded_zeroFieldFilter {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w' : CoreIdx → ℝ} {μ C : ℝ}
    (hw' : ∀ Q : CoreIdx, w' Q ≤ (1 / 12 : ℝ) * w Q)
    (hC : IsCoreNormBounded coreSupport w μ C) :
    IsCoreNormBounded coreSupport w' μ ((1 / 12 : ℝ) * C) := by
  intro v
  calc
    siteCoreWeight coreSupport w' μ v
      ≤ (1 / 12 : ℝ) * siteCoreWeight coreSupport w μ v :=
        siteCoreWeight_zeroFieldFilter_le coreSupport μ v hw'
    _ ≤ (1 / 12 : ℝ) * C :=
        mul_le_mul_of_nonneg_left (hC v) (by norm_num)

/-- Cauchy exponential trade-off inequality: for all `σ > 0` and `x ≥ 0`,
`x * exp (-σ * x) ≤ 1 / (exp 1 * σ)`.
Proved directly from `1 + y ≤ exp y` at `y = σ * x - 1`. -/
theorem mul_exp_neg_mul_le {σ x : ℝ} (hσ : 0 < σ) (_hx : 0 ≤ x) :
    x * Real.exp (-σ * x) ≤ 1 / (Real.exp 1 * σ) := by
  have h_exp : σ * x ≤ Real.exp (σ * x - 1) := by
    linarith [Real.add_one_le_exp (σ * x - 1)]
  have h_prod : (σ * x) * Real.exp (-σ * x) ≤ Real.exp (-1) := by
    calc
      (σ * x) * Real.exp (-σ * x)
        ≤ Real.exp (σ * x - 1) * Real.exp (-σ * x) :=
          mul_le_mul_of_nonneg_right h_exp (Real.exp_nonneg _)
      _ = Real.exp ((σ * x - 1) + (-σ * x)) := (Real.exp_add _ _).symm
      _ = Real.exp (-1) := by ring_nf
  have h_one : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hσ)]
  calc
    x * Real.exp (-σ * x) * (Real.exp 1 * σ)
      = ((σ * x) * Real.exp (-σ * x)) * Real.exp 1 := by ring
    _ ≤ Real.exp (-1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right h_prod (Real.exp_nonneg 1)
    _ = 1 := h_one

/-- Natural-number specialization of the Cauchy exponential trade-off inequality:
for `σ > 0` and any cardinality `m : ℕ`, `(m : ℝ) * exp (-σ * m) ≤ 1 / (exp 1 * σ)`. -/
theorem nat_card_mul_exp_neg_mul_le {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    (m : ℝ) * Real.exp (-σ * (m : ℝ)) ≤ 1 / (Real.exp 1 * σ) :=
  mul_exp_neg_mul_le hσ (Nat.cast_nonneg m)

/-- Site-wise zero-field diagonal commutator bound (Eq. `eq:zero-field-filter-core-bounds`, part 2):
if each core commutator satisfies `w_comm Q ≤ 4 * Δ * T * |Q| * w Q`, then losing decay rate `σ > 0`
bounds the site core weight by `zeroFieldCommutatorFactor Δ T σ * siteCoreWeight coreSupport w (μ + σ) v`. -/
theorem siteCoreWeight_zeroFieldCommutator_le {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w_comm : CoreIdx → ℝ}
    {Δ T μ σ : ℝ} (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hσ : 0 < σ)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (hcomm : ∀ Q : CoreIdx, w_comm Q ≤ 4 * Δ * T * ((coreSupport Q).card : ℝ) * w Q)
    (v : V) :
    siteCoreWeight coreSupport w_comm μ v ≤
      zeroFieldCommutatorFactor Δ T σ * siteCoreWeight coreSupport w (μ + σ) v := by
  unfold siteCoreWeight zeroFieldCommutatorFactor
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q _
  set m : ℝ := ((coreSupport Q).card : ℝ)
  have hm_tradeoff : m * Real.exp (-σ * m) ≤ 1 / (Real.exp 1 * σ) :=
    nat_card_mul_exp_neg_mul_le hσ (coreSupport Q).card
  have h_exp_split : Real.exp (μ * m) = Real.exp ((μ + σ) * m) * Real.exp (-σ * m) := by
    rw [← Real.exp_add]
    ring_nf
  have h_factor_nonneg : 0 ≤ 4 * Δ * T * Real.exp ((μ + σ) * m) * w Q := by
    have h4ΔT : 0 ≤ 4 * Δ * T := by positivity
    exact mul_nonneg (mul_nonneg h4ΔT (Real.exp_nonneg _)) (hw Q)
  calc
    Real.exp (μ * m) * w_comm Q
      ≤ Real.exp (μ * m) * (4 * Δ * T * m * w Q) :=
        mul_le_mul_of_nonneg_left (hcomm Q) (Real.exp_nonneg _)
    _ = (4 * Δ * T * Real.exp ((μ + σ) * m) * w Q) * (m * Real.exp (-σ * m)) := by
        rw [h_exp_split]
        ring
    _ ≤ (4 * Δ * T * Real.exp ((μ + σ) * m) * w Q) * (1 / (Real.exp 1 * σ)) :=
        mul_le_mul_of_nonneg_left hm_tradeoff h_factor_nonneg
    _ = 4 * Δ * T / (Real.exp 1 * σ) * (Real.exp ((μ + σ) * m) * w Q) := by ring

/-- Intensive core-norm bound for the zero-field diagonal commutator `[2TL, X]`:
if `X` has core norm bounded by `C` at decay rate `μ + σ`, then `[2TL, X]` has core norm
bounded by `zeroFieldCommutatorFactor Δ T σ * C` at decay rate `μ`. -/
theorem isCoreNormBounded_zeroFieldCommutator {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w_comm : CoreIdx → ℝ}
    {Δ T μ σ C : ℝ} (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) (hσ : 0 < σ)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (hcomm : ∀ Q : CoreIdx, w_comm Q ≤ 4 * Δ * T * ((coreSupport Q).card : ℝ) * w Q)
    (hC : IsCoreNormBounded coreSupport w (μ + σ) C) :
    IsCoreNormBounded coreSupport w_comm μ (zeroFieldCommutatorFactor Δ T σ * C) := by
  intro v
  have h_fac_nonneg : 0 ≤ zeroFieldCommutatorFactor Δ T σ := by
    unfold zeroFieldCommutatorFactor
    have hnum : 0 ≤ 4 * Δ * T := by positivity
    have hden : 0 ≤ Real.exp 1 * σ := mul_nonneg (Real.exp_nonneg 1) hσ.le
    exact div_nonneg hnum hden
  calc
    siteCoreWeight coreSupport w_comm μ v
      ≤ zeroFieldCommutatorFactor Δ T σ * siteCoreWeight coreSupport w (μ + σ) v :=
        siteCoreWeight_zeroFieldCommutator_le coreSupport hΔ hT hσ hw hcomm v
    _ ≤ zeroFieldCommutatorFactor Δ T σ * C :=
        mul_le_mul_of_nonneg_left (hC v) h_fac_nonneg

/-- Exact `(1 / 48)` algebraic relation between `zeroFieldFrechetFactor` and `coreCommutatorFactor`. -/
theorem zeroFieldFrechetFactor_eq (μ σ₁ σ₂ : ℝ) :
    zeroFieldFrechetFactor μ σ₁ σ₂ = (1 / 48 : ℝ) * coreCommutatorFactor μ σ₁ σ₂ := by
  unfold zeroFieldFrechetFactor coreCommutatorFactor
  set D : ℝ := Real.exp 1 * σ₁ * σ₂ * (μ + σ₁ + σ₂)
  have hD : 24 * Real.exp 1 * σ₁ * σ₂ * (μ + σ₁ + σ₂) = 24 * D := by ring
  rw [hD, ← div_div]
  ring

/-- Non-negativity of `coreCommutatorFactor μ σ₁ σ₂` for `0 ≤ μ`, `0 < σ₁`, `0 < σ₂`. -/
theorem coreCommutatorFactor_nonneg {μ σ₁ σ₂ : ℝ}
    (hμ : 0 ≤ μ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 ≤ coreCommutatorFactor μ σ₁ σ₂ := by
  unfold coreCommutatorFactor
  have hsum : 0 < μ + σ₁ + σ₂ := by linarith
  have hden : 0 < Real.exp 1 * σ₁ * σ₂ * (μ + σ₁ + σ₂) :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos 1) hσ₁) hσ₂) hsum
  exact div_nonneg (by norm_num) hden.le

/-- Fréchet derivative vs commutator contraction (`1 / 48` factor):
for any first-moment bound `M₁ ≤ 1 / 96` (`M₁ ≤ zeroFieldFirstMomentBound`),
`2 * M₁ * coreCommutatorFactor μ σ₁ σ₂ ≤ zeroFieldFrechetFactor μ σ₁ σ₂` and
`zeroFieldFrechetFactor μ σ₁ σ₂ = (1 / 48) * coreCommutatorFactor μ σ₁ σ₂`. -/
theorem frechetFactor_le_of_firstMomentBound {μ σ₁ σ₂ M₁ : ℝ}
    (hμ : 0 ≤ μ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (_hM₁_nonneg : 0 ≤ M₁) (hM₁_le : M₁ ≤ 1 / 96) :
    2 * M₁ * coreCommutatorFactor μ σ₁ σ₂ ≤ zeroFieldFrechetFactor μ σ₁ σ₂ ∧
      zeroFieldFrechetFactor μ σ₁ σ₂ = (1 / 48 : ℝ) * coreCommutatorFactor μ σ₁ σ₂ := by
  refine ⟨?_, zeroFieldFrechetFactor_eq μ σ₁ σ₂⟩
  rw [zeroFieldFrechetFactor_eq]
  have h_comm_nonneg : 0 ≤ coreCommutatorFactor μ σ₁ σ₂ :=
    coreCommutatorFactor_nonneg hμ hσ₁ hσ₂
  have h2M₁ : 2 * M₁ ≤ 1 / 48 := by linarith
  exact mul_le_mul_of_nonneg_right h2M₁ h_comm_nonneg

/-- Helper lemma: for each non-empty core `Q` and `μ ≥ 0`, `w Q ≥ 0`,
`exp μ * w Q ≤ ∑ v : V, if v ∈ coreSupport Q then exp (μ * |Q|) * w Q else 0`. -/
private theorem exp_mul_weight_le_sum_indicator {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ) (μ : ℝ) (Q : CoreIdx)
    (h_nonempty : (coreSupport Q).Nonempty) (hμ : 0 ≤ μ) (hw : 0 ≤ w Q) :
    Real.exp μ * w Q ≤
      ∑ v : V, if v ∈ coreSupport Q then Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q else 0 := by
  have h_filter : Finset.univ.filter (fun v : V => v ∈ coreSupport Q) = coreSupport Q := by
    ext v
    simp
  rw [← Finset.sum_filter, h_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : 1 ≤ (coreSupport Q).card := Finset.Nonempty.card_pos h_nonempty
  have hcard_real : (1 : ℝ) ≤ ((coreSupport Q).card : ℝ) := by exact_mod_cast hcard_pos
  have h_exp_le : Real.exp μ ≤ Real.exp (μ * ((coreSupport Q).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      μ = μ * 1 := by ring
      _ ≤ μ * ((coreSupport Q).card : ℝ) := mul_le_mul_of_nonneg_left hcard_real hμ
  have h_card_exp :
      Real.exp μ ≤ ((coreSupport Q).card : ℝ) * Real.exp (μ * ((coreSupport Q).card : ℝ)) := by
    calc
      Real.exp μ = 1 * Real.exp μ := by ring
      _ ≤ ((coreSupport Q).card : ℝ) * Real.exp (μ * ((coreSupport Q).card : ℝ)) :=
        mul_le_mul hcard_real h_exp_le (Real.exp_nonneg _) (by positivity)
  calc
    Real.exp μ * w Q
      ≤ (((coreSupport Q).card : ℝ) * Real.exp (μ * ((coreSupport Q).card : ℝ))) * w Q :=
        mul_le_mul_of_nonneg_right h_card_exp hw
    _ = ((coreSupport Q).card : ℝ) * (Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q) := by ring

/-- Extensive global sum bound from an intensive core norm:
if every core `Q : CoreIdx` has non-empty vertex support `(coreSupport Q).Nonempty`,
`0 ≤ μ`, `0 ≤ w Q`, and `IsCoreNormBounded coreSupport w μ C`, then
`∑ Q : CoreIdx, w Q ≤ exp (-μ) * C * Fintype.card V`. -/
theorem extensive_global_sum_of_isCoreNormBounded {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ) {μ C : ℝ}
    (h_nonempty : ∀ Q : CoreIdx, (coreSupport Q).Nonempty)
    (hμ : 0 ≤ μ)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (hC : IsCoreNormBounded coreSupport w μ C) :
    ∑ Q : CoreIdx, w Q ≤ Real.exp (-μ) * C * (Fintype.card V : ℝ) := by
  have h_sum_exp :
      Real.exp μ * (∑ Q : CoreIdx, w Q) ≤ C * (Fintype.card V : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ Q : CoreIdx, Real.exp μ * w Q
        ≤ ∑ Q : CoreIdx, ∑ v : V,
            if v ∈ coreSupport Q then Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q else 0 := by
          apply Finset.sum_le_sum
          intro Q _
          exact exp_mul_weight_le_sum_indicator coreSupport w μ Q (h_nonempty Q) hμ (hw Q)
      _ = ∑ v : V, ∑ Q : CoreIdx,
            if v ∈ coreSupport Q then Real.exp (μ * ((coreSupport Q).card : ℝ)) * w Q else 0 :=
          Finset.sum_comm
      _ = ∑ v : V, siteCoreWeight coreSupport w μ v := by
          apply Finset.sum_congr rfl
          intro v _
          unfold siteCoreWeight
          rw [Finset.sum_filter]
      _ ≤ ∑ _v : V, C := by
          apply Finset.sum_le_sum
          intro v _
          exact hC v
      _ = C * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have h_cancel : Real.exp (-μ) * Real.exp μ = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ∑ Q : CoreIdx, w Q
      = (Real.exp (-μ) * Real.exp μ) * (∑ Q : CoreIdx, w Q) := by rw [h_cancel, one_mul]
    _ = Real.exp (-μ) * (Real.exp μ * (∑ Q : CoreIdx, w Q)) := by ring
    _ ≤ Real.exp (-μ) * (C * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left h_sum_exp (Real.exp_nonneg _)
    _ = Real.exp (-μ) * C * (Fintype.card V : ℝ) := by ring

/-- Third-order rotated jet extensive bound (Proposition `prop:zero-field-filter-and-cubic-jet`, part 3,
Eq. `eq:extensive-cubic-jet-bound`):
combining the intensive core bound `IsCoreNormBounded coreSupport w_Q3 1 M3` at `μ = 1`
with non-empty connected cores yields `∑ Q, w_Q3 Q ≤ exp (-1) * M3 * Fintype.card V`. -/
theorem cubicJet_extensive_bound {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w_Q3 : CoreIdx → ℝ) {M3 : ℝ}
    (h_nonempty : ∀ Q : CoreIdx, (coreSupport Q).Nonempty)
    (hw_Q3 : ∀ Q : CoreIdx, 0 ≤ w_Q3 Q)
    (hM3 : IsCoreNormBounded coreSupport w_Q3 1 M3) :
    ∑ Q : CoreIdx, w_Q3 Q ≤ Real.exp (-1) * M3 * (Fintype.card V : ℝ) := by
  simpa using
    extensive_global_sum_of_isCoreNormBounded coreSupport w_Q3 h_nonempty
      (by norm_num : (0 : ℝ) ≤ 1) hw_Q3 hM3

/-- Linearity of `siteCoreWeight` under componentwise addition. -/
theorem siteCoreWeight_add {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) (w₁ w₂ : CoreIdx → ℝ) (μ : ℝ) (v : V) :
    siteCoreWeight coreSupport (fun Q => w₁ Q + w₂ Q) μ v =
      siteCoreWeight coreSupport w₁ μ v + siteCoreWeight coreSupport w₂ μ v := by
  unfold siteCoreWeight
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of `siteCoreWeight` under scalar multiplication. -/
theorem siteCoreWeight_const_mul {V CoreIdx : Type*} [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) (c : ℝ) (w : CoreIdx → ℝ) (μ : ℝ) (v : V) :
    siteCoreWeight coreSupport (fun Q => c * w Q) μ v =
      c * siteCoreWeight coreSupport w μ v := by
  unfold siteCoreWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  ring

/-- Intensive core-norm budget propagation for the third-order rotated jet `Q_3`:
if each core component of `Q_3` is bounded by the explicit combination from
`3 H_3 = -C_{+,2} + (1/2)([2TL, C_{-,2}] + [H_1, C_{-,1}] + [H_2, C_{-,0}]) - W_2`
and `Q_3 = H_3 + i [H_2, S] - (1/3)[[H_1, S], S]`, then `w_Q3` satisfies
`IsCoreNormBounded` with budget `cubicJetCoreBudget`. -/
theorem isCoreNormBounded_cubicJet_of_components {V CoreIdx : Type*}
    [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V)
    {w_cPlus2 w_adL_cMinus2 w_comm_H1_cMinus1 w_comm_H2_cMinus0
      w_W2 w_comm_H2_S w_doubleComm_H1_S w_Q3 : CoreIdx → ℝ}
    {μ C_cPlus2 C_adL_cMinus2 C_comm_H1_cMinus1 C_comm_H2_cMinus0
      C_W2 C_comm_H2_S C_doubleComm_H1_S : ℝ}
    (hw_Q3_le : ∀ Q : CoreIdx,
      w_Q3 Q ≤ cubicJetCoreBudget
        (w_cPlus2 Q) (w_adL_cMinus2 Q) (w_comm_H1_cMinus1 Q) (w_comm_H2_cMinus0 Q)
        (w_W2 Q) (w_comm_H2_S Q) (w_doubleComm_H1_S Q))
    (h1 : IsCoreNormBounded coreSupport w_cPlus2 μ C_cPlus2)
    (h2 : IsCoreNormBounded coreSupport w_adL_cMinus2 μ C_adL_cMinus2)
    (h3 : IsCoreNormBounded coreSupport w_comm_H1_cMinus1 μ C_comm_H1_cMinus1)
    (h4 : IsCoreNormBounded coreSupport w_comm_H2_cMinus0 μ C_comm_H2_cMinus0)
    (h5 : IsCoreNormBounded coreSupport w_W2 μ C_W2)
    (h6 : IsCoreNormBounded coreSupport w_comm_H2_S μ C_comm_H2_S)
    (h7 : IsCoreNormBounded coreSupport w_doubleComm_H1_S μ C_doubleComm_H1_S) :
    IsCoreNormBounded coreSupport w_Q3 μ
      (cubicJetCoreBudget
        C_cPlus2 C_adL_cMinus2 C_comm_H1_cMinus1 C_comm_H2_cMinus0
        C_W2 C_comm_H2_S C_doubleComm_H1_S) := by
  intro v
  have h_step1 :
      siteCoreWeight coreSupport w_Q3 μ v ≤
        siteCoreWeight coreSupport
          (fun Q => cubicJetCoreBudget
            (w_cPlus2 Q) (w_adL_cMinus2 Q) (w_comm_H1_cMinus1 Q) (w_comm_H2_cMinus0 Q)
            (w_W2 Q) (w_comm_H2_S Q) (w_doubleComm_H1_S Q)) μ v :=
    siteCoreWeight_mono coreSupport μ v hw_Q3_le
  have h_linear :
      siteCoreWeight coreSupport
        (fun Q => cubicJetCoreBudget
          (w_cPlus2 Q) (w_adL_cMinus2 Q) (w_comm_H1_cMinus1 Q) (w_comm_H2_cMinus0 Q)
          (w_W2 Q) (w_comm_H2_S Q) (w_doubleComm_H1_S Q)) μ v =
        cubicJetCoreBudget
          (siteCoreWeight coreSupport w_cPlus2 μ v)
          (siteCoreWeight coreSupport w_adL_cMinus2 μ v)
          (siteCoreWeight coreSupport w_comm_H1_cMinus1 μ v)
          (siteCoreWeight coreSupport w_comm_H2_cMinus0 μ v)
          (siteCoreWeight coreSupport w_W2 μ v)
          (siteCoreWeight coreSupport w_comm_H2_S μ v)
          (siteCoreWeight coreSupport w_doubleComm_H1_S μ v) := by
    unfold cubicJetCoreBudget thirdOrderFlowCoreBudget
    simp only [siteCoreWeight_add, siteCoreWeight_const_mul]
  rw [h_linear] at h_step1
  unfold cubicJetCoreBudget thirdOrderFlowCoreBudget at h_step1 ⊢
  linarith [h1 v, h2 v, h3 v, h4 v, h5 v, h6 v, h7 v]

/-- Extensive global sum bound for `Q_3` directly from the 7 constituent core-norm bounds at `μ = 1`. -/
theorem cubicJet_extensive_bound_of_components {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V)
    {w_cPlus2 w_adL_cMinus2 w_comm_H1_cMinus1 w_comm_H2_cMinus0
      w_W2 w_comm_H2_S w_doubleComm_H1_S w_Q3 : CoreIdx → ℝ}
    {C_cPlus2 C_adL_cMinus2 C_comm_H1_cMinus1 C_comm_H2_cMinus0
      C_W2 C_comm_H2_S C_doubleComm_H1_S : ℝ}
    (h_nonempty : ∀ Q : CoreIdx, (coreSupport Q).Nonempty)
    (hw_Q3 : ∀ Q : CoreIdx, 0 ≤ w_Q3 Q)
    (hw_Q3_le : ∀ Q : CoreIdx,
      w_Q3 Q ≤ cubicJetCoreBudget
        (w_cPlus2 Q) (w_adL_cMinus2 Q) (w_comm_H1_cMinus1 Q) (w_comm_H2_cMinus0 Q)
        (w_W2 Q) (w_comm_H2_S Q) (w_doubleComm_H1_S Q))
    (h1 : IsCoreNormBounded coreSupport w_cPlus2 1 C_cPlus2)
    (h2 : IsCoreNormBounded coreSupport w_adL_cMinus2 1 C_adL_cMinus2)
    (h3 : IsCoreNormBounded coreSupport w_comm_H1_cMinus1 1 C_comm_H1_cMinus1)
    (h4 : IsCoreNormBounded coreSupport w_comm_H2_cMinus0 1 C_comm_H2_cMinus0)
    (h5 : IsCoreNormBounded coreSupport w_W2 1 C_W2)
    (h6 : IsCoreNormBounded coreSupport w_comm_H2_S 1 C_comm_H2_S)
    (h7 : IsCoreNormBounded coreSupport w_doubleComm_H1_S 1 C_doubleComm_H1_S) :
    ∑ Q : CoreIdx, w_Q3 Q ≤
      Real.exp (-1) *
        cubicJetCoreBudget
          C_cPlus2 C_adL_cMinus2 C_comm_H1_cMinus1 C_comm_H2_cMinus0
          C_W2 C_comm_H2_S C_doubleComm_H1_S *
        (Fintype.card V : ℝ) :=
  cubicJet_extensive_bound coreSupport w_Q3 h_nonempty hw_Q3
    (isCoreNormBounded_cubicJet_of_components coreSupport hw_Q3_le h1 h2 h3 h4 h5 h6 h7)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
