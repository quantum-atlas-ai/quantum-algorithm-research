import QuantumAlgorithmResearch.LCHSCommutatorScaling.TruncatedFilterLocalityModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.ZeroFieldFilter
/-!
# Time-Truncated Filter Decomposition and Finite-Radius Duhamel Cone Proofs

This module formalizes Proposition `prop:finite-field-truncated-filter-locality`
("Time-truncated filter decomposition and finite-radius Duhamel cone approximation at
finite `ω`") from
`general_graph_normal_form.tex`
(Eqs. `eq:truncated-filter-tail-bound`–`eq:short-time-filter-core-contraction`).

## Main Results
1. **Exponentially Small Long-Time Filter Tail (`eq:truncated-filter-tail-bound`)**:
   - `truncatedFilterTailFactor_pos`, `truncatedFilterTailFactor_le_one_twelfth`,
     `truncatedFilterGeometricTailFactor_pos`, and `logarithmicFilterCutoff_tail_identity`.
2. **Duhamel Cone Combinatorics & Short-Time Dyson Convergence Window**:
   - `rising_prod_eq_factorial_mul_choose`: `∏ j ∈ range k, (q + j) = k! * choose(q + k - 1, k)`.
   - `duhamelStepBound_eq_simplex_mul_rising_prod`: simplex cancellation identity.
   - `dysonExpansionRatio_le_half`: `0 ≤ z ≤ 1 / 2` and `1 / (1 - z) ≤ 2` on `|t| ≤ T_conv`.
   - `short_time_core_amplification_bound`: `exp(μ' m) * (1 / (1 - z))^m * exp m ≤ exp((μ' + 1 + log 2) m)`.
3. **Short-Time Truncated Filter Core Contraction & Excluded Tail Bound**:
   - `siteCoreWeight_shortTimeTruncatedFilter_le` and `isCoreNormBounded_shortTimeTruncatedFilter`:
     `(1 / 12)` intensive core-norm contraction from decay rate `μ' + 1 + log 2` to `μ'`.
   - `excluded_filter_tail_extensive_bound` and `excluded_filter_tail_at_logarithmic_cutoff`:
     extensive tail bound `(1 / (12 e)) * exp(-2 π T_*) * C * N` and exact `N`-cancellation
     at `T_* = logarithmicFilterCutoff N ε_tail`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## Section 1: Exponentially Small Long-Time Filter Tail (`eq:truncated-filter-tail-bound`) -/

/-- `truncatedFilterTailFactor T_star` is strictly positive for all `T_star`. -/
theorem truncatedFilterTailFactor_pos (T_star : ℝ) :
    0 < truncatedFilterTailFactor T_star := by
  unfold truncatedFilterTailFactor
  positivity

/-- For `T_star ≥ 0`, `truncatedFilterTailFactor T_star ≤ 1 / 12`. -/
theorem truncatedFilterTailFactor_le_one_twelfth {T_star : ℝ} (hT : 0 ≤ T_star) :
    truncatedFilterTailFactor T_star ≤ 1 / 12 := by
  unfold truncatedFilterTailFactor
  have hexp : Real.exp (-2 * Real.pi * T_star) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [Real.pi_pos]
  linarith

/-- `truncatedFilterTailFactor` is antitone in the cutoff `T_star`. -/
theorem truncatedFilterTailFactor_anti {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    truncatedFilterTailFactor T₂ ≤ truncatedFilterTailFactor T₁ := by
  unfold truncatedFilterTailFactor
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

/-- For `T_star > 0`, the geometric tail majorant `truncatedFilterGeometricTailFactor T_star`
is strictly positive. -/
theorem truncatedFilterGeometricTailFactor_pos {T_star : ℝ} (hT : 0 < T_star) :
    0 < truncatedFilterGeometricTailFactor T_star := by
  unfold truncatedFilterGeometricTailFactor
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [Real.pi_pos]
  have hsub : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := sub_pos.mpr hexp_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- At the logarithmic cutoff `T_* = (1 / (2 π)) * log(N / ε_tail)`, the volume factor `N`
cancels identically: `N * truncatedFilterTailFactor T_* = (1 / 12) * ε_tail`. -/
theorem logarithmicFilterCutoff_tail_identity {N ε_tail : ℝ}
    (hN : 0 < N) (hε : 0 < ε_tail) :
    N * truncatedFilterTailFactor (logarithmicFilterCutoff N ε_tail) =
      (1 / 12) * ε_tail := by
  unfold truncatedFilterTailFactor logarithmicFilterCutoff
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have harg :
      -2 * Real.pi * ((1 / (2 * Real.pi)) * Real.log (N / ε_tail)) =
        -Real.log (N / ε_tail) := by
    field_simp [hpi]
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hN hε), inv_div]
  have hNne : N ≠ 0 := hN.ne'
  field_simp [hNne]

/-! ## Section 2: Duhamel Cone Combinatorics & Short-Time Dyson Convergence Window -/

/-- Rising factorial identity `∏ j ∈ range k, (q + j) = k! * choose(q + k - 1, k)` for `q ≥ 1`
(`general_graph_normal_form.tex`, line 649). -/
theorem rising_prod_eq_factorial_mul_choose (q k : ℕ) (hq : 1 ≤ q) :
    ∏ j ∈ Finset.range k, (q + j) = Nat.factorial k * Nat.choose (q + k - 1) k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hsub1 : q + k - 1 + 1 = q + k := by omega
    have hsub2 : q + (k + 1) - 1 = q + k := by omega
    have hchoose := Nat.add_one_mul_choose_eq (q + k - 1) k
    rw [hsub1] at hchoose
    rw [hsub2]
    calc
      Nat.factorial k * Nat.choose (q + k - 1) k * (q + k) =
          Nat.factorial k * ((q + k) * Nat.choose (q + k - 1) k) := by ring
      _ = Nat.factorial k * (Nat.choose (q + k) (k + 1) * (k + 1)) := by rw [hchoose]
      _ = (k + 1) * Nat.factorial k * Nat.choose (q + k) (k + 1) := by ring

/-- Simplex-volume cancellation identity (`general_graph_normal_form.tex`, lines 648–650):
`duhamelStepBound q k Δ γ_ω t normX` equals the product of the rising core-size factors
`(∏ j ∈ range k, (q + j))` and the simplex volume `1 / k!` times `(2 (Δ + 1) γ_ω |t|) ^ k * normX`. -/
theorem duhamelStepBound_eq_simplex_mul_rising_prod
    (q k : ℕ) (Δ γ_ω t normX : ℝ) (hq : 1 ≤ q) :
    duhamelStepBound q k Δ γ_ω t normX =
      ((∏ j ∈ Finset.range k, ((q + j : ℕ) : ℝ)) / (Nat.factorial k : ℝ)) *
        (2 * (Δ + 1) * γ_ω * |t|) ^ k * normX := by
  unfold duhamelStepBound
  have hcomb :
      (∏ j ∈ Finset.range k, ((q + j : ℕ) : ℝ)) =
        (Nat.factorial k : ℝ) * (Nat.choose (q + k - 1) k : ℝ) := by
    have hnat := rising_prod_eq_factorial_mul_choose q k hq
    exact_mod_cast hnat
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  rw [hcomb, mul_div_cancel_left₀ _ hfac_ne]

/-- Positivity of the short-time Dyson convergence horizon `dysonConvergenceRadius Δ γ_ω μ'`. -/
theorem dysonConvergenceRadius_pos {Δ γ_ω : ℝ} (μ' : ℝ)
    (hΔ : 0 ≤ Δ) (hγ : 0 < γ_ω) :
    0 < dysonConvergenceRadius Δ γ_ω μ' := by
  unfold dysonConvergenceRadius
  positivity

/-- In the short-time Dyson window `|t| ≤ dysonConvergenceRadius Δ γ_ω μ'`, the expansion
ratio `z = dysonExpansionRatio Δ γ_ω μ' t` satisfies `0 ≤ z ≤ 1 / 2` and `1 / (1 - z) ≤ 2`
(`general_graph_normal_form.tex`, lines 587–589 and 657). -/
theorem dysonExpansionRatio_le_half {Δ γ_ω μ' t : ℝ}
    (hΔ : 0 ≤ Δ) (hγ : 0 < γ_ω)
    (ht : |t| ≤ dysonConvergenceRadius Δ γ_ω μ') :
    0 ≤ dysonExpansionRatio Δ γ_ω μ' t ∧
    dysonExpansionRatio Δ γ_ω μ' t ≤ 1 / 2 ∧
    1 / (1 - dysonExpansionRatio Δ γ_ω μ' t) ≤ 2 := by
  unfold dysonExpansionRatio dysonConvergenceRadius at *
  set A : ℝ := (Δ + 1) * Real.exp (μ' + 1) * γ_ω
  have hA : 0 < A := by positivity
  have h0 : 0 ≤ 2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t| := by positivity
  have hle : 2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t| ≤ 1 / 2 := by
    have hmul : (2 * A) * |t| ≤ (2 * A) * (1 / (4 * A)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      convert ht using 2
      ring
    have hrhs : (2 * A) * (1 / (4 * A)) = 1 / 2 := by
      have hAne : A ≠ 0 := hA.ne'
      field_simp [hAne]
      ring
    calc
      2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t| = (2 * A) * |t| := by ring
      _ ≤ (2 * A) * (1 / (4 * A)) := hmul
      _ = 1 / 2 := hrhs
  have hinv : 1 / (1 - 2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t|) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨h0, hle, hinv⟩

/-- Short-time core-weight amplification bound (`general_graph_normal_form.tex`, lines 659–662):
for `0 ≤ z ≤ 1 / 2`, any decay parameter `μ'`, and any core size `m : ℕ`,
`exp(μ' m) * ((1 / (1 - z)) ^ m * exp m) ≤ exp((μ' + 1 + log 2) m)`. -/
theorem short_time_core_amplification_bound {z : ℝ} (μ' : ℝ) (m : ℕ)
    (_hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    Real.exp (μ' * (m : ℝ)) * ((1 / (1 - z)) ^ m * Real.exp (m : ℝ)) ≤
      Real.exp ((μ' + 1 + Real.log 2) * (m : ℝ)) := by
  have hinv_nonneg : 0 ≤ 1 / (1 - z) := by
    have hsub : 0 < 1 - z := by linarith
    positivity
  have hinv_le : 1 / (1 - z) ≤ Real.exp (Real.log 2) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpow : (1 / (1 - z)) ^ m ≤ (Real.exp (Real.log 2)) ^ m :=
    pow_le_pow_left₀ hinv_nonneg hinv_le m
  have hexp_pow : (Real.exp (Real.log 2)) ^ m = Real.exp (Real.log 2 * (m : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [hexp_pow] at hpow
  calc
    Real.exp (μ' * (m : ℝ)) * ((1 / (1 - z)) ^ m * Real.exp (m : ℝ))
      ≤ Real.exp (μ' * (m : ℝ)) * (Real.exp (Real.log 2 * (m : ℝ)) * Real.exp (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp (μ' * (m : ℝ) + (Real.log 2 * (m : ℝ) + (m : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ = Real.exp ((μ' + 1 + Real.log 2) * (m : ℝ)) := by
        congr 1
        ring

/-! ## Section 3: Uniform-in-`N` Short-Time Filter Contraction & Excluded Tail Bound -/

/-- Site-wise `(1 / 12)` core-weight contraction of the short-time truncated filter
`\mathcal{B}_{H_{\rm loc}(\omega)}^{\le T_*}` (`general_graph_normal_form.tex`,
Eq. `eq:short-time-filter-core-contraction`). -/
theorem siteCoreWeight_shortTimeTruncatedFilter_le {V CoreIdx : Type*}
    [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w_trunc : CoreIdx → ℝ}
    {z μ' : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (htrunc : ∀ Q : CoreIdx,
      w_trunc Q ≤
        (1 / 12 : ℝ) * (1 / (1 - z)) ^ (coreSupport Q).card *
          Real.exp ((coreSupport Q).card : ℝ) * w Q)
    (v : V) :
    siteCoreWeight coreSupport w_trunc μ' v ≤
      (1 / 12 : ℝ) * siteCoreWeight coreSupport w (μ' + 1 + Real.log 2) v := by
  unfold siteCoreWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q _
  set m : ℕ := (coreSupport Q).card
  have hamp := short_time_core_amplification_bound μ' m hz0 hz
  calc
    Real.exp (μ' * (m : ℝ)) * w_trunc Q
      ≤ Real.exp (μ' * (m : ℝ)) *
          ((1 / 12 : ℝ) * (1 / (1 - z)) ^ m * Real.exp (m : ℝ) * w Q) :=
        mul_le_mul_of_nonneg_left (htrunc Q) (Real.exp_nonneg _)
    _ = (1 / 12 : ℝ) *
          (Real.exp (μ' * (m : ℝ)) * ((1 / (1 - z)) ^ m * Real.exp (m : ℝ))) * w Q := by ring
    _ ≤ (1 / 12 : ℝ) * Real.exp ((μ' + 1 + Real.log 2) * (m : ℝ)) * w Q := by
        apply mul_le_mul_of_nonneg_right _ (hw Q)
        exact mul_le_mul_of_nonneg_left hamp (by norm_num)
    _ = (1 / 12 : ℝ) * (Real.exp ((μ' + 1 + Real.log 2) * (m : ℝ)) * w Q) := by ring

/-- Intensive core-norm `(1 / 12)` contraction of the short-time truncated filter
(`general_graph_normal_form.tex`, Eq. `eq:short-time-filter-core-contraction`):
`IsCoreNormBounded coreSupport w (μ' + 1 + log 2) C → IsCoreNormBounded coreSupport w_trunc μ' ((1 / 12) * C)`. -/
theorem isCoreNormBounded_shortTimeTruncatedFilter {V CoreIdx : Type*}
    [Fintype CoreIdx] [DecidableEq V]
    (coreSupport : CoreIdx → Finset V) {w w_trunc : CoreIdx → ℝ}
    {z μ' C : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (htrunc : ∀ Q : CoreIdx,
      w_trunc Q ≤
        (1 / 12 : ℝ) * (1 / (1 - z)) ^ (coreSupport Q).card *
          Real.exp ((coreSupport Q).card : ℝ) * w Q)
    (hC : IsCoreNormBounded coreSupport w (μ' + 1 + Real.log 2) C) :
    IsCoreNormBounded coreSupport w_trunc μ' ((1 / 12 : ℝ) * C) := by
  intro v
  calc
    siteCoreWeight coreSupport w_trunc μ' v
      ≤ (1 / 12 : ℝ) * siteCoreWeight coreSupport w (μ' + 1 + Real.log 2) v :=
        siteCoreWeight_shortTimeTruncatedFilter_le coreSupport hz0 hz hw htrunc v
    _ ≤ (1 / 12 : ℝ) * C :=
        mul_le_mul_of_nonneg_left (hC v) (by norm_num)

/-- Extensive global bound for the excluded long-time filter tail
(`general_graph_normal_form.tex`, line 599):
combining `truncatedFilterTailFactor T_star` with `extensive_global_sum_of_isCoreNormBounded`
at `μ = 1` bounds `truncatedFilterTailFactor T_star * ∑ Q, w Q` by
`excludedFilterTailExtensiveBound T_star C (Fintype.card V)`. -/
theorem excluded_filter_tail_extensive_bound {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ)
    {T_star C : ℝ}
    (h_nonempty : ∀ Q : CoreIdx, (coreSupport Q).Nonempty)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (hC : IsCoreNormBounded coreSupport w 1 C) :
    truncatedFilterTailFactor T_star * (∑ Q : CoreIdx, w Q) ≤
      excludedFilterTailExtensiveBound T_star C (Fintype.card V) := by
  have hsum := extensive_global_sum_of_isCoreNormBounded coreSupport w h_nonempty
    (by norm_num : (0 : ℝ) ≤ 1) hw hC
  have htail_pos : 0 ≤ truncatedFilterTailFactor T_star :=
    (truncatedFilterTailFactor_pos T_star).le
  have hprod := mul_le_mul_of_nonneg_left hsum htail_pos
  unfold truncatedFilterTailFactor at hprod ⊢
  unfold excludedFilterTailExtensiveBound
  rw [Real.exp_neg] at hprod
  calc
    1 / 12 * Real.exp (-2 * Real.pi * T_star) * ∑ Q : CoreIdx, w Q
      ≤ 1 / 12 * Real.exp (-2 * Real.pi * T_star) *
          ((Real.exp 1)⁻¹ * C * (Fintype.card V : ℝ)) := hprod
    _ = 1 / (12 * Real.exp 1) * Real.exp (-2 * Real.pi * T_star) * C *
          (Fintype.card V : ℝ) := by ring

/-- At the logarithmic cutoff `T_* = logarithmicFilterCutoff (Fintype.card V) ε_tail`,
the excluded long-time filter tail is bounded by `(1 / (12 e)) * C * ε_tail`,
eliminating the system-size factor `N = Fintype.card V` (`general_graph_normal_form.tex`, line 600). -/
theorem excluded_filter_tail_at_logarithmic_cutoff {V CoreIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype CoreIdx]
    (coreSupport : CoreIdx → Finset V) (w : CoreIdx → ℝ)
    {C ε_tail : ℝ}
    (hN : 0 < Fintype.card V) (hε : 0 < ε_tail)
    (h_nonempty : ∀ Q : CoreIdx, (coreSupport Q).Nonempty)
    (hw : ∀ Q : CoreIdx, 0 ≤ w Q)
    (hC : IsCoreNormBounded coreSupport w 1 C) :
    let T_star := logarithmicFilterCutoff (Fintype.card V : ℝ) ε_tail
    excludedFilterTailExtensiveBound T_star C (Fintype.card V) =
      (1 / (12 * Real.exp 1)) * C * ε_tail ∧
    truncatedFilterTailFactor T_star * (∑ Q : CoreIdx, w Q) ≤
      (1 / (12 * Real.exp 1)) * C * ε_tail := by
  dsimp only
  let N : ℝ := (Fintype.card V : ℝ)
  let T_star := logarithmicFilterCutoff N ε_tail
  have hNR : 0 < N := Nat.cast_pos.mpr hN
  have hid := logarithmicFilterCutoff_tail_identity hNR hε
  unfold truncatedFilterTailFactor at hid
  have heq :
      excludedFilterTailExtensiveBound T_star C (Fintype.card V) =
        (1 / (12 * Real.exp 1)) * C * ε_tail := by
    unfold excludedFilterTailExtensiveBound
    calc
      1 / (12 * Real.exp 1) * Real.exp (-2 * Real.pi * T_star) * C * N =
          (1 / Real.exp 1) * C * (N * (1 / 12 * Real.exp (-2 * Real.pi * T_star))) := by ring
      _ = (1 / Real.exp 1) * C * ((1 / 12) * ε_tail) := by rw [hid]
      _ = (1 / (12 * Real.exp 1)) * C * ε_tail := by ring
  have hle := excluded_filter_tail_extensive_bound coreSupport w h_nonempty hw hC (T_star := T_star)
  rw [heq] at hle
  exact ⟨heq, hle⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
