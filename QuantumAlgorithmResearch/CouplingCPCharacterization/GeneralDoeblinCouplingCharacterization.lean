import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Semigroup submultiplicativity of pair survival, multi-step Doeblin geometric decay, and general convex-perturbation Doeblin closure

This module generalizes the one-step Doeblin and quantitative step-complexity theory
from `GeneralDiagonalMixingCriterion` and `GeneralQuantitativeStepComplexity` to
arbitrary multi-step (`r`-step) Doeblin couplings and general convex perturbations:
1. **Semigroup submultiplicativity & time-antitonicity of `SourcePair.survival`**:
   - If `∀ a ≠ b, SourcePair.survival S t a b ≤ B` (`0 ≤ B`), then
     `SourcePair.survival S (s + t) x y ≤ SourcePair.survival S s x y * B`.
   - In particular (`B = 1`), `SourcePair.survival S` is antitone in time:
     `t₁ ≤ t₂ → SourcePair.survival S t₂ x y ≤ SourcePair.survival S t₁ x y`.
   - Consequently, once `SourcePair.survival S t₁ x y = 0` or
     `((weightedLift S π)^[t₁]) (diagonalTarget π) = sourceTarget π` at step `t₁`,
     it remains so for all `t₂ ≥ t₁`.
2. **Multi-step (`r`-step) Doeblin geometric decay across all times `t : ℕ`**:
   - If `∀ x ≠ y, SourcePair.survival S r x y ≤ u` (`0 ≤ u`), then
     `SourcePair.survival S (q * r) x y ≤ if x = y then 0 else u ^ q` for all `q : ℕ`,
     and by time-antitonicity,
     `SourcePair.survival S t x y ≤ if x = y then 0 else u ^ (t / r)` for all `t : ℕ`.
3. **Multi-step quantitative mixing schedule (`multiStepQuantitativeMixingSteps`)**:
   - Defines `multiStepQuantitativeMixingSteps r N_ε B_c K := quantitativeMixingSteps N_ε B_c K * r`.
   - Under an `r`-step Doeblin bound `1 - γ` (`1 ≤ N_ε * γ`) and stationary domination
     `C_dom ≤ 2 ^ B_c`, `t := multiStepQuantitativeMixingSteps r N_ε B_c K` steps
     drive every initial density operator `A` within half trace distance `(1 / 2)^K`
     of `sourceTarget π`, and within `(1 / 2)^K` total physical trace distance at
     `K + 1` when per-step physical error satisfies `t * δ_step ≤ (1 / 2)^(K + 1)`.
4. **General convex-perturbation Doeblin closure**:
   - If `S₁` satisfies a 1-step Doeblin bound `1 - γ`, then for ANY same-kernel coupling
     `S₀`, `convexSource S₀ S₁ hker ε hε0 hε1` satisfies the 1-step Doeblin bound
     `1 - ε * γ`, preserves complete positivity when `S₀` and `S₁` are CP, and mixes
     every initial density `A` to precision `(1 / 2)^K` in `quantitativeMixingSteps N_ε B_c K`
     steps whenever `1 ≤ N_ε * (ε * γ)`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Semigroup submultiplicativity & time-antitonicity of `SourcePair.survival` -/

/-- Semigroup submultiplicativity of `SourcePair.survival`: if `t`-step off-diagonal
survival is bounded above by `B ≥ 0`, then `(s + t)`-step survival is bounded above
by `SourcePair.survival S s x y * B`. -/
theorem survival_add_le_mul_of_le (S : CouplingSource Ω) {t : ℕ} {B : ℝ}
    (_hB : 0 ≤ B) (ht : ∀ a b : Ω, a ≠ b → SourcePair.survival S t a b ≤ B)
    (s : ℕ) (x y : Ω) :
    SourcePair.survival S (s + t) x y ≤ SourcePair.survival S s x y * B := by
  induction s generalizing x y with
  | zero =>
    rw [Nat.zero_add]
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, SourcePair.survival_diagonal, zero_mul]
    · have h0 : SourcePair.survival S 0 x y = 1 := by
        simp [SourcePair.survival, hxy]
      rw [h0, one_mul]
      exact ht x y hxy
  | succ s ih =>
    rw [Nat.succ_add, SourcePair.survival, SourcePair.survival, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih a b) (S.nonneg a b x y)

/-- `SourcePair.survival` decreases across additive time steps `s + t`. -/
theorem survival_add_le (S : CouplingSource Ω) (s t : ℕ) (x y : Ω) :
    SourcePair.survival S (s + t) x y ≤ SourcePair.survival S s x y := by
  simpa only [mul_one] using
    survival_add_le_mul_of_le S (by norm_num : (0 : ℝ) ≤ 1)
      (fun a b _ => (SourcePair.survival_bounds S t a b).2) s x y

/-- `SourcePair.survival` is antitone in the step index `t`. -/
theorem survival_le_of_le (S : CouplingSource Ω) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x y : Ω) :
    SourcePair.survival S t₂ x y ≤ SourcePair.survival S t₁ x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact survival_add_le S t₁ d x y

/-- Once pair survival vanishes at step `t₁`, it vanishes at every step `t₂ ≥ t₁`. -/
theorem survival_eq_zero_of_le (S : CouplingSource Ω) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    {x y : Ω} (hzero : SourcePair.survival S t₁ x y = 0) :
    SourcePair.survival S t₂ x y = 0 :=
  le_antisymm
    ((survival_le_of_le S h x y).trans (le_of_eq hzero))
    (SourcePair.survival_bounds S t₂ x y).1

/-- Once `((weightedLift S π)^[t₁]) (diagonalTarget π) = sourceTarget π` at step `t₁`,
the equality persists for all `t₂ ≥ t₁`. -/
theorem diagonalTarget_iter_eq_sourceTarget_of_le
    (S : CouplingSource Ω) (π : StationaryLaw S) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (heq : ((weightedLift S π)^[t₁]) (diagonalTarget π) = sourceTarget π) :
    ((weightedLift S π)^[t₂]) (diagonalTarget π) = sourceTarget π := by
  rw [diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero] at heq ⊢
  intro x y
  exact survival_eq_zero_of_le S h (heq x y)

/-! ## 2. Multi-step (`r`-step) Doeblin geometric decay across all times `t : ℕ` -/

/-- Geometric decay along multiples `q * r` under an `r`-step off-diagonal survival
bound `u ≥ 0`. -/
theorem survival_mul_le_pow_of_step_r_le (S : CouplingSource Ω) {r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hstep_r : ∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u)
    (q : ℕ) (x y : Ω) :
    SourcePair.survival S (q * r) x y ≤ if x = y then 0 else u ^ q := by
  induction q with
  | zero =>
    simp [SourcePair.survival]
  | succ q ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, if_pos rfl]
    · rw [if_neg hxy, Nat.succ_mul]
      have hih : SourcePair.survival S (q * r) x y ≤ u ^ q := by
        simpa only [if_neg hxy] using ih
      calc
        SourcePair.survival S (q * r + r) x y ≤
            SourcePair.survival S (q * r) x y * u :=
          survival_add_le_mul_of_le S hu hstep_r (q * r) x y
        _ ≤ u ^ q * u := mul_le_mul_of_nonneg_right hih hu
        _ = u ^ (q + 1) := (pow_succ u q).symm

/-- Uniform bound `SourcePair.survival S (q * r) x y ≤ u ^ q` across all pairs `(x, y)`. -/
theorem survival_mul_le_pow_uniform_of_step_r_le (S : CouplingSource Ω) {r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hstep_r : ∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u)
    (q : ℕ) (x y : Ω) :
    SourcePair.survival S (q * r) x y ≤ u ^ q := by
  refine (survival_mul_le_pow_of_step_r_le S hu hstep_r q x y).trans ?_
  split_ifs
  · exact pow_nonneg hu q
  · exact le_refl _

/-- Multi-step Doeblin geometric decay at arbitrary times `t : ℕ`:
`SourcePair.survival S t x y ≤ if x = y then 0 else u ^ (t / r)`. -/
theorem survival_le_pow_div_of_step_r_le (S : CouplingSource Ω) {r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hstep_r : ∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y ≤ if x = y then 0 else u ^ (t / r) :=
  (survival_le_of_le S (Nat.div_mul_le_self t r) x y).trans
    (survival_mul_le_pow_of_step_r_le S hu hstep_r (t / r) x y)

/-- Uniform bound `SourcePair.survival S t x y ≤ u ^ (t / r)` at arbitrary times `t : ℕ`. -/
theorem survival_le_pow_div_uniform_of_step_r_le (S : CouplingSource Ω) {r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hstep_r : ∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y ≤ u ^ (t / r) := by
  refine (survival_le_pow_div_of_step_r_le S hu hstep_r t x y).trans ?_
  split_ifs
  · exact pow_nonneg hu (t / r)
  · exact le_refl _

/-! ## 3. Multi-step quantitative mixing schedule (`multiStepQuantitativeMixingSteps`) -/

/-- Explicit integer step schedule `quantitativeMixingSteps N_ε B_c K * r` for a
coupling with `r`-step off-diagonal survival `≤ 1 - γ`. -/
def multiStepQuantitativeMixingSteps (r N_ε B_c K : ℕ) : ℕ :=
  quantitativeMixingSteps N_ε B_c K * r

/-- At `t := multiStepQuantitativeMixingSteps r N_ε B_c K`, pair survival is at most
`(1 / 2)^(B_c + 2 * K)` whenever `1 ≤ N_ε * γ`. -/
theorem survival_at_multiStepQuantitativeMixingSteps_le (S : CouplingSource Ω)
    {r : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ)
    {N_ε : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ) (B_c K : ℕ) (x y : Ω) :
    SourcePair.survival S (multiStepQuantitativeMixingSteps r N_ε B_c K) x y ≤
      (1 / 2 : ℝ) ^ (B_c + 2 * K) := by
  refine (survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r
    (quantitativeMixingSteps N_ε B_c K) x y).trans ?_
  exact one_sub_pow_quantitativeMixingSteps_le hγ0 hγ1 hN B_c K

/-- Arbitrary-density trace-distance convergence under an `r`-step Doeblin bound:
at `t := multiStepQuantitativeMixingSteps r N_ε B_c K`, every density operator `A`
is within half trace distance `(1 / 2)^K` of `sourceTarget π` (and within
`(1 / 2)^(K + 1)` at `multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)`). -/
theorem density_trace_distance_at_multiStepQuantitativeMixingSteps {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    {r : ℕ} {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  refine ⟨?_, ?_⟩
  · have hunif := SourceMixing.density_trace_distance_uniform π hCP
      (multiStepQuantitativeMixingSteps r N_ε B_c K) A hA htr C_dom hC0 hmass
      ((1 - γ) ^ (quantitativeMixingSteps N_ε B_c K))
      (survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r
        (quantitativeMixingSteps N_ε B_c K))
    exact hunif.trans (sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB K)
  · have hunif := SourceMixing.density_trace_distance_uniform π hCP
      (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)) A hA htr C_dom hC0 hmass
      ((1 - γ) ^ (quantitativeMixingSteps N_ε B_c (K + 1)))
      (survival_mul_le_pow_uniform_of_step_r_le S (sub_nonneg.mpr hγ1) hstep_r
        (quantitativeMixingSteps N_ε B_c (K + 1)))
    exact hunif.trans (sqrt_mul_pow_quantitativeMixingSteps_le hγ0 hγ1 hN hC0 hCB (K + 1))

/-- End-to-end `(1 / 2)^K` total physical precision under an `r`-step Doeblin bound
at `t := multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)`. -/
theorem physical_channel_total_precision_at_multiStepQuantitativeMixingSteps {n D : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    {r : ℕ} {γ C_dom δ_step : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Φ_phys_t : Operator D)
    (hphys :
      Matrix.traceNorm
          (Φ_phys_t -
            Enc (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A)) / 2 ≤
        (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) * δ_step)
    (hδ :
      (multiStepQuantitativeMixingSteps r N_ε B_c (K + 1) : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ (K + 1)) :
    Matrix.traceNorm (Φ_phys_t - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  have hsplit := iterated_channel_traceNorm_error_le Enc hEnc Φ_phys_t
    (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A)
    (sourceTarget π)
  have hideal := (density_trace_distance_at_multiStepQuantitativeMixingSteps S π hCP
    hγ0 hγ1 hstep_r hN hC0 hCB hmass K A hA htr).2
  have hhalf : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]
    ring
  linarith

/-! ## 4. General convex-perturbation Doeblin closure -/

/-- If `S₁` satisfies a 1-step Doeblin bound `SourcePair.survival S₁ 1 x y ≤ 1 - γ`
for `x ≠ y`, then for ANY coupling `S₀` with the same one-copy kernel,
`convexSource S₀ S₁ hker ε hε0 hε1` satisfies the 1-step Doeblin bound `1 - ε * γ`. -/
theorem convexSource_doeblin_one_step_le (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {γ : ℝ} (hstep₁ : ∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) 1 x y ≤ 1 - ε * γ := by
  rw [survival_one_convexSource]
  have h0 : SourcePair.survival S₀ 1 x y ≤ 1 :=
    (SourcePair.survival_bounds S₀ 1 x y).2
  have h1 : SourcePair.survival S₁ 1 x y ≤ 1 - γ := hstep₁ x y hxy
  have hmul0 : (1 - ε) * SourcePair.survival S₀ 1 x y ≤ (1 - ε) * 1 :=
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hε1)
  have hmul1 : ε * SourcePair.survival S₁ 1 x y ≤ ε * (1 - γ) :=
    mul_le_mul_of_nonneg_left h1 hε0
  linarith

/-- General convex-perturbation Doeblin closure and quantitative step complexity:
perturbing any CP coupling `S₀` by an `ε`-fraction of a 1-step Doeblin CP coupling `S₁`
(`survival S₁ 1 x y ≤ 1 - γ`) yields a CP coupling with 1-step survival `≤ 1 - ε * γ`
that drives every initial density `A` to within `(1 / 2)^K` of `sourceTarget` in
`quantitativeMixingSteps N_ε B_c K` steps whenever `1 ≤ N_ε * (ε * γ)`. -/
theorem convexSource_doeblin_quantitative_step_complexity {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n)) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hCP₁ : CompletelyPositive (weightedMap S₁ (π.toRight hker)))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep₁ : ∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (ε * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    CompletelyPositive (weightedMap S_ε π_ε) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_ε π_ε)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π_ε) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_ε π_ε)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π_ε) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hCP := completelyPositive_convexSource S₀ S₁ hker ε hε0 hε1 π hCP₀ hCP₁
  have hstep := convexSource_doeblin_one_step_le S₀ S₁ hker ε hε0 hε1 hstep₁
  have hεγ0 : 0 ≤ ε * γ := mul_nonneg hε0 hγ0
  have hεγ1 : ε * γ ≤ 1 := by nlinarith
  refine ⟨hCP, hstep, fun K A hA htr =>
    density_trace_distance_at_quantitativeMixingSteps
      (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
      hCP hεγ0 hεγ1 hstep hN hC0 hCB hmass K A hA htr⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (survival_add_le_mul_of_le
   survival_add_le
   survival_le_of_le
   survival_eq_zero_of_le
   diagonalTarget_iter_eq_sourceTarget_of_le
   survival_mul_le_pow_of_step_r_le
   survival_mul_le_pow_uniform_of_step_r_le
   survival_le_pow_div_of_step_r_le
   survival_le_pow_div_uniform_of_step_r_le
   multiStepQuantitativeMixingSteps
   survival_at_multiStepQuantitativeMixingSteps_le
   density_trace_distance_at_multiStepQuantitativeMixingSteps
   physical_channel_total_precision_at_multiStepQuantitativeMixingSteps
   convexSource_doeblin_one_step_le
   convexSource_doeblin_quantitative_step_complexity)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
