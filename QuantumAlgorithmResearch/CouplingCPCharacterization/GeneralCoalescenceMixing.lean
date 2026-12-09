import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSamePComparison
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPairSurvival
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSourceMixing
set_option backward.isDefEq.respectTransparency false
/-!
# Coalescence vs. quantum mixing synthesis & exact multi-step survival trajectories

This module connects multi-step classical pair survival `SourcePair.survival S t x y`
to the multi-step evolution of the stationary diagonal density `diagonalTarget π`
under `weightedLift S π`:
1. **Exact entrywise, Frobenius (Hilbert-Schmidt), and target-deficit identities**:
   - `(((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π) x y =
      -(sourceAmplitude π x * sourceAmplitude π y * SourcePair.survival S t x y)`.
   - The squared Frobenius distance `tr((L^t(Diag(π)) - |√π⟩⟨√π|)† (L^t(Diag(π)) - |√π⟩⟨√π|))`
     equals `∑ x, ∑ y, π(x) π(y) survival(t, x, y)^2`.
   - The target overlap deficit `1 - Re tr(|√π⟩⟨√π| L^t(Diag(π)))` equals the
     stationary expected survival `∑ x, ∑ y, π(x) π(y) survival(t, x, y)`, and
     upper-bounds every individual weighted pair survival `π(x) π(y) survival(t, x, y)`.
2. **Zero-coalescence rigidity across all steps `t : ℕ`**:
   - If `x ≠ y → S.coupling a a x y = 0`, then `SourcePair.survival S t x y = if x = y then 0 else 1`
     and `((weightedLift S π)^[t]) (diagonalTarget π) = diagonalTarget π` for all `t : ℕ`.
3. **Exact `t`-step trajectories for the canonical same-`P` trio**:
   - `coalescingSource`: `survival = 0` and `L^{t+1}(Diag(π)) = sourceTarget` for all `t ≥ 0`.
   - `independentSource`: `survival(t, x, y) = (1 - ∑ a, π(a)^2)^t` for `x ≠ y`,
     target deficit `(1 - ∑ a, π(a)^2)^{t+1}`, and exact `t + 1`-step evolution on
     any zero-mean phase-modulated projector `phaseProjector π z`.
   - `swapSource3`: `survival(t, x, y) = if x = y then 0 else 1` and constant
     target deficit `2 / 3` for all `t : ℕ`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Exact entrywise, Frobenius, and target-deficit identities for iterated `diagonalTarget` -/

/-- `diagonalTarget π` coincides definitionally with `SourcePair.diagonal π`. -/
theorem diagonalTarget_eq_sourcePair_diagonal {S : CouplingSource Ω}
    (π : StationaryLaw S) :
    diagonalTarget π = SourcePair.diagonal π :=
  rfl

/-- Exact `(x, y)` entry of `((weightedLift S π)^[t]) (diagonalTarget π)`. -/
theorem weightedLift_iter_diagonalTarget_apply {S : CouplingSource Ω}
    (π : StationaryLaw S) (t : ℕ) (x y : Ω) :
    ((weightedLift S π)^[t]) (diagonalTarget π) x y =
      sourceAmplitude π x * sourceAmplitude π y *
        ((1 - SourcePair.survival S t x y : ℝ) : ℂ) :=
  SourcePair.diagonal_entry π t x y

/-- Exact `(x, y)` entry of the deviation `((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π`. -/
theorem weightedLift_iter_diagonalTarget_sub_sourceTarget_apply {S : CouplingSource Ω}
    (π : StationaryLaw S) (t : ℕ) (x y : Ω) :
    (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π) x y =
      -(sourceAmplitude π x * sourceAmplitude π y *
        (SourcePair.survival S t x y : ℂ)) := by
  rw [Matrix.sub_apply, weightedLift_iter_diagonalTarget_apply, sourceTarget,
    sourceAmplitude_star]
  push_cast
  ring

/-- Squared Frobenius (Hilbert-Schmidt) distance between `((weightedLift S π)^[t]) (diagonalTarget π)`
and `sourceTarget π` in terms of squared pair survival probabilities. -/
theorem weightedLift_iter_diagonalTarget_frobenius_sq {S : CouplingSource Ω}
    (π : StationaryLaw S) (t : ℕ) :
    Matrix.trace
        ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
          (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π)) =
      ∑ x : Ω, ∑ y : Ω,
        (π.prob x : ℂ) * (π.prob y : ℂ) * (SourcePair.survival S t x y : ℂ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, weightedLift_iter_diagonalTarget_sub_sourceTarget_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hstar :
      star (-(sourceAmplitude π x * sourceAmplitude π y * (SourcePair.survival S t x y : ℂ))) =
        -(sourceAmplitude π x * sourceAmplitude π y * (SourcePair.survival S t x y : ℂ)) := by
    simp [sourceAmplitude]
  rw [hstar]
  calc
    -(sourceAmplitude π x * sourceAmplitude π y * (SourcePair.survival S t x y : ℂ)) *
        -(sourceAmplitude π x * sourceAmplitude π y * (SourcePair.survival S t x y : ℂ)) =
      sourceAmplitude π x ^ 2 * sourceAmplitude π y ^ 2 *
        (SourcePair.survival S t x y : ℂ) ^ 2 := by ring
    _ = (π.prob x : ℂ) * (π.prob y : ℂ) * (SourcePair.survival S t x y : ℂ) ^ 2 := by
      rw [sourceAmplitude_sq, sourceAmplitude_sq]

/-- The real target overlap deficit of `((weightedLift S π)^[t]) (diagonalTarget π)`
equals the stationary expected pair survival at step `t`. -/
theorem target_deficit_re_eq_expected_survival {S : CouplingSource Ω}
    (π : StationaryLaw S) (t : ℕ) :
    1 - (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re =
      ∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * SourcePair.survival S t x y := by
  rw [diagonalTarget_eq_sourcePair_diagonal, SourcePair.target_overlap]
  simp

/-- Each stationary-weighted pair survival term is bounded above by the quantum target
overlap deficit of `((weightedLift S π)^[t]) (diagonalTarget π)`. -/
theorem pair_survival_le_target_deficit_re {S : CouplingSource Ω}
    (π : StationaryLaw S) (t : ℕ) (x y : Ω) :
    π.prob x * π.prob y * SourcePair.survival S t x y ≤
      1 - (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re := by
  rw [target_deficit_re_eq_expected_survival]
  have hterm (a b : Ω) : 0 ≤ π.prob a * π.prob b * SourcePair.survival S t a b :=
    mul_nonneg (mul_nonneg (le_of_lt (π.positive a)) (le_of_lt (π.positive b)))
      (SourcePair.survival_bounds S t a b).1
  calc
    π.prob x * π.prob y * SourcePair.survival S t x y ≤
        ∑ b : Ω, π.prob x * π.prob b * SourcePair.survival S t x b :=
      Finset.single_le_sum (fun b _ => hterm x b) (Finset.mem_univ y)
    _ ≤ ∑ a : Ω, ∑ b : Ω, π.prob a * π.prob b * SourcePair.survival S t a b :=
      Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg (fun b _ => hterm a b))
        (Finset.mem_univ x)

/-! ## 2. Zero-coalescence rigidity across all steps `t : ℕ` -/

/-- Under zero off-diagonal coalescence, distinct pairs never coalesce at any step `t : ℕ`. -/
theorem survival_eq_ite_of_no_coalescence {S : CouplingSource Ω}
    (hno : ∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y = if x = y then 0 else 1 := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, if_pos rfl]
    · rw [if_neg hxy, SourcePair.survival]
      have hterm (a b : Ω) :
          S.coupling a b x y * SourcePair.survival S t a b = S.coupling a b x y := by
        rw [ih a b]
        split_ifs with hab
        · subst hab
          rw [hno a x y hxy, zero_mul]
        · exact mul_one _
      simp only [hterm, source_coupling_sum]

/-- Under zero off-diagonal coalescence, `diagonalTarget π` remains fixed for all iterates `t : ℕ`. -/
theorem weightedLift_iter_diagonalTarget_of_no_coalescence {S : CouplingSource Ω}
    (π : StationaryLaw S) (hno : ∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0)
    (t : ℕ) :
    ((weightedLift S π)^[t]) (diagonalTarget π) = diagonalTarget π := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih,
      weightedLift_diagonalTarget_of_no_coalescence π hno]

/-! ## 3. Exact `t`-step survival & mixing trajectories for the canonical trio -/

/-- Aliases matching stationary-law naming conventions. -/
noncomputable abbrev independentStationaryLaw (π : Ω → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) : StationaryLaw (independentSource π hpos hsum) :=
  independentLaw π hpos hsum

noncomputable abbrev swapStationaryLaw3 : StationaryLaw swapSource3 :=
  swapLaw3

/-- For `coalescingSource`, pair survival vanishes at every positive step `t + 1`. -/
theorem survival_coalescingSource_succ (π : Ω → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (coalescingSource π hpos hsum) (t + 1) x y = 0 := by
  rw [SourcePair.survival]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  dsimp [coalescingSource]
  split_ifs with hab
  · subst hab
    rw [SourcePair.survival_diagonal, mul_zero]
  · exact zero_mul _

/-- For `coalescingSource`, `diagonalTarget` is mapped to `sourceTarget` at every positive step `t + 1`. -/
theorem weightedLift_iter_succ_coalescingSource_diagonalTarget
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum)) (t : ℕ) :
    ((weightedLift (coalescingSource π hpos hsum) πLaw)^[t + 1]) (diagonalTarget πLaw) =
      sourceTarget πLaw := by
  ext x y
  rw [weightedLift_iter_diagonalTarget_apply, survival_coalescingSource_succ]
  simp [sourceTarget, sourceAmplitude_star]

/-- Off-diagonal product mass of a probability distribution `π` equals `1 - ∑ a, π(a)^2`. -/
theorem sum_prob_mul_prob_ite_ne (π : Ω → ℝ) (hsum : ∑ x, π x = 1) :
    (∑ a : Ω, ∑ b : Ω, π a * π b * (if a = b then (0 : ℝ) else 1)) =
      1 - ∑ a : Ω, (π a) ^ 2 := by
  have hterm (a b : Ω) :
      π a * π b * (if a = b then (0 : ℝ) else 1) =
        π a * π b - if a = b then (π a) ^ 2 else 0 := by
    split_ifs with hab
    · subst hab; ring
    · ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hprod : (∑ a : Ω, ∑ b : Ω, π a * π b) = 1 := by
    simp only [← Finset.mul_sum, hsum, mul_one]
  rw [hprod]

/-- Exact `t`-step pair survival of `independentSource`: `(1 - ∑ a, π(a)^2)^t` off the diagonal. -/
theorem survival_independentSource (π : Ω → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (independentSource π hpos hsum) t x y =
      if x = y then 0 else (1 - ∑ a : Ω, (π a) ^ 2) ^ t := by
  induction t generalizing x y with
  | zero =>
    simp [SourcePair.survival]
  | succ t ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, if_pos rfl]
    · rw [if_neg hxy, SourcePair.survival]
      have hcoupl (a b : Ω) :
          (independentSource π hpos hsum).coupling a b x y = π a * π b := by
        simp [independentSource, if_neg hxy]
      simp only [hcoupl, ih]
      calc
        (∑ a : Ω, ∑ b : Ω,
            π a * π b * (if a = b then 0 else (1 - ∑ c : Ω, (π c) ^ 2) ^ t)) =
          (∑ a : Ω, ∑ b : Ω, π a * π b * (if a = b then (0 : ℝ) else 1)) *
            (1 - ∑ c : Ω, (π c) ^ 2) ^ t := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> ring
        _ = (1 - ∑ a : Ω, (π a) ^ 2) ^ (t + 1) := by
          rw [sum_prob_mul_prob_ite_ne π hsum, pow_succ']

/-- Exact `t`-step target overlap deficit `(1 - ∑ a, π(a)^2)^{t+1}` of `diagonalTarget`
under `independentSource`. -/
theorem target_deficit_re_independentSource (π : Ω → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) (t : ℕ) :
    1 - (Matrix.trace
        (sourceTarget (independentLaw π hpos hsum) *
          ((weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum))^[t])
            (diagonalTarget (independentLaw π hpos hsum)))).re =
      (1 - ∑ a : Ω, (π a) ^ 2) ^ (t + 1) := by
  rw [target_deficit_re_eq_expected_survival]
  simp only [independentLaw, survival_independentSource]
  calc
    (∑ x : Ω, ∑ y : Ω,
        π x * π y * (if x = y then 0 else (1 - ∑ a : Ω, (π a) ^ 2) ^ t)) =
      (∑ x : Ω, ∑ y : Ω, π x * π y * (if x = y then (0 : ℝ) else 1)) *
        (1 - ∑ a : Ω, (π a) ^ 2) ^ t := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> ring
    _ = (1 - ∑ a : Ω, (π a) ^ 2) ^ (t + 1) := by
      rw [sum_prob_mul_prob_ite_ne π hsum, pow_succ']

/-- Exact `t + 1`-step evolution of any zero-mean unit-phase projector under `independentSource`:
the first step collapses `phaseProjector` to `diagonalTarget`, and subsequent steps evolve
via `SourcePair.survival`. -/
theorem weightedLift_iter_succ_independentSource_phaseProjector_of_sum_zero
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ} (hz : UnitPhases z) (hmean : ∑ a, (π a : ℂ) * z a = 0)
    (t : ℕ) (x y : Ω) :
    (((weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum))^[t + 1])
        (phaseProjector (independentLaw π hpos hsum) z)) x y =
      sourceAmplitude (independentLaw π hpos hsum) x *
        sourceAmplitude (independentLaw π hpos hsum) y *
          (1 - (SourcePair.survival (independentSource π hpos hsum) t x y : ℂ)) := by
  rw [Function.iterate_succ_apply,
    weightedLift_independentSource_phaseProjector_of_sum_zero π hpos hsum hz hmean]
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, diagonalTarget, independentLaw] using
    weightedLift_iter_diagonalTarget_apply (independentLaw π hpos hsum) t x y

/-- For `swapSource3`, pair survival equals `if x = y then 0 else 1` at every step `t : ℕ`. -/
theorem survival_swapSource3 (t : ℕ) (x y : Fin 3) :
    SourcePair.survival swapSource3 t x y = if x = y then 0 else 1 :=
  survival_eq_ite_of_no_coalescence swapSource3_no_coalescence t x y

/-- For `swapSource3`, `diagonalTarget swapLaw3` is fixed at every step `t : ℕ`. -/
theorem weightedLift_iter_swapSource3_diagonalTarget (t : ℕ) :
    ((weightedLift swapSource3 swapLaw3)^[t]) (diagonalTarget swapLaw3) =
      diagonalTarget swapLaw3 :=
  weightedLift_iter_diagonalTarget_of_no_coalescence swapLaw3 swapSource3_no_coalescence t

/-- For `swapSource3`, the target overlap deficit of `diagonalTarget swapLaw3` is
constantly `2 / 3` at every step `t : ℕ`. -/
theorem target_deficit_re_swapSource3 (t : ℕ) :
    1 - (Matrix.trace
        (sourceTarget swapLaw3 *
          ((weightedLift swapSource3 swapLaw3)^[t]) (diagonalTarget swapLaw3))).re =
      2 / 3 := by
  rw [target_deficit_re_eq_expected_survival]
  simp only [survival_swapSource3]
  rw [sum_prob_mul_prob_ite_ne swapLaw3.prob swapLaw3.normalized]
  norm_num [swapLaw3, Fin.sum_univ_three]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCoalescenceMixing

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (diagonalTarget_eq_sourcePair_diagonal
   weightedLift_iter_diagonalTarget_apply
   weightedLift_iter_diagonalTarget_sub_sourceTarget_apply
   weightedLift_iter_diagonalTarget_frobenius_sq
   target_deficit_re_eq_expected_survival
   pair_survival_le_target_deficit_re
   survival_eq_ite_of_no_coalescence
   weightedLift_iter_diagonalTarget_of_no_coalescence
   independentStationaryLaw
   swapStationaryLaw3
   survival_coalescingSource_succ
   weightedLift_iter_succ_coalescingSource_diagonalTarget
   sum_prob_mul_prob_ite_ne
   survival_independentSource
   target_deficit_re_independentSource
   weightedLift_iter_succ_independentSource_phaseProjector_of_sum_zero
   survival_swapSource3
   weightedLift_iter_swapSource3_diagonalTarget
   target_deficit_re_swapSource3)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCoalescenceMixing
