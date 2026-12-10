import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonalMixingCriterion
set_option backward.isDefEq.respectTransparency false
/-!
# Unified phase & coalescence mixing decomposition for convex couplings

This module unifies the off-diagonal phase-mode analysis (`GeneralPhaseStability`,
`GeneralSamePComparison`) and the diagonal pair-survival analysis
(`GeneralCoalescenceMixing`, `GeneralDiagonalMixingCriterion`) across convex
combinations `convexSource S₀ S₁ hker ε hε0 hε1` of couplings sharing the same
one-copy Markov kernel:
1. **Convexity of `phaseDefect` and step-1 `SourcePair.survival`**:
   - `phaseDefect` is affine linear in the coupling:
     `phaseDefect S_ε π_ε z = (1 - ε) * phaseDefect S₀ π z + ε * phaseDefect S₁ π₁ z`.
   - Step-1 pair survival is affine linear in the coupling:
     `SourcePair.survival S_ε 1 x y = (1 - ε) * survival S₀ 1 x y + ε * survival S₁ 1 x y`.
   - Step-1 survival bounds `u₀` and `u₁` combine to yield the multi-step bound
     `SourcePair.survival S_ε t x y ≤ if x = y then 0 else ((1 - ε) * u₀ + ε * u₁) ^ t`.
2. **One-step diagonal mixing of `coalescingSource` & exact `diagonalTarget` trajectory**:
   - `coalescingSource` maps `diagonalTarget` to `sourceTarget` in one step.
   - Any convex combination of a diagonal-preserving coupling `S₀` and a one-step
     diagonal-coalescing coupling `S₁` scales the diagonal deviation
     `diagonalTarget π - sourceTarget π` by `(1 - ε)^m` at step `m`, and has exact
     pair survival `if x = y then 0 else (1 - ε)^t`.
3. **Unified phase + diagonal mixing endpoint & `Fin 3` canonical specializations**:
   - `unified_convexSource_phase_and_diagonal_mixing` simultaneously proves exact
     `(1 - ε)^m` decay for both `phaseProjector π z - sourceTarget π` and
     `diagonalTarget π_ε - sourceTarget π_ε`, together with exact target overlap
     deficit `(1 - ∑ x, π(x)^2) * (1 - ε)^m` and exact squared Frobenius distance
     `(1 - ∑ x, π(x)^2) * (1 - ε)^(2*m)`.
   - Specializations to `swapSource3` perturbed by `coalescingSource` (rate `(1 - ε)^t`)
     and by `independentSource` (rate `(1 - ε / 3)^t`) on `Fin 3`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Convexity of `phaseDefect` and step-1 `SourcePair.survival` -/

@[simp] theorem StationaryLaw.toRight_diagonalTarget {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (π : StationaryLaw S₀) :
    diagonalTarget (π.toRight hker) = diagonalTarget π := rfl

@[simp] theorem StationaryLaw.toConvex_diagonalTarget {S₀ S₁ : CouplingSource Ω}
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) :
    diagonalTarget (π.toConvex hker ε hε0 hε1) = diagonalTarget π := rfl

/-- Exact affine linearity of `phaseDefect` under `convexSource`. -/
theorem phaseDefect_convexSource (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) {z : Ω → ℂ} (hz : UnitPhases z) :
    phaseDefect (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1) z =
      (1 - ε) * phaseDefect S₀ π z + ε * phaseDefect S₁ (π.toRight hker) z := by
  rw [← reshuffled_quadratic_phaseDefect_eq (π.toConvex hker ε hε0 hε1) hz,
    reshuffled_quadratic_phaseDefect_eq (π.toConvex hker ε hε0 hε1) hz]
  simp only [phaseDefect, convexSource, StationaryLaw.toConvex, StationaryLaw.toRight,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Exact affine linearity of step-1 classical pair survival under `convexSource`. -/
theorem survival_one_convexSource (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x y : Ω) :
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) 1 x y =
      (1 - ε) * SourcePair.survival S₀ 1 x y + ε * SourcePair.survival S₁ 1 x y := by
  simp only [survival_one_eq_one_sub_coalescence_mass, convexSource,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Convex combination of step-1 survival bounds: if `S₀` has step-1 off-diagonal survival `≤ u₀`
and `S₁` has step-1 off-diagonal survival `≤ u₁`, then `convexSource` has step-`t` survival
`≤ if x = y then 0 else ((1 - ε) * u₀ + ε * u₁) ^ t`. -/
theorem survival_convexSource_le_pow (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (h₀ : ∀ x y : Ω, x ≠ y → SourcePair.survival S₀ 1 x y ≤ u₀)
    (h₁ : ∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ u₁)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) t x y ≤
      if x = y then 0 else ((1 - ε) * u₀ + ε * u₁) ^ t := by
  apply survival_le_pow_of_step_one_le (convexSource S₀ S₁ hker ε hε0 hε1)
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) hu₀) (mul_nonneg hε0 hu₁)
  · intro a b hab
    rw [survival_one_convexSource]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h₀ a b hab) (sub_nonneg.mpr hε1))
      (mul_le_mul_of_nonneg_left (h₁ a b hab) hε0)

/-! ## 2. One-step diagonal mixing of `coalescingSource` & exact `diagonalTarget` trajectory -/

/-- `coalescingSource` maps `diagonalTarget` to `sourceTarget` in one step. -/
theorem weightedLift_coalescingSource_diagonalTarget
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum)) :
    weightedLift (coalescingSource π hpos hsum) πLaw (diagonalTarget πLaw) =
      sourceTarget πLaw :=
  (diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero
    (coalescingSource π hpos hsum) πLaw 1).mpr
    (survival_coalescingSource_succ π hpos hsum 0)

/-- One-step eigenrelation for `diagonalTarget π - sourceTarget π` under a convex
combination of a diagonal-preserving coupling `S₀` and a one-step diagonal-coalescing
coupling `S₁`. -/
theorem weightedLift_convexSource_diagonalDeviation (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀)
    (h₀ : weightedLift S₀ π (diagonalTarget π) = diagonalTarget π)
    (h₁ : weightedLift S₁ (π.toRight hker) (diagonalTarget (π.toRight hker)) =
      sourceTarget (π.toRight hker)) :
    weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
        (diagonalTarget π - sourceTarget π) =
      ((1 - ε : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) := by
  rw [weightedLift_sub, weightedLift_convexSource]
  have htarget :
      weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
        (sourceTarget π) = sourceTarget π :=
    weightedLift_target (π.toConvex hker ε hε0 hε1)
  have h₁' :
      weightedLift S₁ (π.toRight hker) (diagonalTarget π) = sourceTarget π :=
    h₁
  rw [h₀, h₁', htarget]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Exact `m`-step evolution of `diagonalTarget` under a convex combination of a
diagonal-preserving coupling `S₀` and a one-step diagonal-coalescing coupling `S₁`. -/
theorem iterated_weightedLift_diagonalTarget_eq (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀)
    (h₀ : weightedLift S₀ π (diagonalTarget π) = diagonalTarget π)
    (h₁ : weightedLift S₁ (π.toRight hker) (diagonalTarget (π.toRight hker)) =
      sourceTarget (π.toRight hker))
    (m : ℕ) :
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (diagonalTarget (π.toConvex hker ε hε0 hε1)) =
      sourceTarget π + (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) := by
  induction m with
  | zero =>
    simp [add_sub_cancel]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, weightedLift_add, weightedLift_smul]
    have htarget :
        weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
          (sourceTarget π) = sourceTarget π :=
      weightedLift_target (π.toConvex hker ε hε0 hε1)
    have hdev :
        weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1)
          (diagonalTarget π - sourceTarget π) =
        ((1 - ε : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) :=
      weightedLift_convexSource_diagonalDeviation S₀ S₁ hker ε hε0 hε1 π h₀ h₁
    rw [htarget, hdev, smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- Exact `m`-step diagonal-deviation trajectory for a convex combination of a
zero-coalescence coupling `S₀` (`weightedLift S₀ π (diagonalTarget π) = diagonalTarget π`)
and a one-step diagonal-coalescing coupling `S₁` (`weightedLift S₁ ... (diagonalTarget π) = sourceTarget π`). -/
theorem iterated_weightedLift_diagonalTarget (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀)
    (h₀ : weightedLift S₀ π (diagonalTarget π) = diagonalTarget π)
    (h₁ : weightedLift S₁ (π.toRight hker) (diagonalTarget (π.toRight hker)) =
      sourceTarget (π.toRight hker))
    (m : ℕ) :
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (diagonalTarget (π.toConvex hker ε hε0 hε1)) -
      sourceTarget (π.toConvex hker ε hε0 hε1) =
    (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) := by
  rw [iterated_weightedLift_diagonalTarget_eq S₀ S₁ hker ε hε0 hε1 π h₀ h₁ m,
    StationaryLaw.toConvex_sourceTarget, add_sub_cancel_left]

/-- Exact geometric trajectory of `SourcePair.survival` when one-step off-diagonal
survival is constant (`∀ x y, x ≠ y → SourcePair.survival S 1 x y = u`). -/
theorem survival_eq_pow_of_step_one_eq
    (S : CouplingSource Ω) {u : ℝ}
    (hstep1 : ∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y = u)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival S t x y = if x = y then 0 else u ^ t := by
  induction t generalizing x y with
  | zero =>
    simp [SourcePair.survival]
  | succ t ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [SourcePair.survival_diagonal, if_pos rfl]
    · rw [if_neg hxy, SourcePair.survival]
      have hite (a b : Ω) :
          (if a = b then (0 : ℝ) else u ^ t) =
            SourcePair.survival S 0 a b * u ^ t := by
        dsimp [SourcePair.survival]
        split_ifs <;> ring
      calc
        (∑ a : Ω, ∑ b : Ω, S.coupling a b x y * SourcePair.survival S t a b) =
            ∑ a : Ω, ∑ b : Ω, S.coupling a b x y * (if a = b then 0 else u ^ t) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [ih a b]
        _ = SourcePair.survival S 1 x y * u ^ t := by
          simp only [hite, ← mul_assoc, ← Finset.sum_mul]
          rfl
        _ = u * u ^ t := by rw [hstep1 x y hxy]
        _ = u ^ (t + 1) := (pow_succ' u t).symm

/-- Exact multi-step pair survival of `convexSource S₀ S₁` when `S₀` has zero off-diagonal
coalescence and `S₁` has zero step-1 survival:
`SourcePair.survival (convexSource ...) t x y = if x = y then 0 else (1 - ε) ^ t`. -/
theorem survival_convexSource_eq_pow_of_no_coalescence (S₀ S₁ : CouplingSource Ω)
    (hker : S₀.kernel = S₁.kernel) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hno₀ : ∀ a x y : Ω, x ≠ y → S₀.coupling a a x y = 0)
    (hsurv₁ : ∀ x y : Ω, SourcePair.survival S₁ 1 x y = 0)
    (t : ℕ) (x y : Ω) :
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) t x y =
      if x = y then 0 else (1 - ε) ^ t := by
  apply survival_eq_pow_of_step_one_eq (convexSource S₀ S₁ hker ε hε0 hε1)
  intro a b hab
  rw [survival_one_convexSource, survival_eq_ite_of_no_coalescence hno₀ 1 a b,
    if_neg hab, hsurv₁ a b]
  ring

/-! ## 3. Unified phase + diagonal mixing endpoint & `Fin 3` canonical specializations -/

/-- Exact diagonal-deviation trajectory, target overlap deficit, and squared Frobenius
distance for `convexSource S₀ S₁` when `S₀` has zero off-diagonal coalescence and `S₁`
has zero step-1 pair survival. -/
theorem diagonal_mixing_of_no_coalescence_and_step_one_zero
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (hno₀ : ∀ a x y : Ω, x ≠ y → S₀.coupling a a x y = 0)
    (hsurv₁ : ∀ x y : Ω, SourcePair.survival S₁ 1 x y = 0)
    (m : ℕ) :
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε =
      (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) ∧
    1 - (Matrix.trace (sourceTarget π_ε * ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε))).re =
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ m ∧
    (Matrix.trace
      ((((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε).conjTranspose *
        (((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε))).re =
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ (2 * m) := by
  dsimp only
  refine ⟨iterated_weightedLift_diagonalTarget S₀ S₁ hker ε hε0 hε1 π
      (weightedLift_diagonalTarget_of_no_coalescence π hno₀)
      ((diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero S₁ (π.toRight hker) 1).mpr hsurv₁) m,
    ?_, ?_⟩
  · rw [target_deficit_re_eq_expected_survival]
    simp only [StationaryLaw.toConvex,
      survival_convexSource_eq_pow_of_no_coalescence S₀ S₁ hker ε hε0 hε1 hno₀ hsurv₁]
    calc
      (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then 0 else (1 - ε) ^ m)) =
          (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else 1)) *
            (1 - ε) ^ m := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> ring
      _ = (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ m := by
        rw [sum_prob_mul_prob_ite_ne π.prob π.normalized]
  · rw [frobenius_sq_re_eq_expected_survival_sq]
    simp only [StationaryLaw.toConvex,
      survival_convexSource_eq_pow_of_no_coalescence S₀ S₁ hker ε hε0 hε1 hno₀ hsurv₁]
    calc
      (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else (1 - ε) ^ m) ^ 2) =
          (∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * (if x = y then (0 : ℝ) else 1)) *
            (1 - ε) ^ (2 * m) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        split_ifs
        · ring
        · rw [mul_one, ← pow_mul, mul_comm m 2]
      _ = (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ (2 * m) := by
        rw [sum_prob_mul_prob_ite_ne π.prob π.normalized]

/-- Unified exact trajectory & mixing rate theorem for `convexSource S₀ S₁`:
simultaneously gives exact `(1 - ε)^m` scaling on phase deviations `phaseProjector π z - sourceTarget π`,
exact `(1 - ε)^m` scaling on diagonal deviations `diagonalTarget π - sourceTarget π`,
exact expected survival `(1 - ∑ x, (π.prob x)^2) * (1 - ε)^m`, and exact squared Frobenius
distance `(1 - ∑ x, (π.prob x)^2) * (1 - ε)^(2*m)`. -/
theorem unified_convexSource_phase_and_diagonal_mixing
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (z : Ω → ℂ)
    (hphase₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (hphase₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (hno₀ : ∀ a x y : Ω, x ≠ y → S₀.coupling a a x y = 0)
    (hsurv₁ : ∀ x y : Ω, SourcePair.survival S₁ 1 x y = 0)
    (m : ℕ) :
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    ((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π =
      (((1 - ε) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) ∧
    ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε =
      (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π) ∧
    1 - (Matrix.trace (sourceTarget π_ε * ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε))).re =
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ m ∧
    (Matrix.trace
      ((((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε).conjTranspose *
        (((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε))).re =
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ (2 * m) :=
  ⟨iterated_weightedLift_phaseDeviation S₀ S₁ hker ε hε0 hε1 π z hphase₀ hphase₁ m,
   diagonal_mixing_of_no_coalescence_and_step_one_zero S₀ S₁ hker ε hε0 hε1 π hno₀ hsurv₁ m⟩

/-- Equality of one-copy Markov kernels between `swapSource3` and `coalescingSource`. -/
theorem swapSource3_kernel_eq_coalescing :
    swapSource3.kernel =
      (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized).kernel :=
  rfl

/-- The `ε`-coalescing perturbation of `swapSource3` on `Fin 3`. -/
noncomputable abbrev swapCoalescingConvexSource3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CouplingSource (Fin 3) :=
  convexSource swapSource3
    (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapSource3_kernel_eq_coalescing ε hε0 hε1

/-- Uniform stationary law `π ≡ 1/3` for `swapCoalescingConvexSource3`. -/
noncomputable abbrev swapCoalescingConvexLaw3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StationaryLaw (swapCoalescingConvexSource3 ε hε0 hε1) :=
  swapLaw3.toConvex swapSource3_kernel_eq_coalescing ε hε0 hε1

/-- Exact multi-step pair survival of `swapCoalescingConvexSource3`. -/
theorem survival_swapCoalescingConvexSource3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℕ) (x y : Fin 3) :
    SourcePair.survival (swapCoalescingConvexSource3 ε hε0 hε1) t x y =
      if x = y then 0 else (1 - ε) ^ t :=
  survival_convexSource_eq_pow_of_no_coalescence swapSource3
    (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapSource3_kernel_eq_coalescing ε hε0 hε1 swapSource3_no_coalescence
    (survival_coalescingSource_succ swapLaw3.prob swapLaw3.positive swapLaw3.normalized 0)
    t x y

/-- Exact diagonal trajectory, target overlap deficit `(2/3) * (1 - ε)^m`, and
squared Frobenius distance `(2/3) * (1 - ε)^(2*m)` for `swapCoalescingConvexSource3`. -/
theorem swapCoalescingConvexSource3_diagonal_mixing (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (m : ℕ) :
    ((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
        (swapCoalescingConvexLaw3 ε hε0 hε1))^[m])
          (diagonalTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) -
        sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1) =
      (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget swapLaw3 - sourceTarget swapLaw3) ∧
    1 - (Matrix.trace
        (sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1) *
          ((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
            (swapCoalescingConvexLaw3 ε hε0 hε1))^[m])
              (diagonalTarget (swapCoalescingConvexLaw3 ε hε0 hε1)))).re =
      (2 / 3 : ℝ) * (1 - ε) ^ m ∧
    (Matrix.trace
      ((((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
          (swapCoalescingConvexLaw3 ε hε0 hε1))^[m])
            (diagonalTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)).conjTranspose *
        (((weightedLift (swapCoalescingConvexSource3 ε hε0 hε1)
          (swapCoalescingConvexLaw3 ε hε0 hε1))^[m])
            (diagonalTarget (swapCoalescingConvexLaw3 ε hε0 hε1)) -
          sourceTarget (swapCoalescingConvexLaw3 ε hε0 hε1)))).re =
      (2 / 3 : ℝ) * (1 - ε) ^ (2 * m) := by
  have hdiag := diagonal_mixing_of_no_coalescence_and_step_one_zero swapSource3
    (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapSource3_kernel_eq_coalescing ε hε0 hε1 swapLaw3 swapSource3_no_coalescence
    (survival_coalescingSource_succ swapLaw3.prob swapLaw3.positive swapLaw3.normalized 0)
    m
  have hmass : 1 - ∑ x : Fin 3, (swapLaw3.prob x) ^ 2 = 2 / 3 := by
    norm_num [swapLaw3, Fin.sum_univ_three]
  refine ⟨hdiag.1, ?_, ?_⟩
  · rw [← hmass]
    exact hdiag.2.1
  · rw [← hmass]
    exact hdiag.2.2

/-- Equality of one-copy Markov kernels between `swapSource3` and `independentSource`. -/
theorem swapSource3_kernel_eq_independent :
    swapSource3.kernel =
      (independentSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized).kernel :=
  rfl

/-- The `ε`-independent perturbation of `swapSource3` on `Fin 3`. -/
noncomputable abbrev swapIndependentConvexSource3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CouplingSource (Fin 3) :=
  convexSource swapSource3
    (independentSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapSource3_kernel_eq_independent ε hε0 hε1

/-- Exact multi-step pair survival of `swapIndependentConvexSource3`:
since `swapSource3` has off-diagonal step-1 survival `1` and `independentSource` on `Fin 3`
has off-diagonal step-1 survival `2 / 3`, their convex combination has exact `t`-step
off-diagonal survival `(1 - ε / 3) ^ t`. -/
theorem survival_swapIndependentConvexSource3 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℕ) (x y : Fin 3) :
    SourcePair.survival (swapIndependentConvexSource3 ε hε0 hε1) t x y =
      if x = y then 0 else (1 - ε / 3) ^ t := by
  apply survival_eq_pow_of_step_one_eq (swapIndependentConvexSource3 ε hε0 hε1)
  intro a b hab
  dsimp [swapIndependentConvexSource3]
  rw [survival_one_convexSource, survival_swapSource3 1 a b,
    survival_independentSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized 1 a b,
    if_neg hab, if_neg hab]
  have hsum : (1 - ∑ c : Fin 3, (swapLaw3.prob c) ^ 2) ^ 1 = (2 / 3 : ℝ) := by
    norm_num [swapLaw3, Fin.sum_univ_three]
  rw [hsum]
  ring

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUnifiedMixingDecomposition

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (phaseDefect_convexSource
   survival_one_convexSource
   survival_convexSource_le_pow
   weightedLift_coalescingSource_diagonalTarget
   weightedLift_convexSource_diagonalDeviation
   iterated_weightedLift_diagonalTarget_eq
   iterated_weightedLift_diagonalTarget
   survival_eq_pow_of_step_one_eq
   survival_convexSource_eq_pow_of_no_coalescence
   diagonal_mixing_of_no_coalescence_and_step_one_zero
   unified_convexSource_phase_and_diagonal_mixing
   swapCoalescingConvexSource3
   swapCoalescingConvexLaw3
   survival_swapCoalescingConvexSource3
   swapCoalescingConvexSource3_diagonal_mixing
   swapIndependentConvexSource3
   survival_swapIndependentConvexSource3)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUnifiedMixingDecomposition
