import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUnifiedMixingDecomposition
set_option backward.isDefEq.respectTransparency false
/-!
# Strict regression tests for unified phase & coalescence mixing decomposition

This test module verifies:
1. Full literal type signatures of the convexity theorems (`phaseDefect_convexSource`,
   `survival_one_convexSource`, `survival_convexSource_le_pow`), one-step diagonal
   coalescence (`weightedLift_coalescingSource_diagonalTarget`), exact diagonal-deviation
   trajectories (`iterated_weightedLift_diagonalTarget`,
   `survival_convexSource_eq_pow_of_no_coalescence`), and the unified phase + diagonal
   mixing endpoint (`unified_convexSource_phase_and_diagonal_mixing`).
2. Concrete `Fin 3` evaluations on `swapCoalescingConvexSource3` and
   `swapIndependentConvexSource3`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPUnifiedMixingDecomposition

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUnifiedMixingDecomposition
open scoped BigOperators ComplexOrder

/-! ## 1. Convexity of `phaseDefect` and step-1 `SourcePair.survival` contracts -/

abbrev PhaseDefectConvexSourceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : StationaryLaw S₀) {z : Ω → ℂ}, UnitPhases z →
    phaseDefect (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1) z =
      (1 - ε) * phaseDefect S₀ π z + ε * phaseDefect S₁ (π.toRight hker) z

example : PhaseDefectConvexSourceContract :=
  @phaseDefect_convexSource

abbrev SurvivalOneConvexSourceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Ω),
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) 1 x y =
      (1 - ε) * SourcePair.survival S₀ 1 x y + ε * SourcePair.survival S₁ 1 x y

example : SurvivalOneConvexSourceContract :=
  @survival_one_convexSource

abbrev SurvivalConvexSourceLePowContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u₀ u₁ : ℝ}, 0 ≤ u₀ → 0 ≤ u₁ →
    (∀ x y : Ω, x ≠ y → SourcePair.survival S₀ 1 x y ≤ u₀) →
    (∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ u₁) →
    ∀ (t : ℕ) (x y : Ω),
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) t x y ≤
      if x = y then 0 else ((1 - ε) * u₀ + ε * u₁) ^ t

example : SurvivalConvexSourceLePowContract :=
  @survival_convexSource_le_pow

/-! ## 2. One-step diagonal mixing & exact `diagonalTarget` trajectory contracts -/

abbrev WeightedLiftCoalescingSourceDiagonalTargetContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum)),
    weightedLift (coalescingSource π hpos hsum) πLaw (diagonalTarget πLaw) =
      sourceTarget πLaw

example : WeightedLiftCoalescingSourceDiagonalTargetContract :=
  @weightedLift_coalescingSource_diagonalTarget

abbrev IteratedWeightedLiftDiagonalTargetContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀),
    weightedLift S₀ π (diagonalTarget π) = diagonalTarget π →
    weightedLift S₁ (π.toRight hker) (diagonalTarget (π.toRight hker)) =
      sourceTarget (π.toRight hker) →
    ∀ m : ℕ,
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (diagonalTarget (π.toConvex hker ε hε0 hε1)) -
      sourceTarget (π.toConvex hker ε hε0 hε1) =
    (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget π - sourceTarget π)

example : IteratedWeightedLiftDiagonalTargetContract :=
  @iterated_weightedLift_diagonalTarget

abbrev SurvivalConvexSourceEqPowOfNoCoalescenceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
    (∀ a x y : Ω, x ≠ y → S₀.coupling a a x y = 0) →
    (∀ x y : Ω, SourcePair.survival S₁ 1 x y = 0) →
    ∀ (t : ℕ) (x y : Ω),
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) t x y =
      if x = y then 0 else (1 - ε) ^ t

example : SurvivalConvexSourceEqPowOfNoCoalescenceContract :=
  @survival_convexSource_eq_pow_of_no_coalescence

/-! ## 3. Unified phase + diagonal mixing endpoint contract -/

abbrev UnifiedConvexSourcePhaseAndDiagonalMixingContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (z : Ω → ℂ),
    weightedLift S₀ π (phaseProjector π z) = phaseProjector π z →
    weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π →
    (∀ a x y : Ω, x ≠ y → S₀.coupling a a x y = 0) →
    (∀ x y : Ω, SourcePair.survival S₁ 1 x y = 0) →
    ∀ m : ℕ,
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
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * (1 - ε) ^ (2 * m)

example : UnifiedConvexSourcePhaseAndDiagonalMixingContract :=
  @unified_convexSource_phase_and_diagonal_mixing

/-! ## 4. Concrete `Fin 3` evaluations on `swapCoalescingConvexSource3` & `swapIndependentConvexSource3` -/

-- 4a. At `ε = 1 / 2`, `swapCoalescingConvexSource3` has off-diagonal survival `(1 / 2) ^ t`.
example (t : ℕ) :
    SourcePair.survival
      (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num)) t 0 1 =
        (1 / 2 : ℝ) ^ t := by
  rw [survival_swapCoalescingConvexSource3]
  norm_num

-- 4b. At `ε = 1 / 2`, `swapCoalescingConvexSource3` has target deficit `(2 / 3) * (1 / 2) ^ m`
-- and squared Frobenius distance `(2 / 3) * (1 / 2) ^ (2 * m)`.
example (m : ℕ) :
    1 - (Matrix.trace
        (sourceTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)) *
          ((weightedLift (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num))
            (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)))^[m])
              (diagonalTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))))).re =
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ m ∧
    (Matrix.trace
      ((((weightedLift (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num))
          (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)))^[m])
            (diagonalTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))) -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))).conjTranspose *
        (((weightedLift (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num))
          (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)))^[m])
            (diagonalTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))) -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))))).re =
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
  have h := (swapCoalescingConvexSource3_diagonal_mixing (1 / 2) (by norm_num) (by norm_num) m).2
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [hhalf] using h

-- 4c. At `ε = 1 / 2`, `swapIndependentConvexSource3` has off-diagonal survival `(5 / 6) ^ t`.
example (t : ℕ) :
    SourcePair.survival
      (swapIndependentConvexSource3 (1 / 2) (by norm_num) (by norm_num)) t 0 1 =
        (5 / 6 : ℝ) ^ t := by
  rw [survival_swapIndependentConvexSource3]
  norm_num

/-! ## 5. Axiom audits -/

#print axioms phaseDefect_convexSource
#print axioms survival_one_convexSource
#print axioms survival_convexSource_le_pow
#print axioms weightedLift_coalescingSource_diagonalTarget
#print axioms weightedLift_convexSource_diagonalDeviation
#print axioms iterated_weightedLift_diagonalTarget_eq
#print axioms iterated_weightedLift_diagonalTarget
#print axioms survival_eq_pow_of_step_one_eq
#print axioms survival_convexSource_eq_pow_of_no_coalescence
#print axioms diagonal_mixing_of_no_coalescence_and_step_one_zero
#print axioms unified_convexSource_phase_and_diagonal_mixing
#print axioms survival_swapCoalescingConvexSource3
#print axioms swapCoalescingConvexSource3_diagonal_mixing
#print axioms survival_swapIndependentConvexSource3

end Tests.CouplingCPUnifiedMixingDecomposition
