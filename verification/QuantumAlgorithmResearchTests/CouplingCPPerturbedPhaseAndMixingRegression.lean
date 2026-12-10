import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for phase-deviation Frobenius identity, CP of convex couplings, and master perturbed `swapSource3` synthesis

This test module verifies:
1. Full literal type signatures of the phase-deviation Frobenius identities
   (`phaseProjector_self_overlap_re`, `phaseProjector_sourceTarget_overlap`,
   `phaseProjector_sourceTarget_overlap_re`, `phaseDeviation_frobenius_sq_re`,
   `perturbed_phase_iterate_frobenius_sq_re`), CP preservation under convex combinations
   (`completelyPositive_convexSource`, `coalescingSource_completelyPositive`), and the
   master perturbed `swapSource3` synthesis (`swapSource3Perturbed_master_synthesis`).
2. Concrete `Fin 3` evaluations exercising `swapSource3Perturbed_master_synthesis` at
   `ε = 1 / 2` (including arbitrary-density trace-distance bounds and explicit `δ`-threshold
   certification).
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPPerturbedPhaseAndMixing

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
open scoped BigOperators ComplexOrder

/-! ## 1. Phase-deviation Frobenius & perturbed pure-phase decay contracts -/

abbrev PhaseProjectorSelfOverlapReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) {z : Ω → ℂ},
    UnitPhases z →
    (Matrix.trace ((phaseProjector π z).conjTranspose * phaseProjector π z)).re = 1

example : PhaseProjectorSelfOverlapReContract :=
  @phaseProjector_self_overlap_re

abbrev PhaseProjectorSourceTargetOverlapContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (z : Ω → ℂ),
    Matrix.trace ((phaseProjector π z).conjTranspose * sourceTarget π) =
      (Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x) : ℂ)

example : PhaseProjectorSourceTargetOverlapContract :=
  @phaseProjector_sourceTarget_overlap

abbrev PhaseProjectorSourceTargetOverlapReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (z : Ω → ℂ),
    (Matrix.trace ((phaseProjector π z).conjTranspose * sourceTarget π)).re =
      Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)

example : PhaseProjectorSourceTargetOverlapReContract :=
  @phaseProjector_sourceTarget_overlap_re

abbrev PhaseDeviationFrobeniusSqReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) {z : Ω → ℂ},
    UnitPhases z →
    (Matrix.trace ((phaseDeviation π z).conjTranspose * phaseDeviation π z)).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x))

example : PhaseDeviationFrobeniusSqReContract :=
  @phaseDeviation_frobenius_sq_re

abbrev PerturbedPhaseIterateFrobeniusSqReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    {z : Ω → ℂ}, UnitPhases z →
    weightedLift S₀ π (phaseProjector π z) = phaseProjector π z →
    weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π →
    ∀ m : ℕ,
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    (Matrix.trace
      ((((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε).conjTranspose *
        (((weightedLift S_ε π_ε)^[m]) (phaseProjector π z) - sourceTarget π_ε))).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - ε) ^ (2 * m)

example : PerturbedPhaseIterateFrobeniusSqReContract :=
  @perturbed_phase_iterate_frobenius_sq_re

/-! ## 2. Complete positivity & master perturbed `swapSource3` synthesis contracts -/

abbrev CompletelyPositiveConvexSourceContract : Prop :=
  ∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀),
    CompletelyPositive (weightedMap S₀ π) →
    CompletelyPositive (weightedMap S₁ (π.toRight hker)) →
    CompletelyPositive
      (weightedMap (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))

example : CompletelyPositiveConvexSourceContract :=
  @completelyPositive_convexSource

abbrev SwapSource3PerturbedMasterSynthesisContract : Prop :=
  ∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
    let S_ε := swapSource3Perturbed ε hε0 hε1
    let π_ε := swapLaw3Perturbed ε hε0 hε1
    CompletelyPositive (weightedMap S_ε π_ε) ∧
    (phaseLattice swapSource3 0 = ⊤ ∧
      (∀ (m : ℕ) (x y : Fin 3), x ≠ y → SourcePair.survival swapSource3 m x y = 1) ∧
      (∀ m : ℕ,
        ((weightedLift swapSource3 swapLaw3)^[m]) (diagonalTarget swapLaw3) ≠
          sourceTarget swapLaw3)) ∧
    (0 < ε →
      phaseLattice S_ε 0 = ⊤ ∧
      (∀ ρ : Matrix (Fin 3) (Fin 3) ℂ,
        IsPureDensityOperator ρ → weightedLift S_ε π_ε ρ = ρ → ρ = sourceTarget π_ε) ∧
      (∀ (m : ℕ) (x y : Fin 3),
        SourcePair.survival S_ε m x y = if x = y then 0 else (1 - ε) ^ m) ∧
      (∀ m : ℕ,
        ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε =
          (((1 - ε) ^ m : ℝ) : ℂ) • (diagonalTarget swapLaw3 - sourceTarget swapLaw3) ∧
        1 - (Matrix.trace (sourceTarget π_ε * ((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε))).re =
          (2 / 3 : ℝ) * (1 - ε) ^ m ∧
        (Matrix.trace
          ((((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε).conjTranspose *
            (((weightedLift S_ε π_ε)^[m]) (diagonalTarget π_ε) - sourceTarget π_ε))).re =
          (2 / 3 : ℝ) * (1 - ε) ^ (2 * m)) ∧
      (∀ (m : ℕ) (ρ : Operator 3), IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[m]) ρ - sourceTarget π_ε) / 2 ≤
          Real.sqrt (2 * (1 - ε) ^ m)) ∧
      (∀ (m : ℕ) {δ : ℝ}, 0 ≤ δ → (1 - ε) ^ m ≤ δ ^ 2 / 2 →
        ∀ ρ : Operator 3, IsDensityOperator ρ →
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[m]) ρ - sourceTarget π_ε) / 2 ≤ δ))

example : SwapSource3PerturbedMasterSynthesisContract :=
  @swapSource3Perturbed_master_synthesis

/-! ## 3. Concrete `Fin 3` evaluations at `ε = 1 / 2` -/

-- 3a. Complete positivity of `swapSource3Perturbed (1 / 2)`
example :
    CompletelyPositive
      (weightedMap (swapSource3Perturbed (1 / 2) (by norm_num) (by norm_num))
        (swapLaw3Perturbed (1 / 2) (by norm_num) (by norm_num))) :=
  (swapSource3Perturbed_master_synthesis (1 / 2) (by norm_num) (by norm_num)).1

-- 3b. At `ε = 1 / 2` and step `m = 3`, every density operator `ρ` on `Fin 3` is within
-- trace distance `1 / 2` of `sourceTarget` (since `(1 - 1/2)^3 = 1/8 ≤ (1/2)^2 / 2`).
example (ρ : Operator 3) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm
        (((weightedLift (swapSource3Perturbed (1 / 2) (by norm_num) (by norm_num))
            (swapLaw3Perturbed (1 / 2) (by norm_num) (by norm_num)))^[3]) ρ -
          sourceTarget (swapLaw3Perturbed (1 / 2) (by norm_num) (by norm_num))) / 2 ≤
      (1 / 2 : ℝ) := by
  have hmaster := (swapSource3Perturbed_master_synthesis (1 / 2) (by norm_num) (by norm_num)).2.2
    (by norm_num)
  exact hmaster.2.2.2.2.2 3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ρ hρ

-- 3c. Trivial unit-phase `z ≡ 1` has `phaseDeviation_frobenius_sq_re = 0`.
example :
    (Matrix.trace
      ((phaseDeviation swapLaw3 (fun _ => (1 : ℂ))).conjTranspose *
        phaseDeviation swapLaw3 (fun _ => (1 : ℂ)))).re = 0 := by
  have hz : UnitPhases (fun _ : Fin 3 => (1 : ℂ)) := fun _ => by simp
  rw [phaseDeviation_frobenius_sq_re swapLaw3 hz]
  simp only [mul_one, ← Complex.ofReal_sum, swapLaw3.normalized, Complex.ofReal_one,
    Complex.normSq_one, sub_self, mul_zero]

/-! ## 4. Axiom audits -/

#print axioms phaseProjector_conjTranspose
#print axioms sourceTarget_conjTranspose
#print axioms phaseDeviation_conjTranspose
#print axioms phaseProjector_self_overlap
#print axioms phaseProjector_self_overlap_re
#print axioms trace_phaseProjector_mul_sourceTarget
#print axioms phaseProjector_sourceTarget_overlap
#print axioms phaseProjector_sourceTarget_overlap_re
#print axioms phaseDeviation_frobenius_sq
#print axioms phaseDeviation_frobenius_sq_re
#print axioms phaseDeviation_frobenius_sq_re_of_sum_zero
#print axioms perturbed_phase_iterate_frobenius_sq_re
#print axioms perturbed_phase_iterate_frobenius_sq_re_of_sum_zero
#print axioms reshuffled_convexSource
#print axioms reshuffled_convexSource_posSemidef
#print axioms completelyPositive_convexSource
#print axioms coalescingGrandRep
#print axioms coalescingSource_completelyPositive
#print axioms swapCoalescingConvexSource3_completelyPositive
#print axioms swapSource3_pure_vs_density_dichotomy
#print axioms phaseLattice_swapCoalescingConvexSource3_eq_top
#print axioms swapCoalescingConvexSource3_irreducible
#print axioms swapCoalescingConvexSource3_unique_pure_fixed
#print axioms swapCoalescingConvexSource3_density_trace_distance
#print axioms swapCoalescingConvexSource3_density_trace_distance_le_of_pow_le
#print axioms swapSource3Perturbed_master_synthesis

end Tests.CouplingCPPerturbedPhaseAndMixing
