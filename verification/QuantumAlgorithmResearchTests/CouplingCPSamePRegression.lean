import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSamePComparison
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for same-`P` coupling comparison and `PURE ≠ DENSITY` separation

This test module verifies:
1. Full literal type signatures of the reshuffled/Choi quadratic-form identities,
   the diagonal-absorbing independent coupling `independentSource`, the diagonal
   density fixed-point theorem under zero off-diagonal coalescence, and the
   3-state `PURE ≠ DENSITY` separation witness `swapSource3`.
2. Concrete `Fin 3` evaluations for `independentSource` and `swapSource3`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPSameP

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSamePComparison
open scoped BigOperators ComplexOrder

/-! ## 1. Reshuffled & Choi quadratic-form type contracts -/

abbrev ReshuffledQuadraticContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (z : Ω → ℂ),
    star (phasePairVec π z) ⬝ᵥ (reshuffled S *ᵥ phasePairVec π z) =
      Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))

example : ReshuffledQuadraticContract :=
  fun π z => reshuffled_quadratic_eq_trace_weightedLift π z

abbrev WeightedReshuffledQuadraticContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (z : Ω → ℂ),
    star (symmPhasePairVec π z) ⬝ᵥ (weightedReshuffled S π *ᵥ symmPhasePairVec π z) =
      Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))

example : WeightedReshuffledQuadraticContract :=
  fun π z => weightedReshuffled_quadratic_eq_trace_weightedLift π z

abbrev ReshuffledPhaseDefectContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) {z : Ω → ℂ},
    UnitPhases z →
    1 - (star (phasePairVec π z) ⬝ᵥ (reshuffled S *ᵥ phasePairVec π z)).re =
      phaseDefect S π z

example : ReshuffledPhaseDefectContract :=
  @reshuffled_quadratic_phaseDefect_eq

abbrev WeightedReshuffledPhaseDefectContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) {z : Ω → ℂ},
    UnitPhases z →
    1 - (star (symmPhasePairVec π z) ⬝ᵥ (weightedReshuffled S π *ᵥ symmPhasePairVec π z)).re =
      phaseDefect S π z

example : WeightedReshuffledPhaseDefectContract :=
  @weightedReshuffled_quadratic_phaseDefect_eq

/-! ## 2. Diagonal-absorbing independent coupling contracts -/

abbrev IndependentSourcePhaseLatticeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (x₀ : Ω),
    phaseLattice (independentSource π hpos hsum) x₀ = ⊤

example : IndependentSourcePhaseLatticeContract :=
  fun π hpos hsum x₀ => phaseLattice_independentSource_eq_top π hpos hsum x₀

abbrev IndependentSourceZeroMeanLiftContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ}, UnitPhases z → (∑ a, (π a : ℂ) * z a = 0) →
    weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum)
        (phaseProjector (independentLaw π hpos hsum) z) =
      Matrix.diagonal (fun x => (π x : ℂ))

example : IndependentSourceZeroMeanLiftContract :=
  @weightedLift_independentSource_phaseProjector_of_sum_zero

abbrev IndependentSourceTraceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ}, UnitPhases z → (∑ a, (π a : ℂ) * z a = 0) →
    Matrix.trace
        (phaseProjector (independentLaw π hpos hsum) z *
          weightedLift (independentSource π hpos hsum) (independentLaw π hpos hsum)
            (phaseProjector (independentLaw π hpos hsum) z)) =
      ∑ x, (π x : ℂ) ^ 2

example : IndependentSourceTraceContract :=
  @trace_phaseProjector_mul_weightedLift_independentSource_of_sum_zero

abbrev IndependentSourcePhaseDefectContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ}, UnitPhases z → (∑ a, (π a : ℂ) * z a = 0) →
    phaseDefect (independentSource π hpos hsum) (independentLaw π hpos hsum) z =
      1 - ∑ x, (π x) ^ 2

example : IndependentSourcePhaseDefectContract :=
  @phaseDefect_independentSource_of_sum_zero

/-! ## 3. Zero-coalescence diagonal fixed point & `swapSource3` separation contracts -/

abbrev DiagonalTargetNoCoalescenceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S),
    (∀ a x y, x ≠ y → S.coupling a a x y = 0) →
    weightedLift S π (diagonalTarget π) = diagonalTarget π

example : DiagonalTargetNoCoalescenceContract :=
  fun π hno => weightedLift_diagonalTarget_of_no_coalescence π hno

abbrev SwapSource3SeparationContract : Prop :=
  CompletelyPositive (weightedChannel swapSource3 swapLaw3) ∧
    (∀ ρ : Matrix (Fin 3) (Fin 3) ℂ,
      IsPureDensityOperator ρ → weightedLift swapSource3 swapLaw3 ρ = ρ →
        ρ = sourceTarget swapLaw3) ∧
    IsDensityOperator (diagonalTarget swapLaw3) ∧
    weightedLift swapSource3 swapLaw3 (diagonalTarget swapLaw3) = diagonalTarget swapLaw3 ∧
    diagonalTarget swapLaw3 ≠ sourceTarget swapLaw3

example : SwapSource3SeparationContract :=
  swapSource3_pure_ne_density_fixed

/-! ## 4. Concrete `Fin 3` evaluations for `independentSource` and `swapSource3` -/

noncomputable def unif3 : Fin 3 → ℝ := fun _ => 1 / 3

theorem unif3_pos : ∀ x : Fin 3, 0 < unif3 x :=
  fun _ => by norm_num [unif3]

theorem unif3_sum : (∑ x : Fin 3, unif3 x) = 1 := by
  norm_num [unif3, Fin.sum_univ_three]

example : phaseLattice (independentSource unif3 unif3_pos unif3_sum) 0 = ⊤ :=
  phaseLattice_independentSource_eq_top unif3 unif3_pos unif3_sum 0

example : phaseLattice swapSource3 0 = ⊤ :=
  phaseLattice_swapSource3_eq_top

example : CompletelyPositive (weightedChannel swapSource3 swapLaw3) :=
  swapSource3_completelyPositive

example : weightedLift swapSource3 swapLaw3 (diagonalTarget swapLaw3) =
    diagonalTarget swapLaw3 :=
  weightedLift_diagonalTarget_of_no_coalescence swapLaw3 swapSource3_no_coalescence

example : diagonalTarget swapLaw3 ≠ sourceTarget swapLaw3 :=
  diagonalTarget_ne_sourceTarget swapLaw3 (x := (0 : Fin 3)) (y := (1 : Fin 3)) (by decide)

/-! ## 5. Axiom audits -/

#print axioms weightedReshuffled_eq_diagonal_conj
#print axioms weightedReshuffled_eq_choiMatrix
#print axioms reshuffled_quadratic_eq_trace_weightedLift
#print axioms weightedReshuffled_quadratic_eq_reshuffled_quadratic
#print axioms weightedReshuffled_quadratic_eq_trace_weightedLift
#print axioms reshuffled_quadratic_phaseDefect_eq
#print axioms weightedReshuffled_quadratic_phaseDefect_eq
#print axioms phaseLattice_independentSource_eq_top
#print axioms weightedLift_independentSource_phaseProjector_of_sum_zero
#print axioms trace_phaseProjector_mul_weightedLift_independentSource_of_sum_zero
#print axioms phaseDefect_independentSource_of_sum_zero
#print axioms diagonalTarget_density
#print axioms diagonalTarget_ne_sourceTarget
#print axioms weightedLift_diagonalTarget_of_no_coalescence
#print axioms weightedReshuffled_swapSource3_eq_sum_vecMulVec
#print axioms phaseLattice_swapSource3_eq_top
#print axioms swapSource3_completelyPositive
#print axioms swapSource3_unique_pure_fixed
#print axioms swapSource3_pure_ne_density_fixed

end Tests.CouplingCPSameP
