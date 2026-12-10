import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import QuantumAlgorithmResearch.DenseHistory.ClockThresholdBudget
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Whole-output consumers retain the external control, every old physical
wire and the restored new scratch. The mixed word exercises a signed rotation
between noncommuting constants, and inversion is the literal paid word inverse.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryWholeControlRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open FiniteKnownControlWord FiniteKnownControlReference
open scoped Matrix.Norms.L2Operator

def mixedWord : List (Instruction 1) :=
  [.t 0, .h 0, .rotate 0 ((-3/5 : ℚ), (-4/5 : ℚ)), .tadj 0]

private theorem mixed_legal : reflectionLegal (mixedWord.map interpret) := by
  intro g hg
  simp only [mixedWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact tGate_mem_unitary
  · exact hadamard_unitary
  · exact TaylorTreeRotation.realRotation_unitary _ (by norm_num)
  · exact tGateAdj_mem_unitary

-- The reference is control of the complete chronological old program.
example (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2)) :
    ‖toEuclidean_fromVec
      (matrix (controlWord mixedWord b) *ᵥ (cleanFrame 1 *ᵥ ψ) -
        cleanFrame 1 *ᵥ (controlLift 1 (matrix mixedWord) *ᵥ ψ))‖ ≤
      (4 / (2 : ℝ)^b) * ‖toEuclidean_fromVec ψ‖ := by
  simpa only [FiniteKnownControlWhole.rotationCount, mixedWord, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, FiniteKnownControlWhole.rotationFlag,
    Nat.add_zero, Nat.zero_add, Nat.cast_one, mul_one] using
    FiniteKnownControlWhole.controlWord_output_error mixedWord b mixed_legal ψ

-- Invert the emitted controller itself, retaining its original rounding.
example (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2)) :
    ‖toEuclidean_fromVec
      (matrix (wordAdjoint (controlWord mixedWord b)) *ᵥ (cleanFrame 1 *ᵥ ψ) -
        cleanFrame 1 *ᵥ (controlLift 1 ((matrix mixedWord)ᴴ) *ᵥ ψ))‖ ≤
      (4 / (2 : ℝ)^b) * ‖toEuclidean_fromVec ψ‖ := by
  simpa only [FiniteKnownControlWhole.rotationCount, mixedWord, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, FiniteKnownControlWhole.rotationFlag,
    Nat.add_zero, Nat.zero_add, Nat.cast_one, mul_one] using
    FiniteKnownControlWhole.controlWord_inverse_output_error mixedWord b mixed_legal ψ

-- Empty old registers require no fabricated address or physical gate.
example (b : ℕ) : matrix (controlWord ([] : List (Instruction 0)) b) =
    (1 : Matrix (Reg 2) (Reg 2) ℂ) := by
  simp only [controlWord_nil, matrix, List.map_nil, reflectionProgramMatrix]

-- Same-line CNOT is explicitly outside the semantic contract.
example (b : ℕ) : stepWord b (.cnot (0 : Fin 1) 0) = [] :=
  FiniteKnownControlCanonicalDiscrete.aliased_cnot_fallback 0 b

-- The threshold selector is independent of the raw clock width, and its
-- bound includes the clipping endpoint's factor two even at width zero.
example (q m d : ℕ) (hd : Odd d) (g T S ε : ℚ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hS : 0 ≤ S) (hε : 0 < ε)
    (FD : Reg q → ℝ) (FP FQ : Reg q × Reg q → ℝ)
    (hD : ∀ j, ‖FD j‖ ≤ 1) (hP : ∀ j, ‖FP j‖ ≤ 1) (hQ : ∀ j, ‖FQ j‖ ≤ 1) :
    ‖FilteredEvolution.Clock.thresholdIdealCombination q m d g T S FD FP FQ -
      FilteredEvolution.Clock.thresholdActualCombination q m d
        (FilteredEvolution.Clock.thresholdPrecision g T S ε) g T S FD FP FQ‖ ≤
        (ε : ℝ)/16 :=
  FilteredEvolution.Clock.thresholdCombination_selected_budget q m d hd
    g T S ε hg hT hS hε FD FP FQ hD hP hQ

end QuantumAlgorithmResearchTests.DenseHistoryWholeControlRegression
