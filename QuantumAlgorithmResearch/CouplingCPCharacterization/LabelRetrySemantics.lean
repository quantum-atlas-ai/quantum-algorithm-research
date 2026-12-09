import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelTrialFailure
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Compose the actual label trial with its failed continuation

The map is the sum of every syntax-generated leaf. Rejecting halts are retained.
These laws are about quantum denotation; the compact classical-controller bill
is separate from any expanded finite-tree representation.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
open Matrix
open scoped BigOperators Classical

noncomputable def labelQuantumMap {N : ℕ} (p : ObservedCircuit (Reg N)) :
    Operator (2 ^ N) →ₗ[ℂ] Operator (2 ^ N) :=
  leafMap (relabelObserved (bitVecEquiv N) p)

@[simp] theorem labelQuantumMap_halt {N : ℕ} (b : Bool) (A : Operator (2 ^ N)) :
    labelQuantumMap (.halt (I := Reg N) b) A = A := leafMap_halt b A

theorem labelQuantumMap_prepend {N : ℕ} (word : List FiniteGateCode)
    (p : ObservedCircuit (Reg N)) (A : Operator (2 ^ N)) :
    labelQuantumMap (labelPrepend word p) A =
      labelQuantumMap p
        (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word) * A *
          (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word)).conjTranspose) := by
  induction word generalizing A with
  | nil => simp [labelPrepend, finiteCodeWordMatrix, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | cons g word ih =>
    change leafMap (.step (.gate (relabelGate (bitVecEquiv N) (finiteCodeMatrix N g)))
      (relabelObserved (bitVecEquiv N) (labelPrepend word p))) A = _
    rw [leafMap_gate]
    change labelQuantumMap (labelPrepend word p) _ = _
    rw [ih, finite_phase_word_cons, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem labelQuantumMap_measure {N : ℕ} (flag : Fin N)
    (next : Fin 2 → ObservedCircuit (Reg N)) (A : Operator (2 ^ N)) :
    labelQuantumMap (.measure 2 (labelReadWire flag) next) A = ∑ o : Fin 2,
      let P := relabelGate (bitVecEquiv N) (labelFlagProjector flag o)
      labelQuantumMap (next o) (P * A * P.conjTranspose) := by
  unfold labelQuantumMap
  rw [relabelObserved, leafMap_measure]
  apply Finset.sum_congr rfl
  intro o _
  dsimp only
  simp only [Function.comp_apply]
  rw [labelFlagProjector_coordinates]

@[simp] theorem labelEraseChannel_quantumMap {N : ℕ} (ws : List (Fin N)) :
    (labelEraseChannel ws).map = labelQuantumMap (labelErase ws (.halt false)) := rfl

/-- The same measured/reset eraser can feed any actual continuation without
measuring the outside system or forgetting its raw off-diagonal coherences. -/
theorem labelQuantumMap_erase {N : ℕ} (ws : List (Fin N))
    (p : ObservedCircuit (Reg N)) (A : Operator (2 ^ N)) :
    labelQuantumMap (labelErase ws p) A =
      labelQuantumMap p ((labelEraseChannel ws).map A) := by
  rw [labelEraseChannel_quantumMap]
  induction ws generalizing A with
  | nil => simp [labelErase]
  | cons w ws ih =>
    simp only [labelErase, labelQuantumMap_measure, map_sum]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : o = 0
    · simp only [labelResetMeasured, if_pos ho]
      exact ih _
    · simp only [labelResetMeasured, if_neg ho, labelQuantumMap_prepend]
      exact ih _

/-- This recurrence uses actual trial branches and actual failed execution,
not an abstract retry oracle or an assumed independence certificate. -/
theorem labelRetryCore_map_succ {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n k : ℕ) (A : Operator (2 ^ N)) :
    labelQuantumMap (labelRetryCore label flag work n (k + 1)) A =
      labelTrialBranch label flag work n true A +
        labelQuantumMap (labelRetryCore label flag work n k)
          (labelTrialBranch label flag work n false A) := by
  have hs := labelTrialBranch_split label flag work n A
  dsimp only [labelTrialWord] at hs
  have hsingle : finiteCodeWordMatrix N [.x flag.val] = finiteCodeMatrix N (.x flag.val) := by
    simp [finiteCodeWordMatrix]
  rw [labelRetryCore, labelQuantumMap_prepend, labelQuantumMap_measure, Fin.sum_univ_two]
  simp only [if_true, if_neg (by decide : ¬(1 : Fin 2) = 0),
    labelQuantumMap_erase, labelResetMeasured, labelQuantumMap_prepend, labelQuantumMap_halt,
    hsingle]
  rw [← hs.1, ← hs.2, add_comm]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
