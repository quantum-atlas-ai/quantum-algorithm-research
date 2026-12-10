import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelReset
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! # Actual per-wire Hadamards on a clean, possibly sparse label register -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators

private theorem fair_matrix_list {N : ℕ} (ws : List (Fin N)) :
    finiteCodeWordMatrix N (ws.map (fun w => .h w.val)) =
      localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, finite_phase_word_cons, localProgramMatrix_cons, ih]
    congr 1
    ext x y
    simp only [finiteCodeMatrix, dif_pos w.isLt, localGateMatrix_h]
    exact wireGate_apply N w Hadamard x y

/-- All physical amplitudes, with the untouched spectator wires explicit. -/
theorem labelFairWord_amplitude {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x : Reg N)
    (hx : ∀ j, x (label j) = false) (y : Reg N) :
    Run 1 (finiteCodeCircuit N (labelFairWord label)) (Qatlib.Foundations.PureStateMath.Ket x) y =
      if (∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w)
      then ((Real.sqrt 2 : ℂ)⁻¹) ^ q else 0 := by
  have he : labelFairWord label =
      ((List.finRange q).map label).map (fun w => .h w.val) := by
    simp [labelFairWord, List.map_map, Function.comp_def]
  rw [finite_phase_word_run]
  change (finiteCodeWordMatrix N (labelFairWord label) *ᵥ Qatlib.Foundations.PureStateMath.Ket x) y = _
  rw [mulVec_ket_apply, he, fair_matrix_list,
    localProgramMatrix_map_h _ ((List.nodup_finRange q).map hinj)]
  split
  · have hm : (((List.finRange q).map label).map (fun w => Hadamard (y w) (x w))) =
        List.replicate q ((Real.sqrt 2 : ℂ)⁻¹) := by
      rw [List.map_map]
      simp only [Function.comp_def]
      have hconst : (fun j : Fin q => Hadamard (y (label j)) (x (label j))) =
          (fun _ : Fin q => (Real.sqrt 2 : ℂ)⁻¹) := by
        funext j
        rw [hx, hadamard_apply_false]
      rw [hconst]
      simp
    rw [hm, List.prod_replicate]
  · rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
