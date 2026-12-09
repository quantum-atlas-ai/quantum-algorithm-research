import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFair
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelEraseChannel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Consumers of the actual finite retry execution, all histories and raw reset columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace Tests.CouplingCPLabelObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

example (n degree k : ℕ) :
    let q := (n - 1).size
    let label := compilerLabelWire n q degree
    observedWellFormed (compilerLabelProgram n degree k) ∧
      ∀ ψ t, t ∈ observedTraces 1 (compilerLabelProgram n degree k) ψ →
        t.queries = 0 ∧
        t.gates ≤ (if n = 2 ^ q then q else k * (2 * q + labelComparatorCost label n + 1)) ∧
        t.measurements ≤ (if n = 2 ^ q then 0 else k * (q + 1)) :=
  compiler_label_observed_endpoint n degree k

-- Actual power-of-two branches bypass both the comparator and the retry.
example (k : ℕ) : compilerLabelProgram 1 0 k = .halt true := rfl
example (k : ℕ) : compilerLabelProgram 2 1 k =
    .step (.gate (finiteCodeMatrix 12 (.h 11))) (.halt true) := rfl

-- n=3,k=2 has 21 syntax leaves, not only its three nonzero clean-input
-- histories. The zero columns and their charged gates remain in execution.
example : observedLeafCount (relabelObserved (bitVecEquiv 15)
    (compilerLabelProgram 3 2 2)) = 21 := by decide +kernel

example {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup) (b : Bool) (x : Reg N) :
    ∀ t ∈ observedTraces 1 (labelErase ws (.halt b)) (Qatlib.Foundations.PureStateMath.Ket x),
      t.state = if t.outcomes = ws.map (fun w => (2, (labelReadWire w x).val))
        then Qatlib.Foundations.PureStateMath.Ket (fun w => if w ∈ ws then false else x w) else 0 :=
  labelErase_basis_histories ws hd b x

example {N : ℕ} (ws : List (Fin N)) (b : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) (x : Reg N) :
    (observedTraces 1 (labelErase ws (.halt b)) ψ).length = 2 ^ ws.length ∧
      ((observedTraces 1 (labelErase ws (.halt b)) ψ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes).Nodup ∧
      ((observedTraces 1 (labelErase ws (.halt b)) ψ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes).count
        (ws.map (fun w => (2, (labelReadWire w x).val))) = 1 :=
  labelErase_complete_histories ws b ψ x

-- Same leaf on ket and bra: the consumer keeps arbitrary off-diagonal
-- spectator data instead of checking only diagonal probabilities.
example {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup) (b : Bool)
    (i : Fin (observedLeafCount
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))))) (x y : Reg N) :
    let e := bitVecEquiv N
    let leaf := observedLeaf 1 (relabelObserved e (labelErase ws (.halt b))) i
    leaf.operator * Matrix.single (e x) (e y) 1 * leaf.operator.conjTranspose =
      if leaf.outcomes = ws.map (fun w => (2, (labelReadWire w x).val)) ∧
          leaf.outcomes = ws.map (fun w => (2, (labelReadWire w y).val))
      then Matrix.single (e (fun w => if w ∈ ws then false else x w))
        (e (fun w => if w ∈ ws then false else y w)) 1 else 0 :=
  labelErase_leaf_matrixUnit ws hd b i x y

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (x : Reg N) (hx : ∀ j, x (label j) = false) (y : Reg N) :
    Run 1 (finiteCodeCircuit N (labelFairWord label)) (Qatlib.Foundations.PureStateMath.Ket x) y =
      if (∀ w : Fin N, w ∉ (List.finRange q).map label → y w = x w)
      then ((Real.sqrt 2 : ℂ)⁻¹) ^ q else 0 :=
  labelFairWord_amplitude label hinj x hx y

-- The actual TP channel sums all leaves, preserving off-label matrix units
-- and erasing only coherence between different measured-label values.
example {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup) (x y : Reg N) :
    let e := bitVecEquiv N
    (labelEraseChannel ws).map (Matrix.single (e x) (e y) 1) =
      if ws.map (fun w => (2, (labelReadWire w x).val)) =
          ws.map (fun w => (2, (labelReadWire w y).val))
      then Matrix.single (e (fun w => if w ∈ ws then false else x w))
        (e (fun w => if w ∈ ws then false else y w)) 1 else 0 :=
  labelEraseChannel_matrixUnit ws hd x y

#print axioms compiler_label_observed_endpoint
#print axioms labelErase_basis_histories
#print axioms labelErase_complete_histories
#print axioms labelErase_leaf_matrixUnit
#print axioms labelFairWord_amplitude
#print axioms labelEraseChannel_matrixUnit

end Tests.CouplingCPLabelObserved
