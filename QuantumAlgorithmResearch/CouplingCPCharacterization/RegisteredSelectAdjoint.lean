import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSelectWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Paid adjoint of the same registered SELECT on its complete clean slice.
The inverse J sign is retained; no forward selector-zero corner is used. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
namespace RegisteredCompare
variable {m w L : ℕ}

def inverse (label e0 e1 scale : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) : List FiniteGateCode := finiteWordAdjoint (word label e0 e1 scale e target)

/-- The full paid adjoint consumes every clean selector/target input, preserves
data, and restores flag/nodes. Its phase is evaluated at the returned target;
on a J branch this is the opposite of the forward sign. -/
theorem inverse_action (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (target : Fin L) (ht : Outside (m:=m) (w:=w) e target)
    (x : Reg L) (hc : Clean (m:=m) (w:=w) e x) (hf : x (flag (m:=m) (w:=w) e) = false) :
    let y := Function.update x target (x target ^^ bit label e1 scale e x)
    ApplyGate (finiteCodeWordMatrix L (inverse label e0 e1 scale e target)) (Qatlib.Foundations.PureStateMath.Ket x) =
      sign label e0 e1 scale e y target • Qatlib.Foundations.PureStateMath.Ket y := by
  let y := Function.update x target (x target ^^ bit label e1 scale e x)
  have hcy : Clean (m:=m) (w:=w) e y := clean_update_outside (m:=m) (w:=w) e target ht x _ hc
  have hfy : y (flag (m:=m) (w:=w) e)=false := by
    dsimp only [y]
    rw [Function.update_of_ne (show flag (m:=m) (w:=w) e ≠ target from ht _),hf]
  have hret : Function.update y target (y target ^^ bit label e1 scale e y)=x := by
    simp only [y,bit_update_outside label e1 scale e target ht,
      Function.update_self,Function.update_idem,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,
      Function.update_eq_self]
  have h := word_action label e0 e1 scale e target ht y hcy hfy
  rw [hret] at h
  have hl := (word_resources label e0 e1 scale e target ht).1
  have hu : (finiteCodeWordMatrix L (word label e0 e1 scale e target)).conjTranspose *
      finiteCodeWordMatrix L (word label e0 e1 scale e target)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant L _ hl).1
  have ha := congrArg
    (ApplyGate (finiteCodeWordMatrix L (word label e0 e1 scale e target)).conjTranspose) h
  rw [← applyGate_mul,hu,applyGate_one,reflectionApplyGate_smul] at ha
  have hs : sign label e0 e1 scale e y target * sign label e0 e1 scale e y target=1 := by
    unfold sign
    cases bit label e0 e1 e y <;> cases bit label e1 scale e y <;> cases y target <;>
      norm_num [phaseSign]
  have hfinal := congrArg (fun v => sign label e0 e1 scale e y target • v) ha
  simp only [smul_smul,hs,one_smul] at hfinal
  change ApplyGate (finiteCodeWordMatrix L (inverse label e0 e1 scale e target)) (Qatlib.Foundations.PureStateMath.Ket x) = _
  rw [inverse,finiteWordMatrix_adjoint L _ hl]
  exact hfinal.symm

/-- Legality and literal paid-inverse length are independently obtained from
the finite-code inverse contract; neither is inferred from slice equality. -/
theorem inverse_resources (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (target : Fin L) (ht : Outside (m:=m) (w:=w) e target) :
    finiteWordLegal L (inverse label e0 e1 scale e target) = true ∧
      QueryCount (finiteCodeCircuit L (inverse label e0 e1 scale e target)) = 0 ∧
      GateCount (finiteCodeCircuit L (inverse label e0 e1 scale e target)) =
        (inverse label e0 e1 scale e target).length ∧
      (inverse label e0 e1 scale e target).length = (word label e0 e1 scale e target).length ∧
      (inverse label e0 e1 scale e target).length ≤ 2400*w+736 := by
  have hword := word_resources label e0 e1 scale e target ht
  have hpaid := finite_gate_word_paid_adjoint_semantics L (word label e0 e1 scale e target)
    (0 : Qatlib.Foundations.PureStateMath.QState (Reg L)) hword.1
  exact ⟨hpaid.1,(finiteCodeCircuit_counts L _).1,(finiteCodeCircuit_counts L _).2,
    hpaid.2.1,hpaid.2.1.trans_le hword.2.2.2.2⟩

end RegisteredCompare
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
