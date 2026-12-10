import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCompare
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Complete phase-sensitive SELECT from actual quantum threshold registers.
This append-only backend reuses one comparison node bank. Its raw action
does not assume ordered or correct thresholds; every selector value and both
target columns are covered. Arithmetic generation and OAA are separate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace RegisteredCompare
variable {m w L : ℕ}

def Outside (e : Fin (m+nodes w+1) ↪ Fin L) (t : Fin L) : Prop := ∀ i, e i ≠ t

@[simp] theorem data_update_outside (e : Fin (m+nodes w+1) ↪ Fin L) (t : Fin L)
    (ht : Outside (m:=m) (w:=w) e t) (x : Reg L) (b : Bool) : data (m:=m) (w:=w) e (Function.update x t b) = data (m:=m) (w:=w) e x := by
  funext i
  exact Function.update_of_ne (ht _) b x

theorem clean_update_outside (e : Fin (m+nodes w+1) ↪ Fin L) (t : Fin L)
    (ht : Outside (m:=m) (w:=w) e t) (x : Reg L) (b : Bool) (hc : Clean (m:=m) (w:=w) e x) :
    Clean (m:=m) (w:=w) e (Function.update x t b) := by
  intro j
  rw [Function.update_of_ne (ht _),hc j]

def test (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L) :
    List FiniteGateCode := code label high e ++ code label low e

def untest (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L) :
    List FiniteGateCode := code label low e ++ code label high e

def bit (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) : Bool :=
  decide (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) < booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ high)) ^^
    decide (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) < booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ low))

@[simp] theorem bit_update_flag (label low high : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) (b : Bool) :
    bit label low high e (Function.update x (flag (m:=m) (w:=w) e) b) = bit label low high e x := by
  simp only [bit,data_update_flag]

@[simp] theorem bit_update_outside (label low high : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (t : Fin L) (ht : Outside (m:=m) (w:=w) e t) (x : Reg L) (b : Bool) :
    bit label low high e (Function.update x t b) = bit label low high e x := by
  simp only [bit,data_update_outside e t ht]

theorem test_action (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (x : Reg L) (hc : Clean (m:=m) (w:=w) e x) :
    ApplyGate (finiteCodeWordMatrix L (test label low high e)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (flag (m:=m) (w:=w) e) (x (flag (m:=m) (w:=w) e) ^^ bit label low high e x)) := by
  rw [test,finiteWordMatrix_append,applyGate_mul,action label high e x hc,
    action label low e _ (clean_update_flag (m:=m) (w:=w) e x _ hc)]
  simp only [data_update_flag,Function.update_self,Function.update_idem,bit,Bool.xor_assoc]

theorem untest_action (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (x : Reg L) (hc : Clean (m:=m) (w:=w) e x) :
    ApplyGate (finiteCodeWordMatrix L (untest label low high e)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (flag (m:=m) (w:=w) e) (x (flag (m:=m) (w:=w) e) ^^ bit label low high e x)) := by
  rw [untest,finiteWordMatrix_append,applyGate_mul,action label low e x hc,
    action label high e _ (clean_update_flag (m:=m) (w:=w) e x _ hc)]
  simp only [data_update_flag,Function.update_self,Function.update_idem,bit,Bool.xor_assoc]
  rw [Bool.xor_comm (decide (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) <
    booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ low)))]

def signed (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (kind : Fin 4) : List FiniteGateCode :=
  test label low high e ++ phaseCode (flag (m:=m) (w:=w) e) target kind ++ untest label low high e

/-- No threshold ordering or desired output is assumed. This is the actual
test/phase/paid-uncompute word on all data, selector and target basis values;
the exact returned ket restores the flag and every comparison node. -/
theorem signed_action (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : Outside (m:=m) (w:=w) e target) (kind : Fin 4) (x : Reg L)
    (hc : Clean (m:=m) (w:=w) e x) (hf : x (flag (m:=m) (w:=w) e) = false) :
    ApplyGate (finiteCodeWordMatrix L (signed label low high e target kind)) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign kind (bit label low high e x) (x target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ (decide (2 ≤ kind.val) && bit label low high e x))) := by
  have hft : flag (m:=m) (w:=w) e ≠ target := ht _
  let b := bit label low high e x
  let pre := Function.update x (flag (m:=m) (w:=w) e) b
  let out := x target ^^ (decide (2 ≤ kind.val) && b)
  let after := Function.update pre target out
  have hcompute := test_action label low high e x hc
  simp only [hf,Bool.false_xor] at hcompute
  have hphase := phaseCode_action (flag (m:=m) (w:=w) e) target hft kind pre
  have hclean : Clean (m:=m) (w:=w) e after :=
    clean_update_outside (m:=m) (w:=w) e target ht pre out (clean_update_flag (m:=m) (w:=w) e x b hc)
  have hbit : bit label low high e after = b := by
    simp only [after,pre,bit_update_outside label low high e target ht,bit_update_flag]
    rfl
  have huncompute := untest_action label low high e after hclean
  have hrestore : Function.update after (flag (m:=m) (w:=w) e)
      (after (flag (m:=m) (w:=w) e) ^^ bit label low high e after) =
      Function.update x target out := by
    rw [hbit]
    funext t
    by_cases htarget : t=target
    · subst t
      simp [after,pre,Function.update,Ne.symm hft]
    · by_cases hflag : t=flag (m:=m) (w:=w) e
      · subst t
        simp [after,pre,Function.update,hft,hf]
      · simp [after,pre,Function.update,htarget,hflag]
  rw [hrestore] at huncompute
  have hphase' : ApplyGate (finiteCodeWordMatrix L (phaseCode (flag (m:=m) (w:=w) e) target kind))
      (Qatlib.Foundations.PureStateMath.Ket pre) = phaseSign kind b (x target) • Qatlib.Foundations.PureStateMath.Ket after := by
    simpa only [pre,after,out,Function.update_self,Function.update_of_ne (Ne.symm hft)] using hphase
  rw [signed,finiteWordMatrix_append,finiteWordMatrix_append,applyGate_mul,applyGate_mul,
    hcompute,hphase',reflectionApplyGate_smul,huncompute]

theorem signed_resources (label low high : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : Outside (m:=m) (w:=w) e target) (kind : Fin 4) :
    finiteWordLegal L (signed label low high e target kind) = true ∧
      QueryCount (finiteCodeCircuit L (signed label low high e target kind)) = 0 ∧
      GateCount (finiteCodeCircuit L (signed label low high e target kind)) =
        (signed label low high e target kind).length ∧
      (signed label low high e target kind).length =
        2*((code label high e).length+(code label low e).length)+phaseCost kind ∧
      (signed label low high e target kind).length ≤ 1200*w+372 := by
  have hhigh := resources label high e
  have hlow := resources label low e
  have hp := phaseCode_legal (flag (m:=m) (w:=w) e) target (ht _) kind
  have hl : finiteWordLegal L (signed label low high e target kind) = true := by
    simpa only [signed,test,untest,finiteWordLegal,List.all_append,Bool.and_eq_true]
      using And.intro (And.intro (And.intro hhigh.1 hlow.1) hp) (And.intro hlow.1 hhigh.1)
  have he : (signed label low high e target kind).length =
      2*((code label high e).length+(code label low e).length)+phaseCost kind := by
    simp only [signed,test,untest,List.length_append,phaseCode_length]
    omega
  have hb : phaseCost kind ≤ 8 := by fin_cases kind <;> decide
  exact ⟨hl,(finiteCodeCircuit_counts L _).1,(finiteCodeCircuit_counts L _).2,he,by
    rw [he]; omega⟩

end RegisteredCompare
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
