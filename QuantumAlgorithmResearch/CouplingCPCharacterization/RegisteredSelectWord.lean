import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSelect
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

/-! The two actual registered intervals, on every selector/target input.
Boundary values are decoded from quantum data, not supplied output proofs.
No arithmetic-to-boundary or OAA inverse-frame bridge is claimed here. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace RegisteredCompare
variable {m w L : ℕ}

def word (label e0 e1 scale : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) : List FiniteGateCode :=
  signed label e0 e1 e target 1 ++ signed label e1 scale e target 2

def sign (label e0 e1 scale : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (x : Reg L) (target : Fin L) : ℂ :=
  (if bit label e0 e1 e x then -1 else 1) * phaseSign 2 (bit label e1 scale e x) (x target)

/-- Full raw SELECT action even for unordered threshold registers. Both
interval flags and all comparison nodes are restored. No selector-zero
projection, normalization or discarded failure amplitudes enter this formula. -/
theorem word_action (label e0 e1 scale : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : Outside (m:=m) (w:=w) e target) (x : Reg L) (hc : Clean (m:=m) (w:=w) e x)
    (hf : x (flag (m:=m) (w:=w) e) = false) :
    ApplyGate (finiteCodeWordMatrix L (word label e0 e1 scale e target)) (Qatlib.Foundations.PureStateMath.Ket x) =
      sign label e0 e1 scale e x target •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ bit label e1 scale e x)) := by
  have hfirst := signed_action label e0 e1 e target ht 1 x hc hf
  have hfirst' : ApplyGate (finiteCodeWordMatrix L (signed label e0 e1 e target 1)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if bit label e0 e1 e x then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
    simpa [phaseSign] using hfirst
  rw [word,finiteWordMatrix_append,applyGate_mul,hfirst',reflectionApplyGate_smul,
    signed_action label e1 scale e target ht 2 x hc hf,smul_smul]
  simp only [sign,show decide (2 ≤ (2 : Fin 4).val)=true from rfl,Bool.true_and]

/-- Specialization to ordered values read from the actual registers. This
matches the static I, negative I, J partition at e2=scale on ALL labels below scale and
both target columns. Actual RR arithmetic must still establish these decoded
values and their ordering; it is not supplied as a correct-boundary certificate. -/
theorem word_kind_action (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (target : Fin L) (ht : Outside (m:=m) (w:=w) e target)
    (x : Reg L) (hc : Clean (m:=m) (w:=w) e x) (hf : x (flag (m:=m) (w:=w) e) = false)
    (h01 : booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e0) ≤ booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e1))
    (hz : booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) < booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ scale)) :
    let k := selectKind (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e0))
      (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e1)) (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ scale))
      (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label))
    ApplyGate (finiteCodeWordMatrix L (word label e0 e1 scale e target)) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign k true (x target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ decide (2 ≤ k.val))) := by
  have h := word_action label e0 e1 scale e target ht x hc hf
  dsimp only
  by_cases h0 : booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) < booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e0)
  · have h1 := h0.trans_le h01
    simpa [sign,bit,selectKind,phaseSign,h0,h1,hz] using h
  · by_cases h1 : booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ label) < booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ e1)
    · simpa [sign,bit,selectKind,phaseSign,h0,h1,hz] using h
    · simpa [sign,bit,selectKind,phaseSign,h0,h1,hz] using h

/-- Complex linear families may include all parameter blocks, all selector
values, both target states and outside/reference entanglement. -/
theorem word_coherent (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (target : Fin L) (ht : Outside (m:=m) (w:=w) e target)
    (T : Type) [Fintype T] (x : T → Reg L) (a : T → ℂ)
    (hc : ∀ t, Clean (m:=m) (w:=w) e (x t)) (hf : ∀ t, x t (flag (m:=m) (w:=w) e) = false) :
    ApplyGate (finiteCodeWordMatrix L (word label e0 e1 scale e target))
      (∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (x t)) =
      ∑ t, (a t * sign label e0 e1 scale e (x t) target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update (x t) target (x t target ^^ bit label e1 scale e (x t))) := by
  classical
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [show finiteCodeWordMatrix L (word label e0 e1 scale e target) *ᵥ Qatlib.Foundations.PureStateMath.Ket (x t) = _ from
    word_action label e0 e1 scale e target ht (x t) (hc t) (hf t),smul_smul]

theorem word_resources (label e0 e1 scale : Fin w → Fin m)
    (e : Fin (m+nodes w+1) ↪ Fin L) (target : Fin L) (ht : Outside (m:=m) (w:=w) e target) :
    finiteWordLegal L (word label e0 e1 scale e target) = true ∧
      QueryCount (finiteCodeCircuit L (word label e0 e1 scale e target)) = 0 ∧
      GateCount (finiteCodeCircuit L (word label e0 e1 scale e target)) =
        (word label e0 e1 scale e target).length ∧
      (word label e0 e1 scale e target).length =
        2*((code label e0 e).length+2*(code label e1 e).length+(code label scale e).length)+8 ∧
      (word label e0 e1 scale e target).length ≤ 2400*w+736 := by
  have hfirst := signed_resources label e0 e1 e target ht 1
  have hsecond := signed_resources label e1 scale e target ht 2
  have h0 := resources label e0 e
  have h1 := resources label e1 e
  have h2 := resources label scale e
  have hl : finiteWordLegal L (word label e0 e1 scale e target) = true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨hfirst.1,hsecond.1⟩
  have he : (word label e0 e1 scale e target).length =
      2*((code label e0 e).length+2*(code label e1 e).length+(code label scale e).length)+8 := by
    rw [word,List.length_append,hfirst.2.2.2.1,hsecond.2.2.2.1]
    change _+4+(_+4)=_
    omega
  exact ⟨hl,(finiteCodeCircuit_counts L _).1,(finiteCodeCircuit_counts L _).2,he,by
    rw [he]; omega⟩

end RegisteredCompare
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
