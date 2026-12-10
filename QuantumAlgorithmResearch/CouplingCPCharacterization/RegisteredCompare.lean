import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArithmetic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! A source-data comparator for the registered-rotation backend. This is a
new append-only DAG implementation, not Python's temporary-negative-control
word. Repeated data descriptors are allowed. The emitted finite word restores
its own nodes and XORs the flag with the comparison, with exact phase one. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace RegisteredCompare

def nodes (w : ℕ) : ℕ := 0+(7*w+1+3*w+1)+1

def program {m w : ℕ} (left right : Fin w → Fin m) : GrandDAGBlock m (Fin 1) :=
  let g := GrandDAGCounts.ge (GrandDAGBlock.input m) left right
  (g.push (.neg (.inr ()))).select (fun _ => .inr ())

@[simp] theorem nodes_program {m w : ℕ} (left right : Fin w → Fin m) :
    (program left right).nodes = nodes w := rfl

theorem value_program {m w : ℕ} (left right : Fin w → Fin m) (x : Reg m) (j : Fin 1) :
    (program left right).value x j =
      decide (booleanWordLSBValue w (x ∘ left) < booleanWordLSBValue w (x ∘ right)) := by
  simp only [program,GrandDAGBlock.value_select,Function.comp_apply,
    GrandDAGBlock.value_push_right,GrandDAGBlock.Op.value,GrandDAGCounts.value_ge_right,
    GrandDAGBlock.value_input]
  by_cases h : booleanWordLSBValue w (x ∘ left) < booleanWordLSBValue w (x ∘ right)
  · simp [h,show ¬booleanWordLSBValue w (x ∘ right) ≤ booleanWordLSBValue w (x ∘ left) from by omega]
  · simp [h,show booleanWordLSBValue w (x ∘ right) ≤ booleanWordLSBValue w (x ∘ left) from by omega]

variable {m w L : ℕ}

def flag (e : Fin (m+nodes w+1) ↪ Fin L) : Fin L := e ⟨m+nodes w,by omega⟩

def data (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) : Reg m :=
  fun i => x (e ⟨i.val,by have := i.isLt; omega⟩)

def Clean (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) : Prop :=
  ∀ j : Fin (nodes w), x (e ⟨m+j.val,by have := j.isLt; omega⟩) = false

def code (left right : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L) :
    List FiniteGateCode :=
  grandBooleanCode (program left right).graph (program left right).out e

private theorem data_ne_flag (e : Fin (m+nodes w+1) ↪ Fin L) (i : Fin m) :
    e ⟨i.val,by have := i.isLt; omega⟩ ≠ flag e := by
  intro h
  have hv := congrArg Fin.val (e.injective h)
  have := i.isLt
  change i.val=m+nodes w at hv
  omega

@[simp] theorem data_update_flag (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) (b : Bool) :
    data e (Function.update x (flag e) b) = data e x := by
  funext i
  exact Function.update_of_ne (data_ne_flag e i) b x

theorem clean_update_flag (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) (b : Bool)
    (hc : Clean e x) : Clean e (Function.update x (flag e) b) := by
  intro j
  have hn : e ⟨m+j.val,by have := j.isLt; omega⟩ ≠ flag e := by
    intro h
    have hv := congrArg Fin.val (e.injective h)
    have := j.isLt
    change m+j.val=m+nodes w at hv
    omega
  rw [Function.update_of_ne hn,hc j]

private theorem frame (e : Fin (m+nodes w+1) ↪ Fin L) (x : Reg L) (hc : Clean e x) (b : Bool) :
    wireContextExtend e x (booleanDAGInput m (nodes w) 1 (data e x) (fun _ => b)) =
      Function.update x (flag e) b := by
  classical
  funext t
  by_cases ht : ∃ i, e i=t
  · obtain ⟨i,rfl⟩ := ht
    rw [(wire_context_extend _ _ e x).1]
    by_cases hi : i.val < m
    · have hn : e i ≠ flag e := by
        intro h
        have hv := congrArg Fin.val (e.injective h)
        change i.val=m+nodes w at hv
        omega
      rw [Function.update_of_ne hn]
      simp only [booleanDAGInput,dif_pos hi,data]
    · by_cases hj : i.val < m+nodes w
      · have hn : e i ≠ flag e := by
          intro h
          have hv := congrArg Fin.val (e.injective h)
          change i.val=m+nodes w at hv
          omega
        rw [Function.update_of_ne hn]
        simp only [booleanDAGInput,dif_neg hi,dif_pos hj]
        have he : (⟨m+(i.val-m),by omega⟩ : Fin (m+nodes w+1)) = i :=
          Fin.ext (by dsimp; omega)
        simpa only [he] using (hc ⟨i.val-m,by omega⟩).symm
      · have he : i=(⟨m+nodes w,by omega⟩ : Fin (m+nodes w+1)) := by
          apply Fin.ext
          change i.val=m+nodes w
          have := i.isLt
          omega
        rw [he]
        simp [booleanDAGInput,flag]
  · rw [(wire_context_extend _ _ e x).2.1 _ t ht]
    have hn : t ≠ flag e := fun h => ht ⟨⟨m+nodes w,by omega⟩,h.symm⟩
    rw [Function.update_of_ne hn]

/-- All physical basis inputs with clean comparison nodes; initial flag and
all data/outside bits are arbitrary. No injectivity of either descriptor is
required, and no comparison-output or rotation certificate is an input. -/
theorem action (left right : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (x : Reg L) (hc : Clean e x) :
    ApplyGate (finiteCodeWordMatrix L (code left right e)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (flag e) (x (flag e) ^^
        decide (booleanWordLSBValue w (data e x ∘ left) <
          booleanWordLSBValue w (data e x ∘ right)))) := by
  have h := grandBooleanCode_basis (program left right).graph (program left right).out
    e x (data e x) (fun _ => x (flag e))
  have ho : booleanDAGOutput (program left right).graph (program left right).out
      (data e x) (fun _ => x (flag e)) = fun _ : Fin 1 => x (flag e) ^^
        decide (booleanWordLSBValue w (data e x ∘ left) <
          booleanWordLSBValue w (data e x ∘ right)) := by
    funext j
    change (x (flag e) ^^ (program left right).value (data e x) j) = _
    rw [value_program]
  rw [ho] at h
  change ApplyGate (finiteCodeWordMatrix L (code left right e))
    (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e x (booleanDAGInput m (nodes w) 1 (data e x) (fun _ => x (flag e))))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e x (booleanDAGInput m (nodes w) 1 (data e x) (fun _ => x (flag e) ^^
        decide (booleanWordLSBValue w (data e x ∘ left) <
          booleanWordLSBValue w (data e x ∘ right))))) at h
  rw [frame e x hc,frame e x hc,Function.update_eq_self] at h
  exact h

theorem resources (left right : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L) :
    finiteWordLegal L (code left right e) = true ∧
      QueryCount (finiteCodeCircuit L (code left right e)) = 0 ∧
      GateCount (finiteCodeCircuit L (code left right e)) = (code left right e).length ∧
      (code left right e).length ≤ 300*w+91 := by
  obtain ⟨hl,hq,hg,hb⟩ := grandBooleanCode_resources
    (program left right).graph (program left right).out e
  refine ⟨hl,hq,hg,?_⟩
  change (code left right e).length ≤ 30*(nodes w)+1 at hb
  dsimp [nodes] at hb
  omega

end RegisteredCompare
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
