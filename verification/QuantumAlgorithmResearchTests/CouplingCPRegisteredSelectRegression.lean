import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSelectAdjoint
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

/-! Independent full-action consumers for the actual registered comparator,
SELECT, and its paid inverse. The fixture uses repeated constant descriptors
and the full high scale bit, and checks both target columns, including J's
opposite forward/inverse signs. No large ambient matrix is enumerated. -/
namespace Qatlib.CouplingCPRegisteredSelectRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredCompare
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

-- Literal sum-of-bits comparison, arbitrary initial flag and outside state.
example {m w L : ℕ} (a b : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (x : Reg L) (hc : Clean (m:=m) (w:=w) e x) :
    ApplyGate (finiteCodeWordMatrix L (code a b e)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (flag (m:=m) (w:=w) e) (x (flag (m:=m) (w:=w) e) ^^
        decide ((∑ j : Fin w, if data (m:=m) (w:=w) e x (a j) then 2^j.val else 0) <
          (∑ j : Fin w, if data (m:=m) (w:=w) e x (b j) then 2^j.val else 0)))) := by
  simpa only [boolean_word_lsb_value,Function.comp_apply,ite_mul,one_mul,zero_mul] using action a b e x hc

def left : Fin 3 → Fin 2 := ![0,1,0]
def right : Fin 3 → Fin 2 := ![1,0,1]

-- Repeated read descriptors, strict direction, equality, and zero width.
example : (program left right).value ![true,false] 0 = false := by
  rw [value_program]
  decide
example : (program left right).value ![false,true] 0 = true := by
  rw [value_program]
  decide
example : (program left left).value ![true,true] 0 = false := by
  rw [value_program]
  decide
example : (program (m:=0) (w:=0) Fin.elim0 Fin.elim0).value Fin.elim0 0 = false := by
  rw [value_program]
  decide

-- All selector values, all physical data, both target columns: no ordering.
example {m w L : ℕ} (z l h k : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : ∀ i, e i ≠ target) (x : Reg L)
    (hc : Clean (m:=m) (w:=w) e x) (hf : x (flag (m:=m) (w:=w) e) = false) :
    ApplyGate (finiteCodeWordMatrix L (word z l h k e target)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((if (decide (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ z) <
                    booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ h)) ^^
              decide (booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ z) <
                    booleanWordLSBValue w (data (m:=m) (w:=w) e x ∘ l)))
        then -1 else 1) *
        phaseSign 2 (bit z h k e x) (x target)) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ bit z h k e x)) := by
  simpa only [sign,bit] using word_action z l h k e target ht x hc hf

-- Full paid-adjoint type, independently spelling out the returned-target sign.
example {m w L : ℕ} (z l h k : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : ∀ i, e i ≠ target) (x : Reg L)
    (hc : Clean (m:=m) (w:=w) e x) (hf : x (flag (m:=m) (w:=w) e) = false) :
    let y := Function.update x target (x target ^^ bit z h k e x)
    ApplyGate (finiteCodeWordMatrix L (inverse z l h k e target)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((if bit z l h e y then -1 else 1) * phaseSign 2 (bit z h k e y) (y target)) • Qatlib.Foundations.PureStateMath.Ket y := by
  exact inverse_action z l h k e target ht x hc hf

example {m w L : ℕ} (z l h k : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : ∀ i, e i ≠ target) (T : Type) [Fintype T]
    (x : T → Reg L) (a : T → ℂ) (hc : ∀ t, Clean (m:=m) (w:=w) e (x t))
    (hf : ∀ t, x t (flag (m:=m) (w:=w) e) = false) :
    ApplyGate (finiteCodeWordMatrix L (word z l h k e target)) (∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (x t)) =
      ∑ t, (a t * ((if bit z l h e (x t) then -1 else 1) *
        phaseSign 2 (bit z h k e (x t)) (x t target))) •
          Qatlib.Foundations.PureStateMath.Ket (Function.update (x t) target (x t target ^^ bit z h k e (x t))) := by
  exact word_coherent z l h k e target ht T x a hc hf

-- Exact same-word and paid-inverse bills, not inferred from matrix equality.
example {m w L : ℕ} (z l h k : Fin w → Fin m) (e : Fin (m+nodes w+1) ↪ Fin L)
    (target : Fin L) (ht : ∀ i, e i ≠ target) :
    (word z l h k e target).length =
      2*((code z l e).length+2*(code z h e).length+(code z k e).length)+8 ∧
      (inverse z l h k e target).length = (word z l h k e target).length ∧
      finiteWordLegal L (inverse z l h k e target) = true ∧
      QueryCount (finiteCodeCircuit L (inverse z l h k e target)) = 0 := by
  exact ⟨(word_resources z l h k e target ht).2.2.2.1,
    (inverse_resources z l h k e target ht).2.2.2.1,
    (inverse_resources z l h k e target ht).1,
    (inverse_resources z l h k e target ht).2.1⟩

-- b=2, comparison width3. Data = two selector bits, constant0, constant1.
-- e0=2, e1=3, scale4 includes the essential third bit.
def label : Fin 3 → Fin 4 := ![0,1,2]
def low : Fin 3 → Fin 4 := ![2,3,2]
def high : Fin 3 → Fin 4 := ![3,3,2]
def scale : Fin 3 → Fin 4 := ![2,2,3]
def embed : Fin (4+nodes 3+1) ↪ Fin 39 := ⟨Fin.castSucc,Fin.castSucc_injective 38⟩
def target : Fin 39 := 38

private theorem outside : Outside (m:=4) (w:=3) embed target := by
  intro i he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  change i.val=38 at hv
  change i.val<38 at hi
  omega

def fixtureData (j : Fin 4) : Reg 4 := ![j.val.testBit 0,j.val.testBit 1,false,true]

noncomputable def fixture (j : Fin 4) (b : Bool) : Reg 39 :=
  wireContextExtend embed (fun _ => b) (booleanDAGInput 4 (nodes 3) 1 (fixtureData j) (fun _ => false))

private theorem fixture_data (j : Fin 4) (b : Bool) : data (m:=4) (w:=3) embed (fixture j b)=fixtureData j := by
  funext i
  rw [data,fixture,(wire_context_extend _ _ embed (fun _ => b)).1]
  simp [booleanDAGInput,i.isLt]

private theorem fixture_clean (j : Fin 4) (b : Bool) : Clean (m:=4) (w:=3) embed (fixture j b) := by
  intro i
  rw [fixture,(wire_context_extend _ _ embed (fun _ => b)).1]
  have hi : ¬4+i.val<4 := by omega
  have hj : 4+i.val<4+nodes 3 := by have := i.isLt; omega
  simp [booleanDAGInput,hi,hj]

private theorem fixture_flag (j : Fin 4) (b : Bool) : fixture j b (flag (m:=4) (w:=3) embed)=false := by
  rw [flag,fixture,(wire_context_extend _ _ embed (fun _ => b)).1]
  simp [booleanDAGInput]

private theorem fixture_target (j : Fin 4) (b : Bool) : fixture j b target=b := by
  rw [fixture,(wire_context_extend _ _ embed (fun _ => b)).2.1]
  exact fun ⟨i,hi⟩ => outside i hi

-- Whole SELECT, all four selectors and both target columns, not a corner.
example (j : Fin 4) (b : Bool) :
    ApplyGate (finiteCodeWordMatrix 39 (word label low high scale embed target)) (Qatlib.Foundations.PureStateMath.Ket (fixture j b)) =
      (if j.val=2 then (-1 : ℂ) else if j.val=3 ∧ b=true then -1 else 1) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update (fixture j b) target (b ^^ decide (j.val=3))) := by
  have h := word_action label low high scale embed target outside (fixture j b)
    (fixture_clean j b) (fixture_flag j b)
  simp only [sign,bit,fixture_data,fixture_target] at h
  fin_cases j <;> cases b <;>
    simpa [fixtureData,label,low,high,scale,boolean_word_lsb_value,phaseSign,
      Fin.sum_univ_succ,Nat.testBit_eq_decide_div_mod_eq] using h

-- In the J sector, the paid adjoint has the OPPOSITE phase to the forward word.
example (b : Bool) :
    ApplyGate (finiteCodeWordMatrix 39 (inverse label low high scale embed target)) (Qatlib.Foundations.PureStateMath.Ket (fixture 3 b)) =
      (if b then (1 : ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket (Function.update (fixture 3 b) target (!b)) := by
  have h := inverse_action label low high scale embed target outside (fixture 3 b)
    (fixture_clean 3 b) (fixture_flag 3 b)
  dsimp only at h
  simp only [sign,bit,data_update_outside embed target outside,fixture_data,
    Function.update_self,fixture_target] at h
  cases b <;>
    simpa [fixtureData,label,low,high,scale,boolean_word_lsb_value,phaseSign,
      Fin.sum_univ_succ,Nat.testBit_eq_decide_div_mod_eq] using h

end Qatlib.CouplingCPRegisteredSelectRegression
