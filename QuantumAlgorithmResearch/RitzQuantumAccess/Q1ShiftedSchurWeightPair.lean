import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeight
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepExpression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual shared-root construction. One original cosine/alias/delta root produces
BOTH actual signed weights. The second expression consumes preserved root
selectors, not a supplied first weight or supplied cosine values. Padding
uses one explicitly appended actual false node. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightPair
open Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] q1ShiftedSchurDeltaPrefix q1ShiftedSchurWeightPrefix
  booleanSignedExprProgram

def width (q : ℕ) : ℕ := max (q1ShiftedSchurWeightWidth q 0) (q1ShiftedSchurWeightWidth q 1)

def secondSource (N n q : ℕ) : Fin (6*(q+2)) →
    Fin (q1NodalGreenInputWidth n+(q1ShiftedSchurWeightPrefix N n q 0).nodes) :=
  fun j => Fin.castLE (by
    unfold q1ShiftedSchurWeightPrefix
    change q1NodalGreenInputWidth n+(q1ShiftedSchurDeltaPrefix N n q).nodes ≤
      q1NodalGreenInputWidth n+((q1ShiftedSchurDeltaPrefix N n q).nodes+
        (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 0)).nodes)
    omega) (q1ShiftedSchurWeightSource N n q j)

def second (N n q : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n)
    (q1ShiftedSchurWeightWidth q 1+1) :=
  booleanDAGAppendWord (q1ShiftedSchurWeightPrefix N n q 0).graph
    (secondSource N n q)
    (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1))

def graph (N n q : ℕ) : BooleanDAG (q1NodalGreenInputWidth n) ((second N n q).nodes+1) :=
  (second N n q).graph.snoc (.constant false)

def zero (N n q : ℕ) :
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  ⟨q1NodalGreenInputWidth n+(second N n q).nodes,by omega⟩

def firstSelectors (N n q : ℕ) : Fin (q1ShiftedSchurWeightWidth q 0+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  fun j => Fin.castSucc (Fin.castLE (by
    change q1NodalGreenInputWidth n+(q1ShiftedSchurWeightPrefix N n q 0).nodes ≤
      q1NodalGreenInputWidth n+((q1ShiftedSchurWeightPrefix N n q 0).nodes+
        (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).nodes)
    omega) ((q1ShiftedSchurWeightPrefix N n q 0).output j))

def secondSelectors (N n q : ℕ) : Fin (q1ShiftedSchurWeightWidth q 1+1) →
    Fin (q1NodalGreenInputWidth n+((second N n q).nodes+1)) :=
  fun j => Fin.castSucc ((second N n q).output j)

def program (N n q : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) (2*(width q+1)) :=
  let a := booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 0) (width q)
    (Nat.le_max_left _ _) (zero N n q) (firstSelectors N n q)
  let b := booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 1) (width q)
    (Nat.le_max_right _ _) (zero N n q) (secondSelectors N n q)
  ⟨(second N n q).nodes+1,graph N n q,
    (fun j => if hj : j.val<width q+1 then a ⟨j.val,hj⟩
      else b ⟨j.val-(width q+1),by have := j.isLt; omega⟩),zero N n q⟩

theorem nodes (N n q : ℕ) :
    (program N n q).nodes=(q1ShiftedSchurDeltaPrefix N n q).nodes+
      (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 0)).nodes+
      (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).nodes+1 := by
  unfold program second
  unfold q1ShiftedSchurWeightPrefix
  rfl

theorem zero_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (graph N n q) x (zero N n q)=false := by
  change booleanDAGValue ((second N n q).graph.snoc (.constant false)) x
    (Fin.last (q1NodalGreenInputWidth n+(second N n q).nodes))=false
  simp [booleanDAGValue,booleanNodeValue]

theorem first_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (graph N n q) x (firstSelectors N n q j)) =
      word (q1ShiftedSchurWeightPrefix N n q 0) x := by
  funext j
  dsimp only [graph,firstSelectors]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  unfold second
  exact boolean_dag_splice_prefix _ _ _ _ _

theorem second_source_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (q1ShiftedSchurWeightPrefix N n q 0).graph x
      (secondSource N n q j)) =
    (fun j => booleanDAGValue (q1ShiftedSchurDeltaPrefix N n q).graph x
      (q1ShiftedSchurWeightSource N n q j)) := by
  funext j
  unfold secondSource q1ShiftedSchurWeightPrefix
  exact boolean_dag_splice_prefix _ _ _ _ _

/-- The shared-root second word equals the pre-existing ACTUAL second-slot
producer word, before decoding or choosing any legal source label. -/
theorem second_word (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    word (second N n q) x=word (q1ShiftedSchurWeightPrefix N n q 1) x := by
  funext j
  have hnew := boolean_dag_splice_value (q1ShiftedSchurWeightPrefix N n q 0).graph
    (secondSource N n q) (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).graph
    x ((booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).output j)
  change word (second N n q) x j = _ at hnew
  have hold := boolean_dag_splice_value (q1ShiftedSchurDeltaPrefix N n q).graph
    (q1ShiftedSchurWeightSource N n q)
    (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).graph x
    ((booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).output j)
  have hold' : word (q1ShiftedSchurWeightPrefix N n q 1) x j =
      booleanDAGValue (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).graph
        (fun t => booleanDAGValue (q1ShiftedSchurDeltaPrefix N n q).graph x
          (q1ShiftedSchurWeightSource N n q t))
        ((booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).output j) := by
    unfold word q1ShiftedSchurWeightPrefix
    exact hold
  rw [second_source_value] at hnew
  exact hnew.trans hold'.symm

theorem second_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (fun j => booleanDAGValue (graph N n q) x (secondSelectors N n q j)) =
      word (q1ShiftedSchurWeightPrefix N n q 1) x := by
  funext j
  dsimp only [graph,secondSelectors]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  exact congrFun (second_word N n q x) j

/-- Public producer equality needs only its actual front output selectors;
the private cosine/alias source proof is reused transitively. -/
theorem prefix_decode_produced (N n q : ℕ) (s : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) :
    decode (q1ShiftedSchurWeightWidth q s) (word (q1ShiftedSchurWeightPrefix N n q s) x)=
      q1ShiftedSchurProducedWeight N n q s x := by
  have hword : (fun j : Fin (q1ShiftedSchurWeightWidth q s+1) =>
      q1ShiftedSchurWeightResult N n q s x ⟨j.val,by have := j.isLt; omega⟩) =
      word (q1ShiftedSchurWeightPrefix N n q s) x := by
    funext j
    dsimp only [q1ShiftedSchurWeightResult,q1ShiftedSchurWeightProgram]
    rw [dif_pos j.isLt]
    rfl
  unfold q1ShiftedSchurProducedWeight
  dsimp only
  rw [hword]
  rfl

def firstBits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (width q+1) :=
  fun j => word (program N n q) x ⟨j.val,by have := j.isLt; omega⟩

def secondBits (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (width q+1) :=
  fun j => word (program N n q) x ⟨width q+1+j.val,by have := j.isLt; omega⟩

theorem first_padded (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    firstBits N n q x = booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 0)
      (width q) (Nat.le_max_left _ _) false (word (q1ShiftedSchurWeightPrefix N n q 0) x) := by
  have h := eval_padTo (graph N n q) x (Nat.le_max_left (q1ShiftedSchurWeightWidth q 0)
    (q1ShiftedSchurWeightWidth q 1)) (zero N n q) (zero_value N n q x) (firstSelectors N n q)
  rw [first_value] at h
  calc
    _ = (fun j => booleanDAGValue (graph N n q) x
      (booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 0) (width q)
        (Nat.le_max_left _ _) (zero N n q) (firstSelectors N n q) j)) := by
      funext j
      dsimp only [firstBits,word,program]
      rw [dif_pos j.isLt]
    _ = _ := h

theorem second_padded (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    secondBits N n q x = booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 1)
      (width q) (Nat.le_max_right _ _) false (word (q1ShiftedSchurWeightPrefix N n q 1) x) := by
  have h := eval_padTo (graph N n q) x (Nat.le_max_right (q1ShiftedSchurWeightWidth q 0)
    (q1ShiftedSchurWeightWidth q 1)) (zero N n q) (zero_value N n q x) (secondSelectors N n q)
  rw [second_value] at h
  calc
    _ = (fun j => booleanDAGValue (graph N n q) x
      (booleanSignedWordPadTo (q1ShiftedSchurWeightWidth q 1) (width q)
        (Nat.le_max_right _ _) (zero N n q) (secondSelectors N n q) j)) := by
      funext j
      dsimp only [secondBits,word,program]
      rw [dif_neg (by have := j.isLt; omega)]
      simp only [Nat.add_sub_cancel_left]
    _ = _ := h

theorem produced_values (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    decode (width q) (firstBits N n q x)=q1ShiftedSchurProducedWeight N n q 0 x ∧
      decode (width q) (secondBits N n q x)=q1ShiftedSchurProducedWeight N n q 1 x := by
  constructor
  · rw [first_padded,padTo_value,prefix_decode_produced]
  · rw [second_padded,padTo_value,prefix_decode_produced]

/-- Original legal-label conclusion from the original actual primitive recipe,
not externally provided cosine or weight integers. -/
theorem literal_values (N : ℕ) [NeZero N] (k l : Fin N) (e : Fin 2) (q : ℕ) :
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    let x := q1NodalGreenInput N k l (0,e)
    decode (width q) (firstBits N N.size q x)=3*R*(R-Y)*(5*R+Y) ∧
      decode (width q) (secondBits N N.size q x)=(R+2*Y)^2*(R-X) := by
  have hp := produced_values N N.size q (q1NodalGreenInput N k l (0,e))
  have h0 := (q1_shifted_schur_produced_literal_values N k l e q 0).1
  have h1 := (q1_shifted_schur_produced_literal_values N k l e q 1).1
  dsimp only at hp h0 h1 ⊢
  constructor
  · exact hp.1.trans (by simpa using h0)
  · exact hp.2.trans (by simpa using h1)

theorem resources (N n q : ℕ) :
    let p := program N n q
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length≤30*p.nodes+2*(width q+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length := by
  exact boolean_dag_resources (program N n q).graph (program N n q).output

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightPair
