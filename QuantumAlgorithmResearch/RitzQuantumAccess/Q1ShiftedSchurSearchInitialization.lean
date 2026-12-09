import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketLoop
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

/-! Actual actual two-node search initialization followed
by the actual static loop. Raw input consists ONLY of the two signed weight
words. No initialized endpoints or supplied cosine/comparison values enter.
Original-label weight production is a subsequent explicit graph splice.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

def weightInputWidth (w : ℕ) : ℕ := 2*(w+1)

def initializationGraph (w : ℕ) : BooleanDAG (weightInputWidth w) 2 :=
  (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.snoc .nil (.constant false)).snoc (.constant true)

def initializedFrame (w b : ℕ) (x : Reg (weightInputWidth w)) : Reg (inputWidth w b) :=
  fun j => if hj : j.val<weightInputWidth w then x ⟨j.val,hj⟩
    else if _hlo : j.val<weightInputWidth w+b then false
    else if j.val-(weightInputWidth w+b)+1=b then true else false

/-- For b=0 the endpoint words are empty; this is a total data constructor.
The upper endpoint theorem requires b>=1. -/
def initializer (w b : ℕ) : BooleanDAGWord (weightInputWidth w) (inputWidth w b) :=
  let W := weightInputWidth w
  let z : Fin (W+2) := ⟨W,by omega⟩
  let o : Fin (W+2) := ⟨W+1,by omega⟩
  ⟨2,initializationGraph w,
    (fun j => if hj : j.val<W then ⟨j.val,by omega⟩
      else if hlo : j.val<W+b then z
      else if j.val-(W+b)+1=b then o else z),z⟩

theorem initializationGraph_input (w : ℕ) (x : Reg (weightInputWidth w))
    (j : Fin (weightInputWidth w)) :
    booleanDAGValue (initializationGraph w) x
      ⟨j.val,by have := j.isLt; omega⟩=x j := by
  change booleanDAGValue ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.snoc .nil (.constant false)).snoc (.constant true)) x
    j.castSucc.castSucc=x j
  simp [booleanDAGValue]

theorem initializationGraph_zero (w : ℕ) (x : Reg (weightInputWidth w)) :
    booleanDAGValue (initializationGraph w) x ⟨weightInputWidth w,by omega⟩=false := by
  change booleanDAGValue ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.snoc .nil (.constant false)).snoc (.constant true)) x
    (Fin.castSucc (Fin.last (weightInputWidth w)))=false
  simp [booleanDAGValue,booleanNodeValue]

theorem initializationGraph_one (w : ℕ) (x : Reg (weightInputWidth w)) :
    booleanDAGValue (initializationGraph w) x ⟨weightInputWidth w+1,by omega⟩=true := by
  change booleanDAGValue ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.snoc .nil (.constant false)).snoc (.constant true)) x
    (Fin.last (weightInputWidth w+1))=true
  simp [booleanDAGValue,booleanNodeValue]

theorem initializer_value (w b : ℕ) (x : Reg (weightInputWidth w)) :
    word (initializer w b) x=initializedFrame w b x := by
  funext j
  dsimp only [word,initializer,initializedFrame]
  split_ifs with hj hlo hbit
  · exact initializationGraph_input w x ⟨j.val,hj⟩
  · exact initializationGraph_zero w x
  · exact initializationGraph_one w x
  · exact initializationGraph_zero w x

theorem initialized_weight_bits (w b : ℕ) (x : Reg (weightInputWidth w))
    (j : Fin (weightInputWidth w)) :
    initializedFrame w b x ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth,inputWidth] at *; omega⟩=x j := by
  dsimp only [initializedFrame]
  rw [dif_pos j.isLt]

theorem initialized_lower_bits (w b : ℕ) (x : Reg (weightInputWidth w)) :
    lowerInput w b (initializedFrame w b x)=(fun _ => false) := by
  funext j
  have hj := j.isLt
  dsimp only [lowerInput,initializedFrame,weightInputWidth]
  rw [dif_neg (by omega),dif_pos (by omega)]

theorem initialized_upper_bits (w b : ℕ) (x : Reg (weightInputWidth w)) :
    upperInput w b (initializedFrame w b x)=(fun j => decide (j.val+1=b)) := by
  funext j
  have hj := j.isLt
  dsimp only [upperInput,initializedFrame,weightInputWidth]
  rw [dif_neg (by omega),dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]
  by_cases he : j.val+1=b <;> simp [he]

theorem initialized_lower_value (w b : ℕ) (x : Reg (weightInputWidth w)) :
    booleanWordLSBValue b (lowerInput w b (initializedFrame w b x))=0 := by
  rw [initialized_lower_bits,boolean_word_lsb_value]
  simp

theorem initialized_upper_value (w b : ℕ) (hb : 1≤b)
    (x : Reg (weightInputWidth w)) :
    booleanWordLSBValue b (upperInput w b (initializedFrame w b x))=2^(b-1) := by
  rw [initialized_upper_bits,boolean_word_lsb_value]
  let k : Fin b := ⟨b-1,by omega⟩
  rw [Finset.sum_eq_single k]
  · have hk : k.val+1=b := by dsimp only [k]; omega
    simp [hk,k]
  · intro j _ hj
    have hne : j.val+1≠b := by
      intro he
      apply hj
      apply Fin.ext
      dsimp only [k]
      omega
    simp [hne]
  · simp

/-- Actual initialized graph spliced to actual loop, not a value factory. -/
def searchProgram (w b qe s : ℕ) :
    BooleanDAGWord (weightInputWidth w) (inputWidth w b) :=
  booleanDAGAppendWord (initializer w b).graph (initializer w b).output (loop w b qe s)

def searchValue (w b qe s : ℕ) (x : Reg (weightInputWidth w)) : Reg (inputWidth w b) :=
  word (searchProgram w b qe s) x

theorem search_nodes (w b qe s : ℕ) :
    (searchProgram w b qe s).nodes=3+s*(program w b qe).nodes := by
  change 2+(loop w b qe s).nodes=3+s*(program w b qe).nodes
  rw [loop_nodes]
  omega

theorem search_value (w b qe s : ℕ) (x : Reg (weightInputWidth w)) :
    searchValue w b qe s x=
      Nat.iterate (result w b qe) s (initializedFrame w b x) := by
  have hs : searchValue w b qe s x =
      loopValue w b qe s (word (initializer w b) x) := by
    funext j
    exact boolean_dag_splice_value (initializer w b).graph (initializer w b).output
      (loop w b qe s).graph x ((loop w b qe s).output j)
  rw [hs,initializer_value,loopValue_iterate]

theorem search_weight_bits (w b qe s : ℕ) (x : Reg (weightInputWidth w))
    (j : Fin (weightInputWidth w)) :
    searchValue w b qe s x
      ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth,inputWidth] at *; omega⟩=x j := by
  have hs : searchValue w b qe s x = loopValue w b qe s (initializedFrame w b x) := by
    rw [search_value,loopValue_iterate]
  rw [hs]
  exact (loop_weight_bits w b qe s (initializedFrame w b x) j).trans
    (initialized_weight_bits w b x j)

theorem search_resources (w b qe s : ℕ) :
    let M := inputWidth w b
    let p := searchProgram w b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length≤30*(3+s*(program w b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := by
  have h := boolean_dag_resources (searchProgram w b qe s).graph (searchProgram w b qe s).output
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  calc
    _ ≤ 30*(searchProgram w b qe s).nodes+inputWidth w b := h.2.1
    _ = _ := by rw [search_nodes]

theorem search_width (w b qe s : ℕ) :
    weightInputWidth w+(searchProgram w b qe s).nodes+inputWidth w b =
      weightInputWidth w+inputWidth w b+3+s*(program w b qe).nodes := by
  rw [search_nodes]
  omega

theorem search_basis (w b qe s : ℕ) (x : Reg (weightInputWidth w)) (y : Reg (inputWidth w b)) :
    let W := weightInputWidth w
    let M := inputWidth w b
    let p := searchProgram w b qe s
    Run (1 : Matrix (Reg (W+p.nodes+M)) (Reg (W+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes M x
        (fun j => y j ^^ searchValue w b qe s x j)) := by
  exact boolean_dag_basis (searchProgram w b qe s).graph (searchProgram w b qe s).output x y

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
