import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! A shared construction of the original root graph. Intermediate words are
bound once and their selectors close over those same values. The equalities
below concern complete typed objects, including graph, outputs and constants;
they are not merely Boolean-value or node-count statements. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredRootConstruction
set_option autoImplicit false

def mul (w : ℕ) : BooleanDAGWord (2*w) (2*w) :=
  let p := booleanWordMulProgram w
  ⟨p.nodes,p.graph,(fun j => p.output ⟨j.val,by have := j.isLt; omega⟩),p.zero⟩

theorem mul_eq (w : ℕ) : mul w=booleanRootMul w := rfl

def round (w i : ℕ) (p : BooleanDAGRootState w i) : BooleanDAGRootState w (i+1) :=
  let candidate := Fin.cons p.one p.output
  let square := booleanDAGAppendWord p.graph
    (booleanRootPair (i+1) candidate candidate) (mul (i+1))
  let u := booleanRootProductWidth w i
  let squarePad : Fin u → Fin (2*w+square.nodes) := fun j =>
    if hj : j.val < 2*(i+1) then square.output ⟨j.val,hj⟩
    else Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) p.zero
  let divisorPad : Fin u → Fin (2*w+square.nodes) := fun j =>
    if hj : j.val < w then ⟨w+j.val,by omega⟩
    else Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) p.zero
  let product := booleanDAGAppendWord square.graph
    (booleanRootPair u squarePad divisorPad) (mul u)
  let c := booleanRootCompareWidth w i
  let lift : Fin (2*w+p.nodes) → Fin (2*w+product.nodes) := Fin.castLE (by
    change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
      (booleanWordMulProgram u).nodes)
    omega)
  let productPad : Fin c → Fin (2*w+product.nodes) := fun j =>
    if hj : j.val < 2*u then product.output ⟨j.val,hj⟩ else lift p.zero
  let targetPad : Fin c → Fin (2*w+product.nodes) := fun j =>
    if hj : 2*(i+1) ≤ j.val ∧ j.val < 2*(i+1)+w then ⟨j.val-2*(i+1),by omega⟩
    else lift p.zero
  let source := booleanRootPair c targetPad productPad
  let n := 7*c+1+3*c+1
  let graph := booleanDAGSplice product.graph source (booleanWordCondSubDAG c)
  let finalLift : Fin (2*w+p.nodes) → Fin (2*w+(product.nodes+n)) :=
    fun j => Fin.castLE (by omega) (lift j)
  ⟨product.nodes+n,graph,
    Fin.cons (booleanSpliceSource source (booleanWordCondSubSelect c (Fin.last c)))
      (fun j => finalLift (p.output j)),finalLift p.zero,finalLift p.one⟩

theorem round_eq (w i : ℕ) (p : BooleanDAGRootState w i) :
    round w i p=booleanRootRound w i p := rfl

def buildPrefix (w : ℕ) : (b : ℕ) → BooleanDAGRootState w b
  | 0 => booleanRootStart w
  | b+1 => round w b (buildPrefix w b)

theorem prefix_eq (w b : ℕ) : buildPrefix w b=booleanRootPrefix w b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [buildPrefix,booleanRootPrefix,ih,round_eq]

def program (w b : ℕ) : BooleanDAGWord (2*w) b :=
  let p := buildPrefix w b
  ⟨p.nodes,p.graph,p.output,p.zero⟩

theorem program_eq (w b : ℕ) : program w b=booleanRootProgram w b := by
  exact congrArg (fun p : BooleanDAGRootState w b =>
    (⟨p.nodes,p.graph,p.output,p.zero⟩ : BooleanDAGWord (2*w) b)) (prefix_eq w b)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredRootConstruction
