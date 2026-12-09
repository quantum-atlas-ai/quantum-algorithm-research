import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepMux
import Mathlib.Logic.Function.Iterate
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

/-! Actual static composition of the SAME actual bracket
step graph. This module does not initialize a legal search interval or assert
the noisy bisection invariant. The input/output frame stays M throughout.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

/-- Static unrolling: the previous actual output selectors feed the next
actual step graph. No value-specification circuit or supplied arithmetic
intermediate is used in this construction. -/
def loop (w b qe : ℕ) : ℕ →
    BooleanDAGWord (inputWidth w b) (inputWidth w b)
  | 0 => initial w b
  | s+1 =>
    let p := loop w b qe s
    booleanDAGAppendWord p.graph p.output (program w b qe)

def loopValue (w b qe s : ℕ) (x : Reg (inputWidth w b)) : Reg (inputWidth w b) :=
  word (loop w b qe s) x

theorem loop_nodes_zero (w b qe : ℕ) : (loop w b qe 0).nodes=1 := rfl

theorem loop_nodes_succ (w b qe s : ℕ) :
    (loop w b qe (s+1)).nodes=(loop w b qe s).nodes+(program w b qe).nodes := rfl

theorem loop_nodes (w b qe s : ℕ) :
    (loop w b qe s).nodes=1+s*(program w b qe).nodes := by
  induction s with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using loop_nodes_zero w b qe
  | succ s ih =>
    rw [loop_nodes_succ,ih,Nat.succ_mul]
    omega

theorem loopValue_zero (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    loopValue w b qe 0 x=x := by
  funext j
  exact initial_word w b x j

/-- Direct readback of the appended ACTUAL step graph. -/
theorem loopValue_succ (w b qe s : ℕ) (x : Reg (inputWidth w b)) :
    loopValue w b qe (s+1) x=result w b qe (loopValue w b qe s x) := by
  funext j
  change booleanDAGValue
      (booleanDAGAppendWord (loop w b qe s).graph (loop w b qe s).output
        (program w b qe)).graph x
      ((booleanDAGAppendWord (loop w b qe s).graph (loop w b qe s).output
        (program w b qe)).output j) = _
  exact boolean_dag_splice_value (loop w b qe s).graph (loop w b qe s).output
    (program w b qe).graph x ((program w b qe).output j)

/-- Full original-input readback: exactly s iterations of the proven actual
one-step result, for arbitrary raw signed weights and endpoint words. -/
theorem loopValue_iterate (w b qe s : ℕ) (x : Reg (inputWidth w b)) :
    loopValue w b qe s x=Nat.iterate (result w b qe) s x := by
  induction s with
  | zero => exact loopValue_zero w b qe x
  | succ s ih =>
    rw [loopValue_succ,ih,Function.iterate_succ_apply']

theorem loop_weight_bits (w b qe s : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (2*(w+1))) :
    loopValue w b qe s x ⟨j.val,by have := j.isLt; dsimp only [inputWidth]; omega⟩ =
      x ⟨j.val,by have := j.isLt; dsimp only [inputWidth]; omega⟩ := by
  induction s with
  | zero => rw [loopValue_zero]
  | succ s ih =>
    rw [loopValue_succ]
    exact (result_weight w b qe (loopValue w b qe s x) j).trans ih

/-- Complete actual gate contract with the literal, exact s-fold node cost.
This already charges the generic compiler's compute/copy/adjoint cleanup.
It does not pay for preparing weights or initializing an interval. -/
theorem loop_resources (w b qe s : ℕ) :
    let M := inputWidth w b
    let p := loop w b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧
      gs.length≤30*(1+s*(program w b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := by
  have h := boolean_dag_resources (loop w b qe s).graph (loop w b qe s).output
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  calc
    _ ≤ 30*(loop w b qe s).nodes+inputWidth w b := h.2.1
    _ = _ := by rw [loop_nodes]

theorem loop_width (w b qe s : ℕ) :
    inputWidth w b+(loop w b qe s).nodes+inputWidth w b =
      2*inputWidth w b+1+s*(program w b qe).nodes := by
  rw [loop_nodes]
  omega

/-- Same actual circuit, arbitrary target word y, exact scratch cleanup. -/
theorem loop_basis (w b qe s : ℕ) (x y : Reg (inputWidth w b)) :
    let M := inputWidth w b
    let p := loop w b qe s
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x
        (fun j => y j ^^ loopValue w b qe s x j)) := by
  exact boolean_dag_basis (loop w b qe s).graph (loop w b qe s).output x y

/-- Actual reversible execution consumes the full mathematical iteration
readback; the repeated step is not merely an abstract callable function. -/
theorem loop_basis_iterate (w b qe s : ℕ) (x y : Reg (inputWidth w b)) :
    let M := inputWidth w b
    let p := loop w b qe s
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x
        (fun j => y j ^^ Nat.iterate (result w b qe) s x j)) := by
  have h := loop_basis w b qe s x y
  rw [loopValue_iterate] at h
  exact h

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
