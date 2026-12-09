import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketLoop
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/- Independent full-type strict consumers.
These consume the same actual spliced graph and its reversible compiler.
They assert neither initialized-bracket validity nor root/rotation accuracy. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.LoopTests
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

private theorem expected_loopValue_iterate : ∀ (w b qe s : ℕ)
    (x : Reg (inputWidth w b)),
    loopValue w b qe s x = Nat.iterate (result w b qe) s x := loopValue_iterate

private theorem expected_loop_resources : ∀ w b qe s : ℕ,
    let M := inputWidth w b
    let p := loop w b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧
      gs.length ≤ 30*(1+s*(program w b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := loop_resources

private theorem expected_loop_basis_iterate : ∀ (w b qe s : ℕ)
    (x y : Reg (inputWidth w b)),
    let M := inputWidth w b
    let p := loop w b qe s
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x
        (fun j => y j ^^ Nat.iterate (result w b qe) s x j)) := loop_basis_iterate

private theorem expected_loop_nodes : ∀ w b qe s : ℕ,
    (loop w b qe s).nodes = 1+s*(program w b qe).nodes := loop_nodes

private theorem expected_loop_width : ∀ w b qe s : ℕ,
    inputWidth w b+(loop w b qe s).nodes+inputWidth w b =
      2*inputWidth w b+1+s*(program w b qe).nodes := loop_width

private theorem expected_loop_weight_bits : ∀ (w b qe s : ℕ)
    (x : Reg (inputWidth w b)) (j : Fin (2*(w+1))),
    loopValue w b qe s x
      ⟨j.val,by have := j.isLt; dsimp only [inputWidth]; omega⟩ =
    x ⟨j.val,by have := j.isLt; dsimp only [inputWidth]; omega⟩ := loop_weight_bits

-- The empty loop is still the actual identity-output graph with one constant
-- node and an independent XOR target bank; the source is not overwritten.
example (w b qe : ℕ) (x y : Reg (inputWidth w b)) :
    let M := inputWidth w b
    let p := loop w b qe 0
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x (fun j => y j ^^ x j)) := by
  simpa only [Function.iterate_zero, id_eq] using loop_basis_iterate w b qe 0 x y

-- Even w=b=0 retains both sign bits. Raw negative-zero inputs and arbitrary
-- dirty output bits are covered by the same whole-loop compiler theorem.
example (qe s : ℕ) (y : Reg 2) :
    let x : Reg 2 := ![true,true]
    let p := loop 0 0 qe s
    Run (1 : Matrix (Reg (2+p.nodes+2)) (Reg (2+p.nodes+2)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x
        (fun j => y j ^^ Nat.iterate (result 0 0 qe) s x j)) :=
  loop_basis_iterate 0 0 qe s (![true,true] : Reg 2) y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.loopValue_iterate
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.loop_resources
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.loop_basis_iterate
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.loop_nodes
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.loop_weight_bits
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.LoopTests
