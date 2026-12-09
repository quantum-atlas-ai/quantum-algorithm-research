import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepData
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

/- Independent strict consumer, formalized independently. These contracts
certify actual graph nodes/resources/reversible raw basis semantics only.
The companion BracketResultRegression consumes the arithmetic readback for
these same outputs. Valid-bracket iteration and full PREP remain open. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.Tests
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

private theorem expected_nodes : ∀ w b qe : ℕ,
    (program w b qe).nodes =
      (q1CosWordProgram (2^b) (2^b).size qe).nodes+
      (booleanSignedExprProgram (arithmeticWidth w qe) (differenceExpr qe)).nodes+
      3*expressionWidth w qe+11*b+8 := nodes

private theorem expected_resources : ∀ w b qe : ℕ,
    let p := program w b qe
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length ≤ 30*p.nodes+inputWidth w b ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := resources

private theorem expected_basis : ∀ (w b qe : ℕ) (x y : Reg (inputWidth w b)),
    let M := inputWidth w b
    let p := program w b qe
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x (fun j => y j ^^ result w b qe x j)) := basis

-- Empty magnitudes still retain two physical sign bits, including negative
-- zero; b0 has no endpoint bits. The actual kernel is total on these raw bits.
example : inputWidth 0 0=2 := rfl
example : inputWidth 3 0=8 := rfl

example (qe : ℕ) (x y : Reg 2) :
    let p := program 0 0 qe
    Run (1 : Matrix (Reg (2+p.nodes+2)) (Reg (2+p.nodes+2)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x (fun j => y j ^^ result 0 0 qe x j)) :=
  basis 0 0 qe x y

-- Both physical sign bits are true. No numeric nonnegative/encoding promise
-- is needed to certify the complete actual basis run and clean graph work.
example (qe : ℕ) (y : Reg 2) :
    let x : Reg 2 := ![true,true]
    let p := program 0 0 qe
    Run (1 : Matrix (Reg (2+p.nodes+2)) (Reg (2+p.nodes+2)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x (fun j => y j ^^ result 0 0 qe x j)) :=
  basis 0 0 qe (![true,true] : Reg 2) y

-- b0 with nonempty signed weights, arbitrary input signs and dirty outputs.
example (qe : ℕ) (x y : Reg 8) :
    let p := program 3 0 qe
    Run (1 : Matrix (Reg (8+p.nodes+8)) (Reg (8+p.nodes+8)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 8 p.nodes 8 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 8 p.nodes 8 x (fun j => y j ^^ result 3 0 qe x j)) :=
  basis 3 0 qe x y

-- w0, nonempty endpoints: resource statement still concerns this same graph.
example (b qe : ℕ) :
    let p := program 0 b qe
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length ≤ 30*p.nodes+inputWidth 0 b ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length :=
  resources 0 b qe

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.nodes
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.resources
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.basis
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.Tests
