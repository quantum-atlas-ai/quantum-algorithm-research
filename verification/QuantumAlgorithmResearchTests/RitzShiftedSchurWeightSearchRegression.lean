import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightSearch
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

/- Independent complete-type consumers.
The same original-input graph produces both weights, initializes endpoints,
and runs the actual search. No weight/endpoint/value promise is an input.
Root accuracy and the joint search-to-PREP transport remain separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.Tests
open Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

private theorem expected_pair_nodes : ∀ N n q : ℕ,
    (ShiftedSchurWeightPair.program N n q).nodes =
      (q1ShiftedSchurDeltaPrefix N n q).nodes+
      (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 0)).nodes+
      (booleanSignedExprProgram (q+1) (q1ShiftedSchurWeightExpr q 1)).nodes+1 :=
  ShiftedSchurWeightPair.nodes

private theorem expected_pair_produced_values : ∀ (N n q : ℕ)
    (x : Reg (q1NodalGreenInputWidth n)),
    decode (ShiftedSchurWeightPair.width q) (ShiftedSchurWeightPair.firstBits N n q x) =
      q1ShiftedSchurProducedWeight N n q 0 x ∧
    decode (ShiftedSchurWeightPair.width q) (ShiftedSchurWeightPair.secondBits N n q x) =
      q1ShiftedSchurProducedWeight N n q 1 x := ShiftedSchurWeightPair.produced_values

private theorem expected_value : ∀ (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n)),
    ShiftedSchurWeightSearch.result N n qw b qe s x =
      Nat.iterate (ShiftedSchurBracketStep.result (ShiftedSchurWeightPair.width qw) b qe) s
        (initializedFrame (ShiftedSchurWeightPair.width qw) b
          (word (ShiftedSchurWeightPair.program N n qw) x)) := ShiftedSchurWeightSearch.value

private theorem expected_produced_weights : ∀ (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n)),
    originalWeight (ShiftedSchurWeightPair.width qw) b
      (ShiftedSchurWeightSearch.result N n qw b qe s x) 0 =
      q1ShiftedSchurProducedWeight N n qw 0 x ∧
    originalWeight (ShiftedSchurWeightPair.width qw) b
      (ShiftedSchurWeightSearch.result N n qw b qe s x) 1 =
      q1ShiftedSchurProducedWeight N n qw 1 x := ShiftedSchurWeightSearch.produced_weights

private theorem expected_resources : ∀ N n qw b qe s : ℕ,
    let M := inputWidth (ShiftedSchurWeightPair.width qw) b
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧
      gs.length ≤ 30*((ShiftedSchurWeightPair.program N n qw).nodes+3+
        s*(ShiftedSchurBracketStep.program (ShiftedSchurWeightPair.width qw) b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length :=
  ShiftedSchurWeightSearch.resources

private theorem expected_basis : ∀ (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)),
    let I := q1NodalGreenInputWidth n
    let M := inputWidth (ShiftedSchurWeightPair.width qw) b
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    Run (1 : Matrix (Reg (I+p.nodes+M)) (Reg (I+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput I p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput I p.nodes M x
        (fun j => y j ^^ ShiftedSchurWeightSearch.result N n qw b qe s x j)) :=
  ShiftedSchurWeightSearch.basis

-- This measures the retained final weight ratio. It intentionally permits
-- arbitrary b, qe and s; it does not assert accuracy of the lower-angle word.
private theorem expected_actual_probability_error : ∀ (n t b qe s : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (_hne : q1AliasIndex (2^n) e l≠0),
    let qw := 2*t+2*n+12
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let f := ShiftedSchurWeightSearch.result (2^n) (2^n).size qw b qe s x
    let W0 : ℝ := (originalWeight (ShiftedSchurWeightPair.width qw) b f 0 : ℝ)
    let W2 : ℝ := (originalWeight (ShiftedSchurWeightPair.width qw) b f 1 : ℝ)
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let U := 3*(1-v)*(5+v)
    let V := (1+2*v)^2*(1-u)
    let eps := 2/(2:ℝ)^qw+1/(2:ℝ)^qw+1/(2:ℝ)^(qw+2)
    0<2*W0+W2 ∧ |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤
      (11/2:ℝ)*((2^n:ℕ):ℝ)^2*eps := ShiftedSchurWeightSearch.actual_probability_error

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.actual_probability_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightPair.nodes
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightPair.produced_values
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.produced_weights
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.resources
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.basis
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch.Tests
