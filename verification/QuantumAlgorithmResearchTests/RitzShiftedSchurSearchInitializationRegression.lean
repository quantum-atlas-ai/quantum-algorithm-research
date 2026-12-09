import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchInitialization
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

/- Independent exact-type strict consumers.
Raw inputs contain only signed weights. These consume the actual two-constant
initializer and its splice to the actual loop; no supplied endpoints enter.
Probability/root accuracy and original-label weight graph wiring are separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.InitializationTests
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

private theorem expected_initialization_zero : ∀ (w : ℕ)
    (x : Reg (weightInputWidth w)),
    booleanDAGValue (initializationGraph w) x
      ⟨weightInputWidth w,by omega⟩=false := initializationGraph_zero

private theorem expected_initialization_one : ∀ (w : ℕ)
    (x : Reg (weightInputWidth w)),
    booleanDAGValue (initializationGraph w) x
      ⟨weightInputWidth w+1,by omega⟩=true := initializationGraph_one

private theorem expected_initializer_value : ∀ (w b : ℕ)
    (x : Reg (weightInputWidth w)),
    word (initializer w b) x=initializedFrame w b x := initializer_value

private theorem expected_initialized_weight_bits : ∀ (w b : ℕ)
    (x : Reg (weightInputWidth w)) (j : Fin (weightInputWidth w)),
    initializedFrame w b x
      ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth,inputWidth] at *; omega⟩ =
      x j := initialized_weight_bits

private theorem expected_initialized_lower_value : ∀ (w b : ℕ)
    (x : Reg (weightInputWidth w)),
    booleanWordLSBValue b (lowerInput w b (initializedFrame w b x))=0 :=
  initialized_lower_value

-- A nonempty endpoint word is required to represent the initial upper bound.
private theorem expected_initialized_upper_value : ∀ (w b : ℕ)
    (_hb : 1≤b) (x : Reg (weightInputWidth w)),
    booleanWordLSBValue b (upperInput w b (initializedFrame w b x))=2^(b-1) :=
  initialized_upper_value

private theorem expected_initialized_upper_bits : ∀ (w b : ℕ)
    (x : Reg (weightInputWidth w)),
    upperInput w b (initializedFrame w b x) =
      (fun j => decide (j.val+1=b)) := initialized_upper_bits

private theorem expected_search_value : ∀ (w b qe s : ℕ)
    (x : Reg (weightInputWidth w)),
    searchValue w b qe s x =
      Nat.iterate (result w b qe) s (initializedFrame w b x) := search_value

private theorem expected_search_nodes : ∀ w b qe s : ℕ,
    (searchProgram w b qe s).nodes=3+s*(program w b qe).nodes := search_nodes

private theorem expected_search_resources : ∀ w b qe s : ℕ,
    let M := inputWidth w b
    let p := searchProgram w b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length≤30*(3+s*(program w b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := search_resources

private theorem expected_search_basis : ∀ (w b qe s : ℕ)
    (x : Reg (weightInputWidth w)) (y : Reg (inputWidth w b)),
    let W := weightInputWidth w
    let M := inputWidth w b
    let p := searchProgram w b qe s
    Run (1 : Matrix (Reg (W+p.nodes+M)) (Reg (W+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput W p.nodes M x
        (fun j => y j ^^ searchValue w b qe s x j)) := search_basis

private theorem expected_search_weight_bits : ∀ (w b qe s : ℕ)
    (x : Reg (weightInputWidth w)) (j : Fin (weightInputWidth w)),
    searchValue w b qe s x
      ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth,inputWidth] at *; omega⟩ =
      x j := search_weight_bits

-- No iteration: actual initializer output, with both real constant nodes and
-- the loop's real seed node still charged in search_nodes.
example (w b qe : ℕ) (x : Reg (weightInputWidth w)) :
    searchValue w b qe 0 x=initializedFrame w b x := by
  simpa only [Function.iterate_zero_apply] using search_value w b qe 0 x

-- b=1 has upper endpoint 1, not zero or an unrepresentable extra bit.
example (w : ℕ) (x : Reg (weightInputWidth w)) :
    booleanWordLSBValue 1 (upperInput w 1 (initializedFrame w 1 x))=1 := by
  simpa only [Nat.sub_self,pow_zero] using initialized_upper_value w 1 (by omega) x

-- Empty magnitudes and endpoints retain both signed raw weight sign bits.
-- This checks arbitrary iteration counts and arbitrary dirty output targets.
example (qe s : ℕ) (y : Reg 2) :
    let x : Reg 2 := ![true,true]
    let p := searchProgram 0 0 qe s
    Run (1 : Matrix (Reg (2+p.nodes+2)) (Reg (2+p.nodes+2)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 2 p.nodes 2 x
        (fun j => y j ^^ searchValue 0 0 qe s x j)) :=
  search_basis 0 0 qe s (![true,true] : Reg 2) y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.initializer_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.initialized_upper_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.search_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.search_resources
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.search_basis
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep.InitializationTests
