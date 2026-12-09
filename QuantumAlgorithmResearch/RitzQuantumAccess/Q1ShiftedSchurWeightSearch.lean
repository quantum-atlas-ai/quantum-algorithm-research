import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightPair
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchInitialization
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurProbabilityStability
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

/-! Actual original-label weight graph, actual interval initializer and actual
static search loop in one BooleanDAG. There is no weight or endpoint input.
The remaining root-accuracy and angle-bank transport obligations are separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch
open Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

def program (N n qw b qe s : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n)
    (inputWidth (ShiftedSchurWeightPair.width qw) b) :=
  booleanDAGAppendWord (ShiftedSchurWeightPair.program N n qw).graph
    (ShiftedSchurWeightPair.program N n qw).output
    (searchProgram (ShiftedSchurWeightPair.width qw) b qe s)

def result (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    Reg (inputWidth (ShiftedSchurWeightPair.width qw) b) :=
  word (program N n qw b qe s) x

theorem value (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    result N n qw b qe s x =
      Nat.iterate (ShiftedSchurBracketStep.result (ShiftedSchurWeightPair.width qw) b qe) s
        (initializedFrame (ShiftedSchurWeightPair.width qw) b
          (word (ShiftedSchurWeightPair.program N n qw) x)) := by
  have hs : result N n qw b qe s x = searchValue (ShiftedSchurWeightPair.width qw) b qe s
      (word (ShiftedSchurWeightPair.program N n qw) x) := by
    funext j
    exact boolean_dag_splice_value (ShiftedSchurWeightPair.program N n qw).graph
      (ShiftedSchurWeightPair.program N n qw).output
      (searchProgram (ShiftedSchurWeightPair.width qw) b qe s).graph x
      ((searchProgram (ShiftedSchurWeightPair.width qw) b qe s).output j)
  rw [hs,search_value]

theorem nodes (N n qw b qe s : ℕ) :
    (program N n qw b qe s).nodes = (ShiftedSchurWeightPair.program N n qw).nodes+3+
      s*(ShiftedSchurBracketStep.program (ShiftedSchurWeightPair.width qw) b qe).nodes := by
  change (ShiftedSchurWeightPair.program N n qw).nodes+
    (searchProgram (ShiftedSchurWeightPair.width qw) b qe s).nodes = _
  rw [search_nodes]
  omega

theorem weight_bits (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (j : Fin (weightInputWidth (ShiftedSchurWeightPair.width qw))) :
    result N n qw b qe s x
      ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth,inputWidth] at *; omega⟩ =
      word (ShiftedSchurWeightPair.program N n qw) x j := by
  rw [value,←loopValue_iterate]
  exact (loop_weight_bits (ShiftedSchurWeightPair.width qw) b qe s
    (initializedFrame (ShiftedSchurWeightPair.width qw) b
      (word (ShiftedSchurWeightPair.program N n qw) x)) j).trans
    (initialized_weight_bits (ShiftedSchurWeightPair.width qw) b
      (word (ShiftedSchurWeightPair.program N n qw) x) j)

/-- The two signed words in the actual FINAL search frame are the actual
original cosine/alias producer's weights, with full signs and padding retained. -/
theorem produced_weights (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    originalWeight (ShiftedSchurWeightPair.width qw) b (result N n qw b qe s x) 0 =
      q1ShiftedSchurProducedWeight N n qw 0 x ∧
    originalWeight (ShiftedSchurWeightPair.width qw) b (result N n qw b qe s x) 1 =
      q1ShiftedSchurProducedWeight N n qw 1 x := by
  have h0 : originalWeightBits (ShiftedSchurWeightPair.width qw) b
      (result N n qw b qe s x) 0 = ShiftedSchurWeightPair.firstBits N n qw x := by
    funext j
    simpa only [originalWeightBits,ShiftedSchurWeightPair.firstBits,Fin.val_zero,
      Nat.zero_mul,Nat.zero_add] using weight_bits N n qw b qe s x
        ⟨j.val,by have := j.isLt; dsimp only [weightInputWidth]; omega⟩
  have h1 : originalWeightBits (ShiftedSchurWeightPair.width qw) b
      (result N n qw b qe s x) 1 = ShiftedSchurWeightPair.secondBits N n qw x := by
    funext j
    simpa only [originalWeightBits,ShiftedSchurWeightPair.secondBits,Fin.val_one,
      Nat.one_mul] using weight_bits N n qw b qe s x
        ⟨ShiftedSchurWeightPair.width qw+1+j.val,by
          have := j.isLt; dsimp only [weightInputWidth]; omega⟩
  dsimp only [originalWeight]
  rw [h0,h1]
  exact ShiftedSchurWeightPair.produced_values N n qw x

theorem resources (N n qw b qe s : ℕ) :
    let M := inputWidth (ShiftedSchurWeightPair.width qw) b
    let p := program N n qw b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧
      gs.length ≤ 30*((ShiftedSchurWeightPair.program N n qw).nodes+3+
        s*(ShiftedSchurBracketStep.program (ShiftedSchurWeightPair.width qw) b qe).nodes)+M ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length := by
  have h := boolean_dag_resources (program N n qw b qe s).graph (program N n qw b qe s).output
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  calc
    _ ≤ 30*(program N n qw b qe s).nodes+inputWidth (ShiftedSchurWeightPair.width qw) b := h.2.1
    _ = _ := by rw [nodes]

/-- One actual compute/copy/uncompute word, original frequency/alias inputs
preserved, arbitrary XOR target, and every internal node restored to zero. -/
theorem basis (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) :
    let I := q1NodalGreenInputWidth n
    let M := inputWidth (ShiftedSchurWeightPair.width qw) b
    let p := program N n qw b qe s
    Run (1 : Matrix (Reg (I+p.nodes+M)) (Reg (I+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput I p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput I p.nodes M x (fun j => y j ^^ result N n qw b qe s x j)) := by
  exact boolean_dag_basis (program N n qw b qe s).graph (program N n qw b qe s).output x y

/-- Even after the actual initialized search, the final weight words have
the original physical reference probability guarantee. This is not yet a
root-accuracy theorem about the final lower-endpoint word. -/
theorem actual_probability_error (n t b qe s : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let qw := 2*t+2*n+12
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let f := result (2^n) (2^n).size qw b qe s x
    let W0 : ℝ := (originalWeight (ShiftedSchurWeightPair.width qw) b f 0 : ℝ)
    let W2 : ℝ := (originalWeight (ShiftedSchurWeightPair.width qw) b f 1 : ℝ)
    let u := q1PeriodicCos (2^n) k
    let v := q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)
    let U := 3*(1-v)*(5+v)
    let V := (1+2*v)^2*(1-u)
    let eps := 2/(2:ℝ)^qw+1/(2:ℝ)^qw+1/(2:ℝ)^(qw+2)
    0<2*W0+W2 ∧ |2*W0/(2*W0+W2)-2*U/(2*U+V)|≤
      (11/2:ℝ)*((2^n:ℕ):ℝ)^2*eps := by
  have hw := produced_weights (2^n) (2^n).size (2*t+2*n+12) b qe s
    (q1NodalGreenInput (2^n) k l (0,e))
  have hp := q1_shifted_schur_actual_dyadic_probability_error n t k l e hne
  dsimp only at hp ⊢
  simpa only [hw.1,hw.2] using hp

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurWeightSearch
