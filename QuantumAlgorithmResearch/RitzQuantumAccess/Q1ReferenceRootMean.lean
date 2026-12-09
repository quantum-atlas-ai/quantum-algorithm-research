import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootRun
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! bounded actual root/threshold/paid mean candidate.
The threshold is the SAME source/root graph with new output selectors only:
its actual true node followed by the actual root LSB bits in reverse order.
No correct-threshold, correct-Num/Den or correct-root premise is supplied.

The full unitary retains its complete failure work. Only its successful
clean-frame corner is the displayed diagonal. Invalid transverse aliases
remain unmasked: total legality is not a zero-shift mean interpretation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootMean
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootArguments.program
  q1CosWordProgram booleanSignedExprProgram q1AngleCosineNumerator q1ShiftedSchurProducedWeight

/-- Reuse the actual root gadget's true node; no additional constant gate,
external bit preparation or separate root argument bank is introduced. -/
def one (N n q bits : ℕ) :
    Fin (q1NodalGreenInputWidth n+(ShiftedSchurReferenceRootRun.program N n q bits).nodes) :=
  booleanSpliceSource (ShiftedSchurReferenceRootArguments.program N n q).output
    (booleanRootPrefix (ShiftedSchurReferenceRootArguments.width q) bits).one

def program (N n q bits : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) (bits+1) :=
  let p := ShiftedSchurReferenceRootRun.program N n q bits
  ⟨p.nodes,p.graph,Fin.cons (one N n q bits) (fun j => p.output (Fin.rev j)),p.zero⟩

private theorem one_value (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (ShiftedSchurReferenceRootRun.program N n q bits).graph x (one N n q bits)=true := by
  have hs := boolean_dag_splice_value
    (ShiftedSchurReferenceRootArguments.program N n q).graph
    (ShiftedSchurReferenceRootArguments.program N n q).output
    (booleanRootPrefix (ShiftedSchurReferenceRootArguments.width q) bits).graph x
    ((booleanRootPrefix (ShiftedSchurReferenceRootArguments.width q) bits).one)
  have hc := (boolean_root_constants (ShiftedSchurReferenceRootArguments.width q) bits
    (ShiftedSchurReferenceRootRun.argumentWord N n q x)).2
  exact hs.trans hc

attribute [local irreducible] ShiftedSchurReferenceRootRun.program

theorem produced_word (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    q1ComputedMeanWord (program N n q bits) x =
      Fin.cons true (fun j : Fin bits => ShiftedSchurReferenceRootRun.result N n q bits x (Fin.rev j)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change booleanDAGValue (ShiftedSchurReferenceRootRun.program N n q bits).graph x
        (one N n q bits)=true
    exact one_value N n q bits x
  · change booleanDAGValue (ShiftedSchurReferenceRootRun.program N n q bits).graph x
        ((ShiftedSchurReferenceRootRun.program N n q bits).output (Fin.rev i)) =
      ShiftedSchurReferenceRootRun.result N n q bits x (Fin.rev i)
    rfl

/-- The comparator's ACTUAL MSB word is the half-offset 2^bits+r, with r
decoded from the actual fractional root output. Reversal is essential. -/
theorem threshold_value (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    (bitVecEquiv (bits+1) (q1ComputedMeanWord (program N n q bits) x)).val =
      2^bits+booleanWordLSBValue bits (ShiftedSchurReferenceRootRun.result N n q bits x) := by
  rw [produced_word,bitVecEquiv_cons_val]
  change 1*2^bits+booleanWordLSBValue bits
      (ShiftedSchurReferenceRootRun.result N n q bits x) =
    2^bits+booleanWordLSBValue bits (ShiftedSchurReferenceRootRun.result N n q bits x)
  rw [one_mul]

noncomputable def value (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : ℝ :=
  (booleanWordLSBValue bits (ShiftedSchurReferenceRootRun.result N n q bits x):ℝ)/(2:ℝ)^bits

theorem comparison_value (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    q1ComparisonValue (bits+1) (q1ComputedMeanWord (program N n q bits) x)=value N n q bits x := by
  unfold q1ComparisonValue value
  rw [threshold_value]
  push_cast
  rw [pow_succ]
  have hp : (2:ℝ)^bits≠0 := pow_ne_zero _ (by norm_num)
  field_simp [hp]
  ring

/-- Zero requested root bits still produce the correct one-bit MSB
threshold [true]=1, whose comparison mean is zero. -/
theorem zero_bits_word (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    q1ComputedMeanWord (program N n q 0) x=(fun _ => true) := by
  rw [produced_word]
  funext j
  fin_cases j
  rfl

theorem zero_bits_mean (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    q1ComparisonValue 1 (q1ComputedMeanWord (program N n q 0) x)=0 := by
  rw [comparison_value]
  simp [value,booleanWordLSBValue]

noncomputable def steps (N n q bits : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (program N n q bits))) :=
  q1ComputedMeanSteps (program N n q bits)

/-- The literal paid source/root/comparison word's successful corner.
This is not a whole-Run equality to a scaled basis state. -/
theorem corner (N n q bits : ℕ) :
    let p := program N n q bits
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (steps N n q bits) * q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg (q1NodalGreenInputWidth n) => (value N n q bits x:ℂ)) := by
  dsimp only
  rw [steps,q1_computed_mean_corner]
  congr 1
  funext x
  exact congrArg (fun r : ℝ => (r:ℂ)) (comparison_value N n q bits x)

theorem frame_isometry (N n q bits : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComputedMeanFrame (program N n q bits)) :=
  q1_computed_mean_frame_isometry (q1NodalGreenInputWidth n) (bits+1) (program N n q bits)

/-- Actual original labels give the TRUE physical root-mean error. The
bound is two-sided; proxy-inward truncation is not physical inwardness. -/
theorem actual_physical_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let q := ShiftedSchurReferenceRootSource.precision n (2*t+8)
    let x := q1NodalGreenInput (2^n) k l (0,e)
    |q1ComparisonValue (t+2+1)
        (q1ComputedMeanWord (program (2^n) (2^n).size q (t+2)) x)-
      ShiftedSchurReferenceRootPhysicalError.physicalMean n k l e|<
        (37/128:ℝ)/(2:ℝ)^t := by
  dsimp only
  rw [comparison_value]
  exact ShiftedSchurReferenceRootRun.actual_physical_error n t k l e hne

theorem nodes (N n q bits : ℕ) :
    (program N n q bits).nodes=(ShiftedSchurReferenceRootRun.program N n q bits).nodes := rfl

/-- Complete paid mean resources. Source/root computation and its actual
inverse are BOTH included; all threshold/sample/difference/work/dummy bits
are included. No failure bank is discarded or borrowed from another call. -/
theorem resources (N n q bits : ℕ) :
    let p := program N n q bits
    let C := ShiftedSchurReferenceRootRun.nodeBound N n q bits
    let L := (booleanDAGSteps p.graph p.output).length
    p.nodes≤C ∧ reflectionLegal (steps N n q bits) ∧
      (steps N n q bits).length=2*L+16*(bits+1)^2+28*(bits+1)+1 ∧
      (steps N n q bits).length≤60*C+16*(bits+1)^2+30*(bits+1)+1 ∧
      QueryCount (reflectionCompile (steps N n q bits))=0 ∧
      GateCount (reflectionCompile (steps N n q bits))=(steps N n q bits).length ∧
      reflectionProgramMatrix (steps N n q bits) ∈
        Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ ∧
      q1ComputedMeanWires p=q1NodalGreenInputWidth n+p.nodes+(4*(bits+1)+1) ∧
      q1ComputedMeanWires p≤q1NodalGreenInputWidth n+C+(4*(bits+1)+1) := by
  have hn : (program N n q bits).nodes≤ShiftedSchurReferenceRootRun.nodeBound N n q bits :=
    ShiftedSchurReferenceRootRun.nodes_le_bound N n q bits
  have hr := q1_computed_mean_resources (q1NodalGreenInputWidth n) (bits+1) (program N n q bits)
  refine ⟨hn,hr.1,hr.2.1,?_,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2,rfl,?_⟩
  · exact hr.2.2.1.trans (by omega)
  · dsimp only [q1ComputedMeanWires]
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootMean
