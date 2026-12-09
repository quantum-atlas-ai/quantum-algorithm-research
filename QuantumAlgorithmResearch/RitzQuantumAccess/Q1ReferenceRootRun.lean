import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootArguments
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootPhysicalError
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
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
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! bounded actual-source/root splice. The root gadget receives
the actual Num/Den selectors in the SAME graph. The 2*w argument output bank
is never separately copied or prepared. Only the final root output is copied.

The graph is total and its clean basis semantics holds for every input.
Accuracy is restricted to the original nonzero transverse alias. In particular
A=D=0 is NOT interpreted as a zero mean: the raw greedy recurrence accepts
every candidate in that case. This module supplies no invalid-alias masking,
MSB threshold conversion, comparison mean or physical-inward claim.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootRun
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootArguments.program
  q1CosWordProgram booleanSignedExprProgram q1AngleCosineNumerator
  q1ShiftedSchurProducedWeight

def program (N n q bits : ℕ) : BooleanDAGWord (q1NodalGreenInputWidth n) bits :=
  let a := ShiftedSchurReferenceRootArguments.program N n q
  booleanDAGAppendWord a.graph a.output
    (booleanRootProgram (ShiftedSchurReferenceRootArguments.width q) bits)

def argumentWord (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    Reg (2*ShiftedSchurReferenceRootArguments.width q) := fun i =>
  booleanDAGValue (ShiftedSchurReferenceRootArguments.program N n q).graph x
    ((ShiftedSchurReferenceRootArguments.program N n q).output i)

def result (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg bits := fun j =>
  booleanDAGValue (program N n q bits).graph x ((program N n q bits).output j)

private theorem left_argument (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanWordAdderLeft (ShiftedSchurReferenceRootArguments.width q) (argumentWord N n q x) =
      ShiftedSchurReferenceRootArguments.numeratorBits N n q x := by
  rfl

private theorem right_argument (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanWordAdderRight (ShiftedSchurReferenceRootArguments.width q) (argumentWord N n q x) =
      ShiftedSchurReferenceRootArguments.denominatorBits N n q x := by
  rfl

/-- Bit-for-bit readback of the actual combined graph, on arbitrary raw
source inputs. No caller supplies argument values or a correct root. -/
theorem produced_word (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    result N n q bits x =
      booleanRootResult (ShiftedSchurReferenceRootArguments.width q) bits (argumentWord N n q x) := by
  funext j
  dsimp only [result,program,booleanDAGAppendWord,booleanRootResult]
  exact boolean_dag_splice_value
    (ShiftedSchurReferenceRootArguments.program N n q).graph
    (ShiftedSchurReferenceRootArguments.program N n q).output
    (booleanRootProgram (ShiftedSchurReferenceRootArguments.width q) bits).graph x
    ((booleanRootProgram (ShiftedSchurReferenceRootArguments.width q) bits).output j)

theorem produced_value (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanWordLSBValue bits (result N n q bits x) =
      booleanRootApprox
        (booleanWordLSBValue (ShiftedSchurReferenceRootArguments.width q)
          (ShiftedSchurReferenceRootArguments.numeratorBits N n q x))
        (booleanWordLSBValue (ShiftedSchurReferenceRootArguments.width q)
          (ShiftedSchurReferenceRootArguments.denominatorBits N n q x)) bits := by
  rw [produced_word,boolean_root_value,left_argument,right_argument]

/-- Original labels determine the SAME graph's exact unsigned root value.
The denominator/width/range facts come from actual_values, not promises. -/
theorem actual_value (n Q bits : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let q := ShiftedSchurReferenceRootSource.precision n Q
    let x := q1NodalGreenInput (2^n) k l (0,e)
    booleanWordLSBValue bits (result (2^n) (2^n).size q bits x) =
      booleanRootApprox (ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e)
        (ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e) bits := by
  dsimp only
  rw [produced_value]
  have h := ShiftedSchurReferenceRootArguments.actual_values n Q k l e hne
  dsimp only at h
  rw [h.1,h.2.1]

/-- Inward ONLY relative to the same clipped proxy. Physical two-sided error
can separately consume actual_value and the existing physical-error theorem. -/
theorem actual_proxy_error (n Q bits : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let q := ShiftedSchurReferenceRootSource.precision n Q
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let r := booleanWordLSBValue bits (result (2^n) (2^n).size q bits x)
    0≤ShiftedSchurReferenceRootSource.proxyMean n Q k l e-(r:ℝ)/(2:ℝ)^bits ∧
      ShiftedSchurReferenceRootSource.proxyMean n Q k l e-(r:ℝ)/(2:ℝ)^bits<1/(2:ℝ)^bits := by
  dsimp only
  rw [actual_value n Q bits k l e hne]
  exact ShiftedSchurReferenceRootSource.actual_reference_root_error n Q bits k l e hne

/-- The actual combined graph's returned bits approximate the original
true-cosine physical mean. This bound is two-sided, not physical inwardness. -/
theorem actual_physical_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let q := ShiftedSchurReferenceRootSource.precision n (2*t+8)
    let x := q1NodalGreenInput (2^n) k l (0,e)
    |(booleanWordLSBValue (t+2) (result (2^n) (2^n).size q (t+2) x):ℝ)/
        (2:ℝ)^(t+2)-ShiftedSchurReferenceRootPhysicalError.physicalMean n k l e|<
      (37/128:ℝ)/(2:ℝ)^t := by
  dsimp only
  rw [actual_value n (2*t+8) (t+2) k l e hne]
  exact ShiftedSchurReferenceRootPhysicalError.actual_greedy_physical_error n t k l e hne

def rootNodeBound (q bits : ℕ) : ℕ :=
  2+128*bits*(ShiftedSchurReferenceRootArguments.width q+bits+1)^2

def nodeBound (N n q bits : ℕ) : ℕ :=
  ShiftedSchurReferenceRootArguments.nodeBound N n q+rootNodeBound q bits

theorem nodes (N n q bits : ℕ) :
    (program N n q bits).nodes=(ShiftedSchurReferenceRootArguments.program N n q).nodes+
      (booleanRootProgram (ShiftedSchurReferenceRootArguments.width q) bits).nodes := rfl

theorem nodes_le_bound (N n q bits : ℕ) : (program N n q bits).nodes≤nodeBound N n q bits := by
  rw [nodes]
  exact Nat.add_le_add (ShiftedSchurReferenceRootArguments.nodes_le_bound N n q)
    (boolean_root_resources (ShiftedSchurReferenceRootArguments.width q) bits).1

/-- The one actual combined word pays both argument-expression graphs and
the entire root gadget once, all node uncomputation and the final output copy.
There is no additional 2*w copied argument bank in this full physical width. -/
theorem resources (N n q bits : ℕ) :
    let p := program N n q bits
    let gs := booleanDAGSteps p.graph p.output
    p.nodes≤nodeBound N n q bits ∧ reflectionLegal gs ∧
      gs.length≤30*nodeBound N n q bits+bits ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalGreenInputWidth n+p.nodes+bits)) ℂ ∧
      q1NodalGreenInputWidth n+p.nodes+bits≤q1NodalGreenInputWidth n+nodeBound N n q bits+bits := by
  have hn := nodes_le_bound N n q bits
  have hr := boolean_dag_resources (program N n q bits).graph (program N n q bits).output
  refine ⟨hn,hr.1,?_,hr.2.2.1,hr.2.2.2,reflectionProgramMatrix_unitary _ hr.1,?_⟩
  · exact hr.2.1.trans (by omega)
  · omega

/-- All raw inputs are retained, all combined graph nodes are clean, and
only the dedicated final output bank is XORed with the actual root result.
This total clean statement does not interpret invalid aliases as zero means. -/
theorem basis (N n q bits : ℕ) (x : Reg (q1NodalGreenInputWidth n)) (y : Reg bits) :
    let p := program N n q bits
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth n+p.nodes+bits)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes bits x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes bits x
        (fun j => y j ^^ result N n q bits x j)) :=
  boolean_dag_basis (program N n q bits).graph (program N n q bits).output x y

theorem coherent (N n q bits : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (q1NodalGreenInputWidth n) × Reg bits)) :
    let p := program N n q bits
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth n+p.nodes+bits)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (booleanDAGEmbed (q1NodalGreenInputWidth n) p.nodes bits psi) =
      ∑ xy, psi xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes bits xy.1
        (fun j => xy.2 j ^^ result N n q bits xy.1 j)) :=
  boolean_dag_coherent (program N n q bits).graph (program N n q bits).output psi

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootRun
