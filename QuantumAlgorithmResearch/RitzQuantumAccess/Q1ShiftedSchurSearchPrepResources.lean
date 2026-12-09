import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
open Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program
  ShiftedSchurWeightPair.program ShiftedSchurBracketStep.program
  q1CosWordProgram booleanSignedExprProgram

/-- Both executions of the paid compute/copy/uncompute graph are charged.
M is the entire weight/lower/upper search frame, not just b controls. -/
theorem resources (N n qw b qe s : ℕ) :
    let I := q1NodalGreenInputWidth n
    let w := ShiftedSchurWeightPair.width qw
    let M := inputWidth w b
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal (steps N n qw b qe s) ∧
      (steps N n qw b qe s).length=2*gs.length+6*b+8 ∧
      width I p.nodes w b=I+p.nodes+M+2 ∧
      QueryCount (reflectionCompile (steps N n qw b qe s))=0 ∧
      GateCount (reflectionCompile (steps N n qw b qe s))=2*gs.length+6*b+8 ∧
      reflectionProgramMatrix (steps N n qw b qe s) ∈
        Matrix.unitaryGroup (Reg (width I p.nodes w b)) ℂ := by
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  let I := q1NodalGreenInputWidth n
  let w := ShiftedSchurWeightPair.width qw
  have hs : reflectionLegal (searchSteps N n qw b qe s) :=
    knownWireMapList_legal (searchWires I p.nodes w b) _
      (boolean_dag_resources p.graph p.output).1
  have hp : reflectionLegal (prepSteps N n qw b qe s) :=
    knownWireMapList_legal (prepWires I p.nodes w b) _
      (ShiftedSchurAngleBitPrep.prep_resources b).1
  have hl : reflectionLegal (steps N n qw b qe s) := by
    simp only [steps,reflectionLegal_append]
    exact ⟨⟨hs,hp⟩,hs⟩
  have hlen : (steps N n qw b qe s).length=
      2*(booleanDAGSteps p.graph p.output).length+6*b+8 := by
    simp only [steps,searchSteps,prepSteps,List.length_map,List.length_append]
    rw [(ShiftedSchurAngleBitPrep.prep_resources b).2.1]
    change (booleanDAGSteps p.graph p.output).length+(6*b+8)+
      (booleanDAGSteps p.graph p.output).length=
        2*(booleanDAGSteps p.graph p.output).length+6*b+8
    omega
  exact ⟨hl,hlen,rfl,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen,reflectionProgramMatrix_unitary _ hl⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
