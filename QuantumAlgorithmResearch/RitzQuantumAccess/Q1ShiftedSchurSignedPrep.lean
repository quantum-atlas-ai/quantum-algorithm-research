import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPreparedMagnitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSignedPrep
open Matrix
open ShiftedSchurPhaseContext
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps

abbrev width (m qw b qe s : ℕ) := actualSourceWidth m qw b qe s+2+m

noncomputable def prepSteps (m qw b qe s : ℕ) : List (ReflectionGate (width m qw b qe s)) :=
  let gs := ShiftedSchurSearchPrep.steps (N := 2^m) (n := Nat.size (2^m))
    (qw := qw) (b := b) (qe := qe) (s := s)
  gs.map (knownWireGateMap (oldPrefix (actualSourceWidth m qw b qe s) m))

noncomputable def phaseSteps (m qw b qe s : ℕ) : List (ReflectionGate (width m qw b qe s)) :=
  (q1ShiftedSchurPhaseSteps m).map (knownWireGateMap (actualPhaseWires m qw b qe s))

/-- Both paid source executions, actual bit-controlled PREP, then actual
phase copy/use/uncompute. There is no second external copy prefix. -/
noncomputable def steps (m qw b qe s : ℕ) : List (ReflectionGate (width m qw b qe s)) :=
  prepSteps m qw b qe s ++ phaseSteps m qw b qe s

noncomputable def plainColumn (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (u v : ℝ) : Qatlib.Foundations.PureStateMath.QState (Reg (width m qw b qe s)) :=
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)+
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e true false)+
  (v:ℂ) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false true)

noncomputable def column (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2)
    (u v : ℝ) : Qatlib.Foundations.PureStateMath.QState (Reg (width m qw b qe s)) :=
  let w := Complex.exp (((Real.pi/(2:ℝ)^m*(k.val:ℝ) : ℝ) : ℂ)*Complex.I)
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)+
  (((u:ℂ)/(Real.sqrt 2:ℂ))*w^2) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e true false)+
  ((v:ℂ)*(Complex.I*w)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false true)

private theorem embed_add {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f z (psi+phi)=wireContextEmbed f z psi+wireContextEmbed f z phi := by
  simp only [wireContextEmbed,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem embed_smul {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (c : ℂ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f z (c • psi)=c • wireContextEmbed f z psi := by
  simp only [wireContextEmbed,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

private theorem embed_three {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (i j k : Reg a) (c d : ℂ) :
    wireContextEmbed f z (c • Qatlib.Foundations.PureStateMath.Ket i+c • Qatlib.Foundations.PureStateMath.Ket j+d • Qatlib.Foundations.PureStateMath.Ket k)=
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z i)+c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z j)+
      d • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z k) := by
  simp only [embed_add,embed_smul,wire_context_ket]

private theorem run_add {W : ℕ} (gs : List (ReflectionGate W))
    (u v : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (reflectionCompile gs) (u+v)=
      Run 1 (reflectionCompile gs) u+Run 1 (reflectionCompile gs) v := by
  simp only [run_reflectionCompile,reflectionApplyGate_add]

theorem prep_clean_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) :
    let theta := ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e
    Run 1 (reflectionCompile (prepSteps m qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)) =
      plainColumn m qw b qe s k l e (Real.cos theta) (Real.sin theta) := by
  let A := actualSourceWidth m qw b qe s
  let f := oldPrefix A m
  let x := q1NodalGreenInput (2^m) k l (0,e)
  let old := ShiftedSchurSearchPrep.fullInput (N := 2^m) (n := Nat.size (2^m))
    (qw := qw) (b := b) (qe := qe) (s := s) x (fun _ => false) false false
  let gs := ShiftedSchurSearchPrep.steps (N := 2^m) (n := Nat.size (2^m))
    (qw := qw) (b := b) (qe := qe) (s := s)
  let theta := ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e
  have ht := wire_context_program (A+2) (A+2+m) f (fun _ => false) gs
    (ShiftedSchurSearchPrep.resources (2^m) (2^m).size qw b qe s).1 (Qatlib.Foundations.PureStateMath.Ket old)
  rw [wire_context_ket] at ht
  have hp : Run 1 (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket old) =
      ShiftedSchurPreparedMagnitude.column (2^m) (2^m).size qw b qe s x
        (Real.cos theta) (Real.sin theta) :=
    ShiftedSchurSearchPrep.clean_run (2^m) (2^m).size qw b qe s x
  have he : wireContextEmbed f (fun _ => false)
      (ShiftedSchurPreparedMagnitude.column (N := 2^m) (n := Nat.size (2^m))
        (qw := qw) (b := b) (qe := qe) (s := s) x
        (Real.cos theta) (Real.sin theta)) =
      plainColumn m qw b qe s k l e (Real.cos theta) (Real.sin theta) := by
    let z (lo hi : Bool) : Reg (A+2) :=
      ShiftedSchurSearchPrep.fullInput (N := 2^m) (n := Nat.size (2^m))
        (qw := qw) (b := b) (qe := qe) (s := s) x (fun _ => false) lo hi
    let c : ℂ := (Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)
    let d : ℂ := (Real.sin theta:ℂ)
    change wireContextEmbed f (fun _ => false)
      (c • Qatlib.Foundations.PureStateMath.Ket (z false false)+c • Qatlib.Foundations.PureStateMath.Ket (z true false)+d • Qatlib.Foundations.PureStateMath.Ket (z false true)) =
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z false false))+
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z true false))+
      d • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z false true))
    exact embed_three f (fun _ => false) _ _ _ c d
  exact ht.trans ((congrArg (wireContextEmbed f (fun _ => false)) hp).trans he)

theorem phase_column_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) (u v : ℝ) :
    Run 1 (reflectionCompile (phaseSteps m qw b qe s))
      (plainColumn m qw b qe s k l e u v)=column m qw b qe s k l e u v := by
  unfold plainColumn phaseSteps
  rw [run_add,run_add]
  simp only [run_reflectionCompile_smul,actual_phase_clean_run,
    Bool.false_eq_true,if_false,if_true,one_smul,smul_smul]
  rfl

/-- The same complete physical word returns [cos(theta)/sqrt(2),
z*cos(theta)/sqrt(2),i*w*sin(theta),0] with original labels and ALL work clean. -/
theorem clean_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) :
    let theta := ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e
    Run 1 (reflectionCompile (steps m qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)) =
      column m qw b qe s k l e (Real.cos theta) (Real.sin theta) := by
  rw [steps,reflectionCompile_append,run_append]
  have hp := prep_clean_run m qw b qe s k l e
  have hs := phase_column_run m qw b qe s k l e
    (Real.cos (ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e))
    (Real.sin (ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e))
  exact (congrArg (Run (1 : Matrix (Reg (width m qw b qe s)) _ ℂ)
    (reflectionCompile (phaseSteps m qw b qe s))) hp).trans hs

theorem resources (m qw b qe s : ℕ) :
    let p := ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s
    let L := (booleanDAGSteps p.graph p.output).length
    reflectionLegal (steps m qw b qe s) ∧
      (steps m qw b qe s).length=2*L+6*b+12*m+11 ∧
      QueryCount (reflectionCompile (steps m qw b qe s))=0 ∧
      GateCount (reflectionCompile (steps m qw b qe s))=2*L+6*b+12*m+11 ∧
      reflectionProgramMatrix (steps m qw b qe s) ∈
        Matrix.unitaryGroup (Reg (width m qw b qe s)) ℂ := by
  let p := ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s
  have hp := ShiftedSchurSearchPrep.resources (2^m) (2^m).size qw b qe s
  have hl : reflectionLegal (steps m qw b qe s) := by
    rw [steps,reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ hp.1,
      knownWireMapList_legal _ _ (q1_shifted_schur_phase_resources m).1⟩
  have hlen : (steps m qw b qe s).length =
      2*(booleanDAGSteps p.graph p.output).length+6*b+12*m+11 := by
    simp only [steps,prepSteps,phaseSteps,List.length_append,List.length_map]
    have hprepLen : (ShiftedSchurSearchPrep.steps (N := 2^m) (n := Nat.size (2^m))
        (qw := qw) (b := b) (qe := qe) (s := s)).length =
        2*(booleanDAGSteps p.graph p.output).length+6*b+8 := hp.2.1
    calc
      _ = (2*(booleanDAGSteps p.graph p.output).length+6*b+8)+(12*m+3) :=
        congrArg₂ Nat.add hprepLen (q1_shifted_schur_phase_length m)
      _ = _ := by omega
  exact ⟨hl,hlen,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen,reflectionProgramMatrix_unitary _ hl⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSignedPrep
