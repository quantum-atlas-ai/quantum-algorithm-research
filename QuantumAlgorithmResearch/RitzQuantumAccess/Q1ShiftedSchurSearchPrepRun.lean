import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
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

private theorem context_restrict {a L : ℕ} (e : Fin a ↪ Fin L) (z : Reg L) :
    wireContextExtend e z (fun j => z (e j))=z := by
  funext j
  by_cases hj : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := hj
    exact (wire_context_extend a L e z).1 _ i
  · exact (wire_context_extend a L e z).2.1 _ j hj

private theorem context_add {a L : ℕ} (e : Fin a ↪ Fin L) (z : Reg L)
    (u v : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e z (u+v)=wireContextEmbed e z u+wireContextEmbed e z v := by
  simp [wireContextEmbed,add_smul,Finset.sum_add_distrib]
private theorem context_smul {a L : ℕ} (e : Fin a ↪ Fin L) (z : Reg L)
    (c : ℂ) (u : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed e z (c • u)=c • wireContextEmbed e z u := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

/-- Exact source graph consumer with arbitrary dirty spectator tags. -/
theorem source_run (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi : Bool) :
    Run 1 (reflectionCompile (searchSteps N n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x y lo hi))=
      Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x
        (fun j => y j ^^ ShiftedSchurWeightSearch.result N n qw b qe s x j) lo hi) := by
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  let I := q1NodalGreenInputWidth n
  let w := ShiftedSchurWeightPair.width qw
  let e := searchWires I p.nodes w b
  let bg : Reg (width I p.nodes w b) :=
    fun j => if j.val=sourceWidth I p.nodes w b then lo else hi
  have h := wire_context_program _ _ e bg (booleanDAGSteps p.graph p.output)
    (boolean_dag_resources p.graph p.output).1
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput I p.nodes (inputWidth w b) x y))
  have hb := congrArg (wireContextEmbed e bg)
    (ShiftedSchurWeightSearch.basis N n qw b qe s x y)
  have hin := congrArg
    (Run 1 (reflectionCompile ((booleanDAGSteps p.graph p.output).map
      (knownWireGateMap e))))
    (wire_context_ket e bg (booleanDAGInput I p.nodes (inputWidth w b) x y)).symm
  exact hin.trans (h.trans (hb.trans (wire_context_ket e bg _)))

/-- Generic placement lemma for this SAME actual prepSteps. All spectators may
be dirty. Its angle comes from the actual physical lower-bank control bits. -/
theorem prep_run (I C w b : ℕ) (z : Reg (width I C w b))
    (hlo : z (lowWire I C w b)=false) (hhi : z (highWire I C w b)=false) :
    let r := booleanWordLSBValue b
      (fun j => z (prepWires I C w b (ShiftedSchurAngleBitPrep.angleWire b j)))
    let theta := Real.pi*(r:ℝ)/(2:ℝ)^b
    Run 1 (reflectionCompile ((ShiftedSchurAngleBitPrep.prepSteps b).map
      (knownWireGateMap (prepWires I C w b)))) (Qatlib.Foundations.PureStateMath.Ket z)=
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket z+
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (Function.update z (lowWire I C w b) true)+
      (Real.sin theta:ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update z (highWire I C w b) true) := by
  let e := prepWires I C w b
  let u : Reg (ShiftedSchurAngleBitPrep.width b) := fun j => z (e j)
  have hul : u (ShiftedSchurAngleBitPrep.lowWire b)=false := by
    simpa only [u,e,prep_low] using hlo
  have huh : u (ShiftedSchurAngleBitPrep.highWire b)=false := by
    simpa only [u,e,prep_high] using hhi
  have h := wire_context_program _ _ e z (ShiftedSchurAngleBitPrep.prepSteps b)
    (ShiftedSchurAngleBitPrep.prep_resources b).1 (Qatlib.Foundations.PureStateMath.Ket u)
  rw [wire_context_ket,context_restrict] at h
  rw [ShiftedSchurAngleBitPrep.prep_clean_run b u hul huh] at h
  simp only [context_add,context_smul,wire_context_ket,←wire_context_update] at h
  simpa only [u,e,context_restrict,prep_low,prep_high] using h

/-- Actual calculated WeightSearch output bits are the physical rotation controls. -/
theorem full_input_angle (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi : Bool) :
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    let I := q1NodalGreenInputWidth n
    let w := ShiftedSchurWeightPair.width qw
    (fun j => fullInput N n qw b qe s x y lo hi
      (prepWires I p.nodes w b (ShiftedSchurAngleBitPrep.angleWire b j)))=
      lowerInput w b y := by
  dsimp only
  funext j
  rw [prep_angle]
  change fullFrame _ _ _ _ _ _ _ (searchWires _ _ _ _ _) = _
  rw [frame_source]
  simp only [booleanDAGInput,lowerInput]
  have hj := j.isLt
  split_ifs <;> try omega
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Same actual paid source, clean tags00 and a clean XOR target. -/
theorem source_zero_run (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    Run 1 (reflectionCompile (searchSteps N n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false false))=
      Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x
        (ShiftedSchurWeightSearch.result N n qw b qe s x) false false) := by
  simpa only [Bool.false_xor] using
    source_run N n qw b qe s x (fun _ => false) false false

/-- The exact SAME source word cleans its computed XOR target, for every tag
branch. No extra inverse oracle or reversed source program is used. -/
theorem source_cleanup_run (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (lo hi : Bool) :
    Run 1 (reflectionCompile (searchSteps N n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x
        (ShiftedSchurWeightSearch.result N n qw b qe s x) lo hi))=
      Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) lo hi) := by
  simpa only [Bool.xor_self] using source_run N n qw b qe s x
    (ShiftedSchurWeightSearch.result N n qw b qe s x) lo hi

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
