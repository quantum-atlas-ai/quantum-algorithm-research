import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepRun
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
open Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program
  ShiftedSchurWeightPair.program ShiftedSchurBracketStep.program
  q1CosWordProgram booleanSignedExprProgram

private theorem frame_ext (I C w b : ℕ) (z z' : Reg (width I C w b))
    (hs : ∀ j,z (searchWires I C w b j)=z' (searchWires I C w b j))
    (hl : z (lowWire I C w b)=z' (lowWire I C w b))
    (hh : z (highWire I C w b)=z' (highWire I C w b)) : z=z' := by
  funext j
  by_cases hj : j.val<sourceWidth I C w b
  · have he : searchWires I C w b ⟨j.val,hj⟩=j := Fin.ext rfl
    simpa only [he] using hs ⟨j.val,hj⟩
  · by_cases hlv : j.val=sourceWidth I C w b
    · have he : lowWire I C w b=j := Fin.ext hlv.symm
      simpa only [he] using hl
    · have hhv : j.val=sourceWidth I C w b+1 := by
        have := j.isLt
        unfold width at this
        omega
      have he : highWire I C w b=j := Fin.ext hhv.symm
      simpa only [he] using hh

private theorem source_ne_low (I C w b : ℕ) (j : Fin (sourceWidth I C w b)) :
    searchWires I C w b j≠lowWire I C w b := by
  intro h
  have hv := congrArg Fin.val h
  have := j.isLt
  change j.val=sourceWidth I C w b at hv
  omega
private theorem source_ne_high (I C w b : ℕ) (j : Fin (sourceWidth I C w b)) :
    searchWires I C w b j≠highWire I C w b := by
  intro h
  have hv := congrArg Fin.val h
  have := j.isLt
  change j.val=sourceWidth I C w b+1 at hv
  omega
private theorem high_ne_low (I C w b : ℕ) : highWire I C w b≠lowWire I C w b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [highWire,lowWire] at hv
  omega

@[simp] theorem frame_update_low (I C w b : ℕ) (v : Reg (sourceWidth I C w b))
    (lo hi a : Bool) :
    Function.update (fullFrame I C w b v lo hi) (lowWire I C w b) a=
      fullFrame I C w b v a hi := by
  apply frame_ext I C w b
  · intro j
    simp only [Function.update_of_ne (source_ne_low I C w b j),frame_source]
  · simp only [Function.update_self,frame_low]
  · simp only [Function.update_of_ne (high_ne_low I C w b),frame_high]

@[simp] theorem frame_update_high (I C w b : ℕ) (v : Reg (sourceWidth I C w b))
    (lo hi a : Bool) :
    Function.update (fullFrame I C w b v lo hi) (highWire I C w b) a=
      fullFrame I C w b v lo a := by
  apply frame_ext I C w b
  · intro j
    simp only [Function.update_of_ne (source_ne_high I C w b j),frame_source]
  · simp only [Function.update_of_ne (high_ne_low I C w b).symm,frame_low]
  · simp only [Function.update_self,frame_high]

@[simp] theorem full_input_update_low (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi a : Bool) :
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    Function.update (fullInput N n qw b qe s x y lo hi)
      (lowWire (q1NodalGreenInputWidth n) p.nodes (ShiftedSchurWeightPair.width qw) b) a=
      fullInput N n qw b qe s x y a hi := by
  exact frame_update_low _ _ _ _ _ lo hi a

@[simp] theorem full_input_update_high (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi a : Bool) :
    let p := ShiftedSchurWeightSearch.program N n qw b qe s
    Function.update (fullInput N n qw b qe s x y lo hi)
      (highWire (q1NodalGreenInputWidth n) p.nodes (ShiftedSchurWeightPair.width qw) b) a=
      fullInput N n qw b qe s x y lo a := by
  exact frame_update_high _ _ _ _ _ lo hi a

/-- The physical lower-bank bits of y, with all other paid-search frame bits
retained as dirty spectators. This lemma is exact and does not assert root accuracy. -/
theorem actual_prep_run (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) :
    let r := booleanWordLSBValue b (lowerInput (ShiftedSchurWeightPair.width qw) b y)
    let theta := Real.pi*(r:ℝ)/(2:ℝ)^b
    Run 1 (reflectionCompile (prepSteps N n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x y false false))=
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x y false false)+
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x y true false)+
      (Real.sin theta:ℂ) • Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x y false true) := by
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  let I := q1NodalGreenInputWidth n
  let w := ShiftedSchurWeightPair.width qw
  have hl : fullInput N n qw b qe s x y false false (lowWire I p.nodes w b)=false :=
    frame_low _ _ _ _ _ false false
  have hh : fullInput N n qw b qe s x y false false (highWire I p.nodes w b)=false :=
    frame_high _ _ _ _ _ false false
  have h := prep_run I p.nodes w b (fullInput N n qw b qe s x y false false) hl hh
  rw [full_input_angle N n qw b qe s x y false false] at h
  simpa only [I,p,w,prepSteps,full_input_update_low,full_input_update_high] using h

private theorem run_add {W : ℕ} (gs : List (ReflectionGate W))
    (u v : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (reflectionCompile gs) (u+v)=
      Run 1 (reflectionCompile gs) u+Run 1 (reflectionCompile gs) v := by
  simp only [run_reflectionCompile,reflectionApplyGate_add]

/-- COMPLETE actual native three-stage word. Angle r is decoded from the actual
paid search result; all graph nodes AND the complete final search output bank
are zero at the end. Original labels are preserved in every tag branch.
Root accuracy/positivity remain separate theorems, not premises of this column. -/
theorem clean_run (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    let r := booleanWordLSBValue b (lowerInput (ShiftedSchurWeightPair.width qw) b
      (ShiftedSchurWeightSearch.result N n qw b qe s x))
    let theta := Real.pi*(r:ℝ)/(2:ℝ)^b
    Run 1 (reflectionCompile (steps N n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false false))=
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false false)+
      ((Real.cos theta:ℂ)/(Real.sqrt 2:ℂ)) •
        Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) true false)+
      (Real.sin theta:ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false true) := by
  rw [steps]
  simp only [reflectionCompile_append,run_append]
  rw [source_zero_run,actual_prep_run]
  simp only [run_add,run_reflectionCompile_smul,source_cleanup_run]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
