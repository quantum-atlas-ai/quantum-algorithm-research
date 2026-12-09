import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightSearch
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepClean
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/- Actual paid search / actual angle-bit PREP / SAME paid search word.
No angle, cosine, weight, inverse or zero-spectator oracle is supplied. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
open Qatlib Matrix
open ShiftedSchurBracketStep
set_option autoImplicit false

/-- Source frame: original inputs, graph workspace, complete final search frame. -/
def sourceWidth (I C w b : ℕ) : ℕ := I+C+inputWidth w b
def width (I C w b : ℕ) : ℕ := sourceWidth I C w b+2

def searchWires (I C w b : ℕ) : Fin (sourceWidth I C w b) ↪ Fin (width I C w b) :=
  ⟨(fun j => ⟨j.val,by have := j.isLt; unfold width; omega⟩),by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (width I C w b) => z.val) h⟩

def lowWire (I C w b : ℕ) : Fin (width I C w b) :=
  ⟨sourceWidth I C w b,by unfold width; omega⟩
def highWire (I C w b : ℕ) : Fin (width I C w b) :=
  ⟨sourceWidth I C w b+1,by unfold width; omega⟩

/-- Only the actual LOWER endpoint bits control rotations. Both tags are fresh. -/
def prepWires (I C w b : ℕ) :
    Fin (ShiftedSchurAngleBitPrep.width b) ↪ Fin (width I C w b) :=
  ⟨(fun j => if hj : j.val<b then
      ⟨I+C+2*(w+1)+j.val,by unfold width sourceWidth inputWidth; omega⟩
    else ⟨sourceWidth I C w b+(j.val-b),by
      have := j.isLt; unfold ShiftedSchurAngleBitPrep.width at this
      unfold width; omega⟩),by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    unfold ShiftedSchurAngleBitPrep.width at hi hj
    dsimp only at h
    split_ifs at h <;> have hv := congrArg Fin.val h <;>
      dsimp only [sourceWidth,inputWidth] at hv <;> omega⟩

@[simp] theorem prep_low (I C w b : ℕ) :
    prepWires I C w b (ShiftedSchurAngleBitPrep.lowWire b)=lowWire I C w b := by
  apply Fin.ext
  simp [prepWires,ShiftedSchurAngleBitPrep.lowWire,lowWire]
@[simp] theorem prep_high (I C w b : ℕ) :
    prepWires I C w b (ShiftedSchurAngleBitPrep.highWire b)=highWire I C w b := by
  apply Fin.ext
  simp [prepWires,ShiftedSchurAngleBitPrep.highWire,highWire]
@[simp] theorem prep_angle (I C w b : ℕ) (j : Fin b) :
    prepWires I C w b (ShiftedSchurAngleBitPrep.angleWire b j)=
      searchWires I C w b
        ⟨I+C+2*(w+1)+j.val,by have := j.isLt; unfold sourceWidth inputWidth; omega⟩ := by
  apply Fin.ext
  simp [prepWires,ShiftedSchurAngleBitPrep.angleWire,searchWires,j.isLt]

noncomputable def fullFrame (I C w b : ℕ) (v : Reg (sourceWidth I C w b))
    (lo hi : Bool) : Reg (width I C w b) :=
  wireContextExtend (searchWires I C w b)
    (fun j => if j.val=sourceWidth I C w b then lo else hi) v

@[simp] theorem frame_source (I C w b : ℕ) (v : Reg (sourceWidth I C w b))
    (lo hi : Bool) (j : Fin (sourceWidth I C w b)) :
    fullFrame I C w b v lo hi (searchWires I C w b j)=v j :=
  (wire_context_extend _ _ _ _).1 v j

private theorem low_out (I C w b : ℕ) :
    ¬∃ j, searchWires I C w b j=lowWire I C w b := by
  rintro ⟨j,h⟩
  have hv := congrArg Fin.val h
  have := j.isLt
  dsimp [searchWires,lowWire] at hv
  omega
private theorem high_out (I C w b : ℕ) :
    ¬∃ j, searchWires I C w b j=highWire I C w b := by
  rintro ⟨j,h⟩
  have hv := congrArg Fin.val h
  have := j.isLt
  dsimp [searchWires,highWire] at hv
  omega

@[simp] theorem frame_low (I C w b : ℕ) (v : Reg (sourceWidth I C w b)) (lo hi : Bool) :
    fullFrame I C w b v lo hi (lowWire I C w b)=lo := by
  rw [fullFrame,(wire_context_extend _ _ _ _).2.1 _ _ (low_out I C w b)]
  simp [lowWire]
@[simp] theorem frame_high (I C w b : ℕ) (v : Reg (sourceWidth I C w b)) (lo hi : Bool) :
    fullFrame I C w b v lo hi (highWire I C w b)=hi := by
  rw [fullFrame,(wire_context_extend _ _ _ _).2.1 _ _ (high_out I C w b)]
  simp [highWire]

/-- Actual three-stage native word. The first and last lists are literally identical. -/
noncomputable def searchSteps (N n qw b qe s : ℕ) :=
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  (booleanDAGSteps p.graph p.output).map
    (knownWireGateMap (searchWires (q1NodalGreenInputWidth n) p.nodes
      (ShiftedSchurWeightPair.width qw) b))

noncomputable def prepSteps (N n qw b qe s : ℕ) :=
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  (ShiftedSchurAngleBitPrep.prepSteps b).map
    (knownWireGateMap (prepWires (q1NodalGreenInputWidth n) p.nodes
      (ShiftedSchurWeightPair.width qw) b))

noncomputable def steps (N n qw b qe s : ℕ) :=
  searchSteps N n qw b qe s ++ prepSteps N n qw b qe s ++ searchSteps N n qw b qe s

noncomputable def fullInput (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi : Bool) :=
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  fullFrame (q1NodalGreenInputWidth n) p.nodes (ShiftedSchurWeightPair.width qw) b
    (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes
      (inputWidth (ShiftedSchurWeightPair.width qw) b) x y) lo hi

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurSearchPrep
