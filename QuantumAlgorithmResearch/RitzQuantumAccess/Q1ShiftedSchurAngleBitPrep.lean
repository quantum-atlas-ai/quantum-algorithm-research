import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.MultiKnownQubitControl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Actual angle-bit word. Static exact Euler U(2)+CX
primitives only, using the existing six-gate controlled-known-unitary table.
Angle bits are actual physical controls. Their production by the paid bracket
loop and eventual uncomputation are NOT supplied by this standalone word.
No arbitrary dynamic theta, cosine or global controlled-matrix gate is used. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
open Qatlib Matrix
open scoped Classical
set_option autoImplicit false

/-- b actual angle bits followed by low endpoint tag and high difference tag. -/
def width (b : ℕ) : ℕ := b+2

def angleWire (b : ℕ) (j : Fin b) : Fin (width b) := ⟨j.val,by have := j.isLt; unfold width; omega⟩
def lowWire (b : ℕ) : Fin (width b) := ⟨b,by unfold width; omega⟩
def highWire (b : ℕ) : Fin (width b) := ⟨b+1,by unfold width; omega⟩

private theorem angle_ne_high (b : ℕ) (j : Fin b) : angleWire b j≠highWire b := by
  intro h
  have hv := congrArg Fin.val h
  have := j.isLt
  dsimp [angleWire,highWire] at hv
  omega

private theorem high_ne_low (b : ℕ) : highWire b≠lowWire b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [highWire,lowWire] at hv
  omega

/-- Library rotation has the opposite sign to standard Ry. This fixed static
negative angle gives cos(theta)|0>+sin(theta)|1> on |0> after bit accumulation. -/
noncomputable def bitAngles (b : ℕ) (j : Fin b) : KnownQubitAngles :=
  ⟨0,0,-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b,0⟩

noncomputable def bitSteps (b : ℕ) (j : Fin b) : List (ReflectionGate (width b)) :=
  multiKnownPairSteps (angleWire b j) (highWire b) (bitAngles b j)

noncomputable def angleSteps (b : ℕ) : List (ReflectionGate (width b)) :=
  (List.finRange b).flatMap (bitSteps b)

/-- Exact static H data INCLUDING determinant/global phase. Omitting delta
would induce an unwanted relative phase between controlled branches. -/
noncomputable def hAngles : KnownQubitAngles := ⟨Real.pi/2,-Real.pi,Real.pi/2,0⟩

noncomputable def negativeHSteps (b : ℕ) : List (ReflectionGate (width b)) :=
  [.inl (highWire b,PauliX)] ++
    multiKnownPairSteps (highWire b) (lowWire b) hAngles ++
    [.inl (highWire b,PauliX)]

noncomputable def prepSteps (b : ℕ) : List (ReflectionGate (width b)) :=
  angleSteps b ++ negativeHSteps b

private theorem bit_unitary (b : ℕ) (j : Fin b) :
    knownQubitUnitary (bitAngles b j)=
      qubitEulerRotation (-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) := by
  simp [bitAngles,knownQubitUnitary,qubitEulerPhase_zero]

/-- Minimal one-bit whole-register semantic consumer, valid with arbitrary
other bits and arbitrary target amplitudes. No promised matrix is an input. -/
theorem bit_run (b : ℕ) (j : Fin b) (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (bitSteps b j)) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x (ApplyGate
        (if x (angleWire b j) then
          qubitEulerRotation (-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) else 1) phi) := by
  have h := multiKnownPairSteps_action (angleWire b j) (highWire b)
    (angle_ne_high b j) (bitAngles b j) x phi
  simpa only [bitSteps,bit_unitary] using h

/-- A direct check of the essential rotation-sign convention, with no angle
oracle: the angle is the static dyadic source address (b,j). -/
theorem bit_rotation_false (b : ℕ) (j : Fin b) :
    ApplyGate (qubitEulerRotation (-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b)) (Qatlib.Foundations.PureStateMath.Ket false) =
      (Real.cos (Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) : ℂ) • Qatlib.Foundations.PureStateMath.Ket false +
      (Real.sin (Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) : ℂ) • Qatlib.Foundations.PureStateMath.Ket true := by
  let t := Real.pi*(2:ℝ)^j.val/(2:ℝ)^b
  have ha : -2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b = -2*t := by dsimp only [t]; ring
  rw [ha]
  change ApplyGate (qubitEulerRotation (-2*t)) (Qatlib.Foundations.PureStateMath.Ket false) =
    (Real.cos t : ℂ) • Qatlib.Foundations.PureStateMath.Ket false + (Real.sin t : ℂ) • Qatlib.Foundations.PureStateMath.Ket true
  have hh : (-2*t)/2 = -t := by ring
  have hr : qubitEulerRotation (-2*t) = Matrix.of (fun i k : Bool =>
      if i=k then (Real.cos t : ℂ) else if i then (Real.sin t : ℂ) else -(Real.sin t : ℂ)) := by
    ext i k
    simp only [qubitEulerRotation,Matrix.of_apply,hh,Real.cos_neg,Real.sin_neg]
    split_ifs <;> simp
  rw [hr]
  funext a
  cases a <;> simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem six_flat_length {A : Type*} {W : ℕ} (l : List A)
    (f : A → List (ReflectionGate W)) (hf : ∀ a, (f a).length=6) :
    (l.flatMap f).length=6*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,hf,ih,List.length_cons]; omega

/-- Every actual primitive is charged, including identities in the fixed six
steps, all global control-phase corrections, and the two negative-control Xs. -/
theorem prep_resources (b : ℕ) :
    reflectionLegal (prepSteps b) ∧
      (prepSteps b).length=6*b+8 ∧ width b=b+2 ∧
      reflectionProgramMatrix (prepSteps b) ∈ Matrix.unitaryGroup (Reg (width b)) ℂ ∧
      QueryCount (reflectionCompile (prepSteps b))=0 ∧
      GateCount (reflectionCompile (prepSteps b))=6*b+8 := by
  have hb (j : Fin b) : reflectionLegal (bitSteps b j) :=
    multiKnownPairSteps_legal _ _ (angle_ne_high b j) _
  have ha : reflectionLegal (angleSteps b) := by
    intro g hg
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    exact hb j g hj
  have hx : reflectionLegal [.inl (highWire b,PauliX)] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact pauliX_unitary
  have hh := multiKnownPairSteps_legal (highWire b) (lowWire b) (high_ne_low b) hAngles
  have hn : reflectionLegal (negativeHSteps b) := by
    simp only [negativeHSteps,reflectionLegal_append]
    exact ⟨⟨hx,hh⟩,hx⟩
  have hl : reflectionLegal (prepSteps b) := by
    rw [prepSteps,reflectionLegal_append]
    exact ⟨ha,hn⟩
  have hlen : (prepSteps b).length=6*b+8 := by
    have hab : (angleSteps b).length=6*b := by
      unfold angleSteps
      rw [six_flat_length _ _ (by intro j; rfl),List.length_finRange]
    simp only [prepSteps,List.length_append,hab,negativeHSteps,
      multiKnownPairSteps,List.length_cons,List.length_nil]
  exact ⟨hl,hlen,rfl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen⟩

/- The companion Fold/Hadamard/Clean modules prove the full bit-fold,
exact H (including phase), negative control and clean three-row column.
Connecting the actual angle controls to the paid bracket output and reversing
that computation remain separate obligations. No angle-production oracle or
root-accuracy promise is supplied to this word. -/
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
