import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
Finite syntax for the already proved local Taylor words.
Only interpretation uses complex matrices. All instruction-list constructors
and their literal reversed adjoints are computable finite data.

The T and T-adjoint tags mean the exact Frozen tGate/tGateAdj, namely
Rz(pi/4) and Rz(-(pi/4)); this module makes no phase-normalization substitution.
Rational rotations are still part of the instruction alphabet. Efficient
approximation of those rotations in a fixed finite alphabet remains open.
No automatic tree/address construction or new oracle access is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions

open Matrix
open TaylorTreeRotation TaylorControlledNode TaylorPrefixNode

inductive Instruction (N : ℕ) where
  | rotate (wire : Fin N) (data : GaussianRat)
  | cnot (control target : Fin N)
  | x (wire : Fin N)
  | h (wire : Fin N)
  | t (wire : Fin N)
  | tadj (wire : Fin N)
  deriving DecidableEq, Repr

def instructionAdjoint {N : ℕ} : Instruction N → Instruction N
  | .rotate w z => .rotate w (rotationDataAdjoint z)
  | .cnot c t => .cnot c t
  | .x w => .x w
  | .h w => .h w
  | .t w => .tadj w
  | .tadj w => .t w

def wordAdjoint {N : ℕ} (word : List (Instruction N)) : List (Instruction N) :=
  word.reverse.map instructionAdjoint

/-- Interpretation is not called by any finite producer below. -/
noncomputable def interpret {N : ℕ} : Instruction N → ReflectionGate N
  | .rotate w z => .inl (w, realRotation z)
  | .cnot c t => .inr (c, t)
  | .x w => .inl (w, PauliX)
  | .h w => .inl (w, Hadamard)
  | .t w => .inl (w, tGate)
  | .tadj w => .inl (w, tGateAdj)

private theorem rz_adjoint (theta : ℝ) : (Rz theta)ᴴ = Rz (-theta) := by
  rw [Rz, Matrix.diagonal_conjTranspose, Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp ((theta : ℂ) * Complex.I)) =
      Complex.exp ((-theta : ℝ) * Complex.I)
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp

private theorem t_adjoint : tGateᴴ = tGateAdj := by
  exact rz_adjoint _

private theorem tadj_adjoint : tGateAdjᴴ = tGate := by
  rw [← t_adjoint, Matrix.conjTranspose_conjTranspose]

/-- Syntactic adjoints commute on every instruction, without legality premises.
Legality is still needed when interpreting a CNOT as a unitary operator. -/
theorem interpret_adjoint {N : ℕ} (g : Instruction N) :
    interpret (instructionAdjoint g) = reflectionGateAdjoint (interpret g) := by
  cases g with
  | rotate w z =>
    simp only [instructionAdjoint, interpret, reflectionGateAdjoint, realRotation_dataAdjoint]
  | cnot c t => rfl
  | x w =>
    have hx : PauliXᴴ = PauliX := permMatrix_conjTranspose Bool.not_not
    simp only [instructionAdjoint, interpret, reflectionGateAdjoint, hx]
  | h w =>
    simp only [instructionAdjoint, interpret, reflectionGateAdjoint, hadamard_conjTranspose]
  | t w =>
    simp only [instructionAdjoint, interpret, reflectionGateAdjoint, t_adjoint]
  | tadj w =>
    simp only [instructionAdjoint, interpret, reflectionGateAdjoint, tadj_adjoint]

theorem interpret_wordAdjoint {N : ℕ} (word : List (Instruction N)) :
    (wordAdjoint word).map interpret = reflectionAdjoint (word.map interpret) := by
  simp only [wordAdjoint, reflectionAdjoint, List.map_reverse, List.map_map,
    Function.comp_def, interpret_adjoint]

theorem wordAdjoint_length {N : ℕ} (word : List (Instruction N)) :
    (wordAdjoint word).length = word.length := by
  simp [wordAdjoint]

/-- The literal fifteen entries of Frozen toffoliLocalSteps. -/
def toffoliInstructions {N : ℕ} (a b t : Fin N) : List (Instruction N) :=
  [.h t, .cnot b t, .tadj t, .cnot a t, .t t,
   .cnot b t, .tadj t, .cnot a t, .t b, .t t,
   .h t, .cnot a b, .t a, .tadj b, .cnot a b]

theorem interpret_toffoliInstructions {N : ℕ} (a b t : Fin N) :
    (toffoliInstructions a b t).map interpret = toffoliLocalSteps a b t := by
  rfl

theorem toffoliInstructions_length {N : ℕ} (a b t : Fin N) :
    (toffoliInstructions a b t).length = 15 := rfl

def andFoldInstructions {N : ℕ} (flag : Fin N) :
    List (Fin N) → List (Fin N) → List (Instruction N)
  | c :: cs, w :: ws => toffoliInstructions flag c w ++ andFoldInstructions w cs ws
  | _, _ => []

theorem interpret_andFoldInstructions {N : ℕ} (flag : Fin N) (cs ws : List (Fin N)) :
    (andFoldInstructions flag cs ws).map interpret = subsetAndFold flag cs ws := by
  induction cs generalizing flag ws with
  | nil => rfl
  | cons c cs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [andFoldInstructions, subsetAndFold, List.map_append,
        interpret_toffoliInstructions, ih]

/-- Computable copies of the finite layout operations from the noncomputable
Frozen section; their equalities below preserve even off-frame behavior. -/
def activeWorks {N : ℕ} (S ws : List (Fin N)) : List (Fin N) := ws.take (S.length - 1)

theorem activeWorks_eq {N : ℕ} (S ws : List (Fin N)) :
    activeWorks S ws = subsetActiveWorks S ws := rfl

def flagWire {N : ℕ} (S : List (Fin N)) (t : Fin N) (ws : List (Fin N)) : Fin N :=
  match S with
  | [] => t
  | [c] => c
  | _ => (activeWorks S ws).getLastD t

theorem flagWire_eq {N : ℕ} (S : List (Fin N)) (t : Fin N) (ws : List (Fin N)) :
    flagWire S t ws = subsetFlagWireCorrected S t ws := rfl

def andLadderInstructions {N : ℕ} (S ws : List (Fin N)) : List (Instruction N) :=
  match S, activeWorks S ws with
  | c0 :: c1 :: cs, w :: rest =>
    toffoliInstructions c0 c1 w ++ andFoldInstructions w cs rest
  | _, _ => []

theorem interpret_andLadderInstructions {N : ℕ} (S ws : List (Fin N)) :
    (andLadderInstructions S ws).map interpret = subsetAndLadderCorrected S ws := by
  unfold andLadderInstructions
  rw [activeWorks_eq]
  cases S with
  | nil => rfl
  | cons a S =>
    cases S with
    | nil => rfl
    | cons b cs =>
      cases hw : subsetActiveWorks (a :: b :: cs) ws with
      | nil => simp only [subsetAndLadderCorrected, hw, List.map_nil]
      | cons w rest =>
        simp only [subsetAndLadderCorrected, hw, List.map_append,
          interpret_toffoliInstructions, interpret_andFoldInstructions]

def flipInstructions {N : ℕ} (wires : List (Fin N)) : List (Instruction N) :=
  wires.map Instruction.x

theorem interpret_flipInstructions {N : ℕ} (wires : List (Fin N)) :
    (flipInstructions wires).map interpret = knownFlipSteps wires := by
  simp only [flipInstructions, knownFlipSteps, List.map_map, Function.comp_def, interpret]

def maskInstructions {N : ℕ} (S : List (Fin N)) (pattern : Reg N) : List (Instruction N) :=
  flipInstructions (negativeWires S pattern)

theorem interpret_maskInstructions {N : ℕ} (S : List (Fin N)) (pattern : Reg N) :
    (maskInstructions S pattern).map interpret = maskSteps S pattern := by
  exact interpret_flipInstructions _

/-- Convert the existing finite rotation/CNOT syntax, without regenerating packets. -/
def liftRotationInstruction {N : ℕ} : RotationInstruction N → Instruction N
  | .rotate w z => .rotate w z
  | .cnot c t => .cnot c t

theorem interpret_liftRotationInstruction {N : ℕ} (g : RotationInstruction N) :
    interpret (liftRotationInstruction g) = interpretInstruction g := by
  cases g <;> rfl

def centralInstructions {N : ℕ} (c t : Fin N) (A D b : ℕ) : List (Instruction N) :=
  (controlledInstructions c t A D b).map liftRotationInstruction

theorem interpret_centralInstructions {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    (centralInstructions c t A D b).map interpret = controlledSteps c t A D b := by
  simpa only [centralInstructions, List.map_map, Function.comp_def,
    interpret_liftRotationInstruction] using interpret_controlledInstructions c t A D b

/-- One actual compute word is retained and its literal finite inverse is emitted. -/
def subsetInstructions {N : ℕ} (S ws : List (Fin N)) (t : Fin N) (A D b : ℕ) :
    List (Instruction N) :=
  let compute := andLadderInstructions S ws
  compute ++ centralInstructions (flagWire S t ws) t A D b ++ wordAdjoint compute

theorem interpret_subsetInstructions {N : ℕ} (S ws : List (Fin N)) (t : Fin N) (A D b : ℕ) :
    (subsetInstructions S ws t A D b).map interpret = subsetSteps S ws t A D b := by
  simp only [subsetInstructions, List.map_append, interpret_wordAdjoint,
    interpret_andLadderInstructions, interpret_centralInstructions, flagWire_eq, subsetSteps]

def prefixInstructions {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (A D b : ℕ) : List (Instruction N) :=
  let mask := maskInstructions S pattern
  mask ++ subsetInstructions S ws t A D b ++ wordAdjoint mask

theorem interpret_prefixInstructions {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (A D b : ℕ) :
    (prefixInstructions S pattern ws t A D b).map interpret = prefixSteps S pattern ws t A D b := by
  simp only [prefixInstructions, List.map_append, interpret_wordAdjoint,
    interpret_maskInstructions, interpret_subsetInstructions, prefixSteps]

theorem prefixInstructions_length {N : ℕ} (S : List (Fin N)) (pattern : Reg N)
    (ws : List (Fin N)) (t : Fin N) (A D b : ℕ) :
    (prefixInstructions S pattern ws t A D b).length =
      (prefixSteps S pattern ws t A D b).length := by
  simpa only [List.length_map] using
    congrArg List.length (interpret_prefixInstructions S pattern ws t A D b)

def finiteRootInstructions {N : ℕ} (t : Fin N) (A D b : ℕ) : List (Instruction N) :=
  (rootInstructions t A D b).map liftRotationInstruction

theorem finiteRootInstructions_length {N : ℕ} (t : Fin N) (A D b : ℕ) :
    (finiteRootInstructions t A D b).length = 1 := rfl

theorem interpret_finiteRootInstructions {N : ℕ} (t : Fin N) (A D b : ℕ) :
    (finiteRootInstructions t A D b).map interpret = rootSteps t A D b := by
  simp only [finiteRootInstructions, List.map_map, Function.comp_def,
    interpret_liftRotationInstruction, rootSteps]

end QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
