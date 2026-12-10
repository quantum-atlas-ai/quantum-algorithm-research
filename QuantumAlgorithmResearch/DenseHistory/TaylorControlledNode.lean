import QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation
import Qatlib.Concepts.RiskEstimation.PolyRotation.PolyControlledRotationCorrected
import Qatlib.Concepts.CircuitImpl.SqrtApprox.ControlledWireNorm
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CircuitImpl.SqrtApprox
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
Finite rational controlled probability nodes and their physical local words.

The primary packet uses b+1 bits. A second packet, on the rational half-angle
mass (den+cNum)/(2*den), uses b+2 bits. The actual central word is four local
gates V, CNOT, V†, CNOT. Its exact action is controlled V², and its distance
from the desired controlled square-root rotation is at most 4/2^b.

The positive-control subset consumer uses the existing actual clean AND word
and its actual adjoint. The operator comparison keeps precisely this extension
on dirty work sectors. No full-register matrix is an emitted elementary gate.

The remaining tree obligations are signed prefix masks, automatic weight-array
node generation, and the zero-input layer invariant. The positive-node word
below is not asserted to be an automatically derived probability tree.
The ideal/reference Euler word is only a mathematical comparison object; no
angle extraction is used in the actual packet word. `controlledInstructions`
is the executable four-instruction description; its interpretation is proved
equal to the matrix-valued `controlledSteps` used by the semantic consumers.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode

open Matrix Qatlib
open TaylorTreeRotation
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem plane_unitary (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    planeRotation c s ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    planeRotation_gram, h]
  simp

theorem plane_square (c s : ℝ) :
    planeRotation c s * planeRotation c s =
      planeRotation (c ^ 2 - s ^ 2) (2 * c * s) := by
  ext i j
  cases i <;> cases j <;> simp [planeRotation, Matrix.mul_apply] <;> ring

theorem plane_flip_adjoint (c s : ℝ) :
    PauliX * (planeRotation c s)ᴴ * PauliX = planeRotation c s := by
  ext i j
  cases i <;> cases j <;>
    simp [planeRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      PauliX, permMatrix]

theorem packet_cNum_le_den (A D b : ℕ) :
    (packet A D b).cNum ≤ (packet A D b).den := by
  dsimp [packet]
  omega

/-- The finite second packet; both arguments are emitted natural numbers. -/
def halfPacket (A D b : ℕ) : RawRotation :=
  let p := packet A D (b + 1)
  packet (p.den + p.cNum) (2 * p.den) (b + 2)

def halfRotation (A D b : ℕ) : Matrix Bool Bool ℂ :=
  realRotation (halfPacket A D b).data

/-- A rational 2x2 matrix, not an unspecified square root. -/
noncomputable def nodeRotation (A D b : ℕ) : Matrix Bool Bool ℂ :=
  halfRotation A D b * halfRotation A D b

noncomputable def idealRotation (A D : ℕ) : Matrix Bool Bool ℂ :=
  planeRotation (Real.sqrt ((A : ℝ) / D)) (Real.sqrt (1 - (A : ℝ) / D))

theorem halfRotation_unitary (A D b : ℕ) :
    halfRotation A D b ∈ Matrix.unitaryGroup Bool ℂ := by
  exact packet_unitary _ _ _

theorem nodeRotation_unitary (A D b : ℕ) :
    nodeRotation A D b ∈ Matrix.unitaryGroup Bool ℂ :=
  (Matrix.unitaryGroup Bool ℂ).mul_mem
    (halfRotation_unitary A D b) (halfRotation_unitary A D b)

theorem idealRotation_unitary (A D : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    idealRotation A D ∈ Matrix.unitaryGroup Bool ℂ := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : (A : ℝ) / D ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast hAD)
  apply plane_unitary
  rw [Real.sq_sqrt (by positivity : 0 ≤ (A : ℝ) / D),
    Real.sq_sqrt (by linarith : 0 ≤ 1 - (A : ℝ) / D)]
  ring

/-- The mathematical half-angle reference squares to the actual primary packet.
Its roots are never inputs to the actual gate generator. -/
theorem primary_half_square (A D b : ℕ) :
    let p := packet A D (b + 1)
    let a : ℝ := ((p.den + p.cNum : ℕ) : ℝ) / ((2 * p.den : ℕ) : ℝ)
    planeRotation (Real.sqrt a) (Real.sqrt (1 - a)) *
        planeRotation (Real.sqrt a) (Real.sqrt (1 - a)) = realRotation p.data := by
  dsimp only
  let p := packet A D (b + 1)
  let c : ℝ := (p.data.1 : ℝ)
  let s : ℝ := (p.data.2 : ℝ)
  let a : ℝ := ((p.den + p.cNum : ℕ) : ℝ) / ((2 * p.den : ℕ) : ℝ)
  have hd : (0 : ℝ) < p.den := by exact_mod_cast packet_den_pos A D (b + 1)
  have hc0 : 0 ≤ c := by dsimp [c, RawRotation.data]; positivity
  have hs0 : 0 ≤ s := by dsimp [s, RawRotation.data]; positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s, p]
    exact_mod_cast packet_norm A D (b + 1)
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have ha : a = (1 + c) / 2 := by
    dsimp [a, c, RawRotation.data]
    push_cast
    field_simp [hd.ne']
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  have hx := Real.sq_sqrt ha0
  have hy := Real.sq_sqrt (by linarith : 0 ≤ 1 - a)
  have hxy : 2 * Real.sqrt a * Real.sqrt (1 - a) = s := by
    have he : (2 * Real.sqrt a * Real.sqrt (1 - a)) ^ 2 = s ^ 2 := by
      calc
        _ = 4 * (Real.sqrt a) ^ 2 * (Real.sqrt (1 - a)) ^ 2 := by ring
        _ = 4 * a * (1 - a) := by rw [hx, hy]
        _ = s ^ 2 := by rw [ha]; nlinarith [hcs]
    have hp : 0 ≤ 2 * Real.sqrt a * Real.sqrt (1 - a) := by positivity
    nlinarith
  change planeRotation (Real.sqrt a) (Real.sqrt (1 - a)) *
      planeRotation (Real.sqrt a) (Real.sqrt (1 - a)) = realRotation p.data
  rw [plane_square, hx, hy, hxy, realRotation_eq_plane]
  congr 1
  dsimp only [c] at ha
  linarith

/-- The whole 2x2 operator error of the finite node generator. -/
theorem nodeRotation_error (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖nodeRotation A D b - idealRotation A D‖ ≤ 4 / (2 : ℝ) ^ b := by
  let p := packet A D (b + 1)
  let a : ℝ := ((p.den + p.cNum : ℕ) : ℝ) / ((2 * p.den : ℕ) : ℝ)
  let H := planeRotation (Real.sqrt a) (Real.sqrt (1 - a))
  have hpden : 0 < 2 * p.den := by
    have hp := packet_den_pos A D (b + 1)
    dsimp only [p]
    omega
  have hple : p.den + p.cNum ≤ 2 * p.den := by
    have hp := packet_cNum_le_den A D (b + 1)
    dsimp only [p]
    omega
  have hH : H ∈ Matrix.unitaryGroup Bool ℂ :=
    idealRotation_unitary _ _ hpden hple
  have he : ‖halfRotation A D b - H‖ ≤ 4 / (2 : ℝ) ^ (b + 2) :=
    packet_rotation_error _ _ _ hpden hple
  have hs : H * H = realRotation p.data := primary_half_square A D b
  have hsq : ‖nodeRotation A D b - realRotation p.data‖ ≤
      2 * (4 / (2 : ℝ) ^ (b + 2)) := by
    rw [← hs]
    have h := l2_norm_pow_sub_pow_le (halfRotation A D b) H
      (l2_norm_unitary_le_one (halfRotation_unitary A D b))
      (l2_norm_unitary_le_one hH) 2
    simp only [pow_two, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hprimary : ‖realRotation p.data - idealRotation A D‖ ≤
      4 / (2 : ℝ) ^ (b + 1) := packet_rotation_error A D (b + 1) hD hAD
  calc
    _ ≤ ‖nodeRotation A D b - realRotation p.data‖ +
          ‖realRotation p.data - idealRotation A D‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * (4 / (2 : ℝ) ^ (b + 2)) + 4 / (2 : ℝ) ^ (b + 1) :=
      add_le_add hsq hprimary
    _ = 4 / (2 : ℝ) ^ b := by
      rw [pow_add, pow_add]
      norm_num
      field_simp; ring

/-- Exactly four emitted local gates, sharing the same V and its literal adjoint. -/
noncomputable def controlledSteps {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    List (ReflectionGate N) :=
  [.inl (t, halfRotation A D b), .inr (c, t),
    .inl (t, (halfRotation A D b)ᴴ), .inr (c, t)]

theorem controlledSteps_legal {N : ℕ} (c t : Fin N) (hct : c ≠ t) (A D b : ℕ) :
    reflectionLegal (controlledSteps c t A D b) := by
  intro g hg
  simp only [controlledSteps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact halfRotation_unitary A D b
  · exact hct
  · exact reflectionGateAdjoint_legal (.inl (t, halfRotation A D b))
      (halfRotation_unitary A D b)
  · exact hct

theorem controlledSteps_length {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    (controlledSteps c t A D b).length = 4 := rfl

/-- Finite inverse data: no complex-matrix operation or new numerical producer. -/
def rotationDataAdjoint (z : GaussianRat) : GaussianRat := (z.1, -z.2)

theorem realRotation_dataAdjoint (z : GaussianRat) :
    realRotation (rotationDataAdjoint z) = (realRotation z)ᴴ := by
  ext i j
  cases i <;> cases j <;>
    simp [rotationDataAdjoint, realRotation, Matrix.conjTranspose_apply]

/-- A genuinely finite local description: wire addresses and rational rotation
coordinates, or a CNOT tag with two wire addresses. -/
inductive RotationInstruction (N : ℕ) where
  | rotate (wire : Fin N) (data : GaussianRat)
  | cnot (control target : Fin N)
  deriving DecidableEq, Repr

/-- Evaluate the half packet once and reuse its exact finite adjoint data. -/
def controlledInstructions {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    List (RotationInstruction N) :=
  let z := (halfPacket A D b).data
  List.cons (RotationInstruction.rotate t z)
    (List.cons (RotationInstruction.cnot c t)
      (List.cons (RotationInstruction.rotate t (rotationDataAdjoint z))
        (List.cons (RotationInstruction.cnot c t) List.nil)))

/-- Mathematical interpretation only; this does not enter the finite generator. -/
noncomputable def interpretInstruction {N : ℕ} : RotationInstruction N → ReflectionGate N
  | .rotate w z => .inl (w, realRotation z)
  | .cnot c t => .inr (c, t)

theorem controlledInstructions_length {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    (controlledInstructions c t A D b).length = 4 := rfl

/-- The same four instructions, not an unrelated finite surrogate. -/
theorem interpret_controlledInstructions {N : ℕ} (c t : Fin N) (A D b : ℕ) :
    (controlledInstructions c t A D b).map interpretInstruction = controlledSteps c t A D b := by
  simp only [controlledInstructions, List.map_cons, List.map_nil, interpretInstruction,
    realRotation_dataAdjoint, controlledSteps, halfRotation]

/-- Exact semantics on every physical background, with no clean-work assumption. -/
theorem controlledSteps_action {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (A D b : ℕ) (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run 1 (reflectionCompile (controlledSteps c t A D b)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x c then nodeRotation A D b else 1) φ) := by
  simp only [controlledSteps, reflectionCompile, List.map_cons, List.map_nil,
    run_gate, run_nil, reflectionGateMatrix]
  rw [multiWireState_single, multiWireState_cnot c t hct, multiWireState_single,
    multiWireState_cnot c t hct]
  cases hx : x c
  · simp only [Bool.false_eq_true, if_false, applyGate_one]
    rw [← applyGate_mul, show (halfRotation A D b)ᴴ * halfRotation A D b = 1
      from (halfRotation_unitary A D b).1, applyGate_one]
  · simp only [if_true, ← applyGate_mul]
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hf : PauliX * (halfRotation A D b)ᴴ * PauliX = halfRotation A D b := by
      rw [halfRotation, realRotation_eq_plane]
      exact plane_flip_adjoint _ _
    rw [hf]
    rfl

/-- Lifting a controlled difference is contractive on the complete physical space.
The fiber premises below will be discharged by the actual four-gate word. -/
theorem controlled_distance {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (U V : Matrix Bool Bool ℂ) (G H : Matrix (Reg N) (Reg N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hH : H ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hGact : ∀ x φ, ApplyGate G (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x c then V else 1) φ))
    (hHact : ∀ x φ, ApplyGate H (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x c then U else 1) φ)) :
    ‖G - H‖ ≤ ‖V - U‖ := by
  have hadj (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
      ApplyGate Hᴴ (multiWireState t x φ) =
        multiWireState t x (ApplyGate (if x c then Uᴴ else 1) φ) := by
    have h := hHact x (ApplyGate (if x c then Uᴴ else 1) φ)
    have hc : ApplyGate (if x c then U else 1)
        (ApplyGate (if x c then Uᴴ else 1) φ) = φ := by
      cases x c <;> simp only [Bool.false_eq_true, if_false, if_true,
        ← applyGate_mul, applyGate_one]
      rw [show U * Uᴴ = 1 from hU.2, applyGate_one]
    rw [hc] at h
    rw [← h, ← applyGate_mul, show Hᴴ * H = 1 from hH.1, applyGate_one]
  have hprod (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
      ApplyGate (Hᴴ * G) (multiWireState t x φ) =
        multiWireState t x (ApplyGate (if x c then Uᴴ * V else 1) φ) := by
    rw [applyGate_mul, hGact, hadj]
    cases x c <;> simp only [Bool.false_eq_true, if_false, if_true,
      ← applyGate_mul, Matrix.one_mul]
  have hd := Qatlib.Concepts.CircuitImpl.SqrtApprox.elementary_controlled_distance
    1 (fun _ => c) t (fun _ _ => hct) (Uᴴ * V) (Hᴴ * G)
    (by intro x φ; simpa [noWorkPrefixAnd] using hprod x φ)
  have hleft : H * (Hᴴ * G - 1) = G - H := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, show H * Hᴴ = 1 from hH.2]
    simp
  have hright : Uᴴ * (V - U) = Uᴴ * V - 1 := by
    rw [Matrix.mul_sub, show Uᴴ * U = 1 from hU.1]
  calc
    ‖G - H‖ = ‖H * (Hᴴ * G - 1)‖ := by rw [hleft]
    _ ≤ ‖Hᴴ * G - 1‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hH))
    _ ≤ ‖Uᴴ * V - 1‖ := hd
    _ = ‖Uᴴ * (V - U)‖ := by rw [hright]
    _ ≤ ‖V - U‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one hU))

/-- Only the reference uses exact Euler extraction; actual gates are finite packets. -/
noncomputable def referenceControlledSteps {N : ℕ} (c t : Fin N) (A D : ℕ) :
    List (ReflectionGate N) :=
  multiKnownPairSteps c t (knownQubitAnglesOfUnitary (idealRotation A D))

theorem controlledSteps_error {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖reflectionProgramMatrix (controlledSteps c t A D b) -
        reflectionProgramMatrix (referenceControlledSteps c t A D)‖ ≤ 4 / (2 : ℝ) ^ b := by
  have hU := idealRotation_unitary A D hD hAD
  have hp := (knownQubitEuler_explicit_angles_cover_unitaries _ hU).1
  refine (controlled_distance c t hct (idealRotation A D) (nodeRotation A D b)
    _ _ hU (reflectionProgramMatrix_unitary _
      (multiKnownPairSteps_legal c t hct _)) ?_ ?_).trans
    (nodeRotation_error A D b hD hAD)
  · intro x φ
    simpa only [run_reflectionCompile] using controlledSteps_action c t hct A D b x φ
  · intro x φ
    simpa only [run_reflectionCompile, hp, referenceControlledSteps] using
      multiKnownPairSteps_action c t hct (knownQubitAnglesOfUnitary (idealRotation A D)) x φ

/-- Complete central-node consumer of the computable instruction generator. -/
theorem controlledInstructions_correct {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    (controlledInstructions c t A D b).length = 4 ∧
    reflectionLegal ((controlledInstructions c t A D b).map interpretInstruction) ∧
    reflectionProgramMatrix ((controlledInstructions c t A D b).map interpretInstruction) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    ‖reflectionProgramMatrix ((controlledInstructions c t A D b).map interpretInstruction) -
      reflectionProgramMatrix (referenceControlledSteps c t A D)‖ ≤ 4 / (2 : ℝ) ^ b := by
  rw [interpret_controlledInstructions]
  have hl := controlledSteps_legal c t hct A D b
  exact ⟨controlledInstructions_length c t A D b, hl, reflectionProgramMatrix_unitary _ hl,
    controlledSteps_error c t hct A D b hD hAD⟩

/-- One nonempty positive-prefix tree node, with actual compute and uncompute. -/
noncomputable def subsetSteps {N : ℕ} (S ws : List (Fin N)) (t : Fin N) (A D b : ℕ) :
    List (ReflectionGate N) :=
  subsetAndLadderCorrected S ws ++
    controlledSteps (subsetFlagWireCorrected S t ws) t A D b ++
    reflectionAdjoint (subsetAndLadderCorrected S ws)

noncomputable def referenceSubsetSteps {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (A D : ℕ) : List (ReflectionGate N) :=
  subsetAndLadderCorrected S ws ++
    referenceControlledSteps (subsetFlagWireCorrected S t ws) t A D ++
    reflectionAdjoint (subsetAndLadderCorrected S ws)

theorem subsetSteps_legal_cost {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (hn : S ≠ []) (A D b : ℕ) :
    reflectionLegal (subsetSteps S ws t A D b) ∧
      (subsetSteps S ws t A D b).length = 30 * (S.length - 1) + 4 := by
  have hl := (subsetAndLadderCorrected_transport S ws t h).1
  constructor
  · simp only [subsetSteps, reflectionLegal_append]
    exact ⟨⟨hl, controlledSteps_legal _ _
      (subsetFlagWireCorrected_ne S ws t h hn) A D b⟩, reflectionAdjoint_legal _ hl⟩
  · simp only [subsetSteps, List.length_append, reflectionAdjoint_length,
      controlledSteps_length, subsetAndLadderCorrected_length S ws h.2.2.1]
    omega

theorem subsetSteps_action {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (hn : S ≠ []) (A D b : ℕ)
    (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) (hc : ∀ w ∈ ws, x w = false) :
    Run 1 (reflectionCompile (subsetSteps S ws t A D b)) (multiWireState t x φ) =
      multiWireState t x
        (ApplyGate (if subsetControlTrue S x then nodeRotation A D b else 1) φ) := by
  simp only [subsetSteps, reflectionCompile_append, run_append]
  rw [subsetAndLadderCorrected_fiber S ws t h x φ,
    controlledSteps_action _ _ (subsetFlagWireCorrected_ne S ws t h hn),
    subsetLadderBasisCorrected_flag S ws t h hn x hc,
    subsetAndLadderCorrected_uncompute S ws t h x]

/-- This is a whole-operator bound, including dirty workspace. Both sides keep
the same actual AND ladder; clean-frame semantics is not used in this proof. -/
theorem subsetSteps_error {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (hn : S ≠ [])
    (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    ‖reflectionProgramMatrix (subsetSteps S ws t A D b) -
        reflectionProgramMatrix (referenceSubsetSteps S ws t A D)‖ ≤ 4 / (2 : ℝ) ^ b := by
  let C := reflectionProgramMatrix (subsetAndLadderCorrected S ws)
  have hC := reflectionProgramMatrix_unitary _
    (subsetAndLadderCorrected_transport S ws t h).1
  have hnC : ‖C‖ ≤ 1 := l2_norm_unitary_le_one hC
  have hnCa : ‖Cᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hnC
  have he := controlledSteps_error (subsetFlagWireCorrected S t ws) t
    (subsetFlagWireCorrected_ne S ws t h hn) A D b hD hAD
  simp only [subsetSteps, referenceSubsetSteps, reflectionProgramMatrix_append,
    reflectionAdjoint_matrix _ (subsetAndLadderCorrected_transport S ws t h).1]
  change ‖Cᴴ * (_ * C) - Cᴴ * (_ * C)‖ ≤ _
  rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_assoc]
  exact (l2_norm_sandwich_le _ _ _ hnCa hnC).trans he

/-- A genuine natural-weight consumer: the active branch has the desired two
square-root amplitudes, while its actual local word has the proved operator
error and literal gate count. Both input weights may be zero individually. -/
theorem weighted_two_leaf_node {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (w : Bool → ℕ) (b : ℕ) (hw : 0 < w false + w true) :
    reflectionLegal (controlledSteps c t (w false) (w false + w true) b) ∧
    (controlledSteps c t (w false) (w false + w true) b).length = 4 ∧
    reflectionProgramMatrix (controlledSteps c t (w false) (w false + w true) b) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    ‖reflectionProgramMatrix (controlledSteps c t (w false) (w false + w true) b) -
      reflectionProgramMatrix (referenceControlledSteps c t (w false) (w false + w true))‖
        ≤ 4 / (2 : ℝ) ^ b ∧
    ApplyGate (idealRotation (w false) (w false + w true)) (Qatlib.Foundations.PureStateMath.Ket false) =
      fun z => ((Real.sqrt ((w z : ℝ) / (w false + w true : ℕ)) : ℝ) : ℂ) := by
  have hl := controlledSteps_legal c t hct (w false) (w false + w true) b
  refine ⟨hl, rfl, reflectionProgramMatrix_unitary _ hl,
    controlledSteps_error c t hct _ _ b hw (Nat.le_add_right _ _), ?_⟩
  have hd : (w false + w true : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (w false + w true : ℕ) := by exact_mod_cast hw
    simpa only [Nat.cast_add] using this.ne'
  have hr : 1 - (w false : ℝ) / (w false + w true) =
      (w true : ℝ) / (w false + w true) := by field_simp [hd]; ring
  funext z
  cases z <;> simp [idealRotation, planeRotation, ApplyGate, Matrix.mulVec,
    dotProduct, Qatlib.Foundations.PureStateMath.Ket, hr]

/-- Structural allocation and arithmetic domain only: no correctness or error
claim is stored in a node. Zero-mass nodes are to be omitted by a future tree
enumerator. Every retained node will derive these arithmetic facts from sums. -/
structure PositiveNode (N : ℕ) where
  controls : List (Fin N)
  works : List (Fin N)
  target : Fin N
  leftMass : ℕ
  totalMass : ℕ
  frame : subsetRotationFrameCorrected controls target works
  nonempty : controls ≠ []
  positive : 0 < totalMass
  bounded : leftMass ≤ totalMass

noncomputable def PositiveNode.steps {N : ℕ} (v : PositiveNode N) (b : ℕ) :
    List (ReflectionGate N) :=
  subsetSteps v.controls v.works v.target v.leftMass v.totalMass b

noncomputable def PositiveNode.referenceSteps {N : ℕ} (v : PositiveNode N) :
    List (ReflectionGate N) :=
  referenceSubsetSteps v.controls v.works v.target v.leftMass v.totalMass

theorem PositiveNode.legal {N : ℕ} (v : PositiveNode N) (b : ℕ) :
    reflectionLegal (v.steps b) :=
  (subsetSteps_legal_cost _ _ _ v.frame v.nonempty _ _ b).1

theorem PositiveNode.reference_legal {N : ℕ} (v : PositiveNode N) :
    reflectionLegal v.referenceSteps := by
  have hl := (subsetAndLadderCorrected_transport _ _ _ v.frame).1
  simp only [PositiveNode.referenceSteps, referenceSubsetSteps, reflectionLegal_append]
  exact ⟨⟨hl, multiKnownPairSteps_legal _ _
    (subsetFlagWireCorrected_ne _ _ _ v.frame v.nonempty) _⟩,
      reflectionAdjoint_legal _ hl⟩

theorem PositiveNode.error {N : ℕ} (v : PositiveNode N) (b : ℕ) :
    ‖reflectionProgramMatrix (v.steps b) - reflectionProgramMatrix v.referenceSteps‖ ≤
      4 / (2 : ℝ) ^ b :=
  subsetSteps_error _ _ _ v.frame v.nonempty _ _ b v.positive v.bounded

/-- The actual chronological concatenation, not a macro-gate list. -/
noncomputable def nodeWord {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    List (ReflectionGate N) := vs.flatMap (fun v => v.steps b)

noncomputable def referenceNodeWord {N : ℕ} (vs : List (PositiveNode N)) :
    List (ReflectionGate N) := vs.flatMap (fun v => v.referenceSteps)

theorem nodeWord_legal {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    reflectionLegal (nodeWord vs b) := by
  intro g hg
  obtain ⟨v, _, hg⟩ := List.mem_flatMap.mp hg
  exact v.legal b g hg

theorem nodeWord_unitary {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    reflectionProgramMatrix (nodeWord vs b) ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ (nodeWord_legal vs b)

theorem flatMap_matrix {N : ℕ} {J : Type} (vs : List J)
    (steps : J → List (ReflectionGate N)) :
    reflectionProgramMatrix (vs.flatMap steps) =
      (vs.reverse.map (fun v => reflectionProgramMatrix (steps v))).prod := by
  induction vs with
  | nil => simp [reflectionProgramMatrix]
  | cons v vs ih =>
    simp only [List.flatMap_cons, reflectionProgramMatrix_append, ih,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]

/-- The entire actual local word has the requested node-count error, on the
whole physical register. This does not assert that arbitrary input node lists
constitute a complete probability tree. -/
theorem nodeWord_error {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    ‖reflectionProgramMatrix (nodeWord vs b) -
      reflectionProgramMatrix (referenceNodeWord vs)‖ ≤
        4 * (vs.length : ℝ) / (2 : ℝ) ^ b := by
  simp only [nodeWord, referenceNodeWord, flatMap_matrix]
  have h := l2_norm_list_map_prod_sub_prod_le_of_le vs.reverse
    (fun v => reflectionProgramMatrix (v.steps b))
    (fun v => reflectionProgramMatrix v.referenceSteps) (4 / (2 : ℝ) ^ b)
    (fun v _ => l2_norm_unitary_le_one (reflectionProgramMatrix_unitary _ (v.legal b)))
    (fun v _ => l2_norm_unitary_le_one (reflectionProgramMatrix_unitary _ v.reference_legal))
    (fun v _ => v.error b)
  simp only [List.length_reverse] at h
  calc
    _ ≤ (vs.length : ℝ) * (4 / (2 : ℝ) ^ b) := h
    _ = 4 * (vs.length : ℝ) / (2 : ℝ) ^ b := by ring

theorem nodeWord_length {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    (nodeWord vs b).length =
      (vs.map (fun v => 30 * (v.controls.length - 1) + 4)).sum := by
  induction vs with
  | nil => simp [nodeWord]
  | cons v vs ih =>
    change (v.steps b ++ nodeWord vs b).length = _
    rw [List.length_append, ih]
    simp only [List.map_cons, List.sum_cons]
    rw [show (v.steps b).length = 30 * (v.controls.length - 1) + 4 from
      (subsetSteps_legal_cost _ _ _ v.frame v.nonempty _ _ b).2]

end QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode
