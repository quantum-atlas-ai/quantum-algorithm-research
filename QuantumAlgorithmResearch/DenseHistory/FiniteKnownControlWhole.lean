import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlReference
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlDiscrete
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlHadamard
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlCanonicalDiscrete
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Whole-word paid external control on the actual outer+old prefix and the same
single additional clean AND scratch. Actual finite constructors are those
of FiniteKnownControlWord. The reference matrices here are proof objects and
do not enter an executed constructor or create an uncharged control oracle.

The actual finite rotation-prefix matrix is retained as a unitary reference,
so every component and the complete word intertwine the same J exactly.
Only comparison of that prefix reference with the original controlled gate
is approximate. Consequently all physical output wires are covered and the
new scratch is restored exactly, rather than approximately reinitialized.
Every old wire and the external control may be arbitrarily entangled.

The full-output error is 4 times the actual number of rotation occurrences
divided by 2^b. Literal inversion has the same bound and the same paid word
length. Empty words and N=0 are retained. Original gate legality is necessary:
the aliased-CNOT empty fallback is not a correctness statement.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole

open Matrix Qatlib TaylorFiniteInstructions
open TaylorInstructionEmbedding
open FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Matrix.Norms.L2Operator

def rotationFlag {N : ℕ} : Instruction N → ℕ
  | .rotate _ _ => 1
  | _ => 0

/-- Counts occurrences, not distinct data packets or distinct rotation values. -/
def rotationCount {N : ℕ} (word : List (Instruction N)) : ℕ :=
  (word.map rotationFlag).sum

@[simp] theorem rotationCount_nil (N : ℕ) : rotationCount ([] : List (Instruction N))=0 := rfl

theorem rotationCount_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) :
    rotationCount (g::word)=rotationFlag g+rotationCount word := rfl

theorem rotationCount_le_length {N : ℕ} (word : List (Instruction N)) :
    rotationCount word≤word.length := by
  induction word with
  | nil => simp [rotationCount]
  | cons g word ih =>
    rw [rotationCount_cons,List.length_cons]
    cases g <;> simp only [rotationFlag] <;> omega

/-- The actual finite prefix rotation is retained exactly. All constant
components use the shared canonical controlled reference. -/
noncomputable def stepReference {N : ℕ} (b : ℕ) : Instruction N →
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ
  | .rotate t z => matrix (rotationPrefix t z b)
  | g => gateReference g

/-- Actual component equality on every output coordinate, with only the
additional AND scratch initialized by J. No gate-action law is an input. -/
theorem step_intertwining {N : ℕ} (g : Instruction N) (b : ℕ)
    (hg : reflectionGateLegal (interpret g)) :
    matrix (stepWord b g)*cleanFrame N=cleanFrame N*stepReference b g := by
  cases g with
  | rotate t z => exact rotation_intertwining t z b
  | cnot c t =>
    exact FiniteKnownControlCanonicalDiscrete.canonical_cnot_intertwining c t hg b
  | x t => exact FiniteKnownControlCanonicalDiscrete.canonical_x_intertwining t b
  | h t => exact FiniteKnownControlHadamard.h_intertwining t b
  | t t =>
    change matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT false))*
        cleanFrame N=cleanFrame N*controlLift N (wireGate N t tGate)
    simpa only [phaseReference_eq_controlLift, Bool.false_eq_true, if_false] using
      phase_intertwining t false
  | tadj t =>
    change matrix (renameWord (localFin3 t) (FiniteKnownControlConstants.controlledT true))*
        cleanFrame N=cleanFrame N*controlLift N (wireGate N t tGateAdj)
    simpa only [phaseReference_eq_controlLift, if_true] using phase_intertwining t true

theorem stepReference_unitary {N : ℕ} (g : Instruction N) (b : ℕ)
    (hg : reflectionGateLegal (interpret g)) :
    stepReference b g ∈ Matrix.unitaryGroup (Reg (N+1)) ℂ :=
  reference_unitary_of_intertwining _ _ _
    (reflectionProgramMatrix_unitary _ (stepWord_legal g b))
    (cleanFrame_isometry N) (step_intertwining g b hg)

/-- The only approximation is against the original finite rotation. Its
finite norm condition is derived from original gate legality. -/
theorem stepReference_error {N : ℕ} (g : Instruction N) (b : ℕ)
    (hg : reflectionGateLegal (interpret g)) :
    ‖stepReference b g-gateReference g‖≤4*(rotationFlag g:ℝ)/(2:ℝ)^b := by
  cases g with
  | rotate t z =>
    have hz : z.1^2+z.2^2=1 := FiniteKnownControlRotation.norm_of_realRotation_unitary z hg
    have he := rotation_reference_error t z b hz
    rw [rotation_controlledMatrix_eq_controlLift t (TaylorTreeRotation.realRotation z)
      (TaylorTreeRotation.realRotation_unitary z hz)] at he
    simpa only [stepReference,gateReference,rotationFlag,interpret,reflectionGateMatrix,
      Nat.cast_one,mul_one] using he
  | cnot c t => simp [stepReference,rotationFlag]
  | x t => simp [stepReference,rotationFlag]
  | h t => simp [stepReference,rotationFlag]
  | t t => simp [stepReference,rotationFlag]
  | tadj t => simp [stepReference,rotationFlag]

/-- Chronological reference composition, with the head acting first. -/
noncomputable def referenceWord {N : ℕ} : List (Instruction N) → ℕ →
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ
  | [], _ => 1
  | g::word, b => referenceWord word b*stepReference b g

@[simp] theorem referenceWord_nil (N b : ℕ) : referenceWord ([] : List (Instruction N)) b=1 := rfl

theorem referenceWord_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) (b : ℕ) :
    referenceWord (g::word) b=referenceWord word b*stepReference b g := rfl

private theorem matrix_cons {N : ℕ} (g : Instruction N) (word : List (Instruction N)) :
    matrix (g::word)=matrix word*reflectionGateMatrix (interpret g) := rfl

private theorem head_legal {N : ℕ} (g : Instruction N) (word : List (Instruction N))
    (hw : reflectionLegal ((g::word).map interpret)) : reflectionGateLegal (interpret g) :=
  hw _ (List.mem_cons_self)

private theorem tail_legal {N : ℕ} (g : Instruction N) (word : List (Instruction N))
    (hw : reflectionLegal ((g::word).map interpret)) : reflectionLegal (word.map interpret) := by
  intro d hd
  exact hw d (List.mem_cons_of_mem _ hd)

/-- Exact complete physical strong intertwining. In particular, all coherent
outputs lie in the same zero-new-scratch frame; no resetting occurs. -/
theorem controlWord_intertwining {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    matrix (controlWord word b)*cleanFrame N=cleanFrame N*referenceWord word b := by
  induction word with
  | nil => simp [controlWord,matrix,referenceWord,reflectionProgramMatrix]
  | cons g word ih =>
    rw [controlWord_cons,matrix_append,referenceWord_cons]
    exact compose_intertwining _ _ _ _ _
      (step_intertwining g b (head_legal g word hw)) (ih (tail_legal g word hw))

theorem referenceWord_unitary {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    referenceWord word b ∈ Matrix.unitaryGroup (Reg (N+1)) ℂ :=
  reference_unitary_of_intertwining _ _ _ (controlWord_unitary word b)
    (cleanFrame_isometry N) (controlWord_intertwining word b hw)

/-- Literal inverse of the very same emitted word, not a separately rounded
controller of the inverse input. The strong law retains the same J. -/
theorem controlWord_inverse_intertwining {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    matrix (wordAdjoint (controlWord word b))*cleanFrame N=
      cleanFrame N*(referenceWord word b)ᴴ := by
  rw [matrix_wordAdjoint _ (controlWord_legal word b)]
  exact adjoint_intertwining _ _ _ (controlWord_unitary word b)
    (referenceWord_unitary word b hw) (controlWord_intertwining word b hw)

/-- Complete reference error in the outer+old L2 operator norm. Each rotation
occurrence is paid once; constants contribute exactly zero. -/
theorem referenceWord_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    ‖referenceWord word b-controlLift N (matrix word)‖≤4*(rotationCount word:ℝ)/(2:ℝ)^b := by
  induction word with
  | nil => simp [referenceWord,matrix,rotationCount,reflectionProgramMatrix,controlLift_one]
  | cons g word ih =>
    have hg := head_legal g word hw
    have ht := tail_legal g word hw
    have hs : ‖stepReference b g‖≤1 := l2_norm_unitary_le_one (stepReference_unitary g b hg)
    have hc : ‖controlLift N (matrix word)‖≤1 :=
      l2_norm_unitary_le_one (controlLift_unitary N _ (reflectionProgramMatrix_unitary _ ht))
    rw [referenceWord_cons,matrix_cons,controlLift_mul]
    change ‖referenceWord word b*stepReference b g-
      controlLift N (matrix word)*gateReference g‖≤_
    calc
      _≤‖referenceWord word b-controlLift N (matrix word)‖*‖stepReference b g‖+
          ‖controlLift N (matrix word)‖*‖stepReference b g-gateReference g‖ :=
        l2_norm_mul_sub_mul_le _ _ _ _
      _≤‖referenceWord word b-controlLift N (matrix word)‖*1+
          1*‖stepReference b g-gateReference g‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      _=‖referenceWord word b-controlLift N (matrix word)‖+
          ‖stepReference b g-gateReference g‖ := by ring
      _≤4*(rotationCount word:ℝ)/(2:ℝ)^b+4*(rotationFlag g:ℝ)/(2:ℝ)^b :=
        add_le_add (ih ht) (stepReference_error g b hg)
      _=4*(rotationCount (g::word):ℝ)/(2:ℝ)^b := by
        rw [rotationCount_cons,Nat.cast_add]
        ring

theorem inverse_referenceWord_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    ‖(referenceWord word b)ᴴ-controlLift N ((matrix word)ᴴ)‖≤
      4*(rotationCount word:ℝ)/(2:ℝ)^b := by
  rw [← controlLift_adjoint,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  exact referenceWord_error word b hw

/-- Rectangular full-output operator estimate, retaining the real clean J
on the input. This is stronger than a compressed-corner estimate. -/
theorem controlWord_operator_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    ‖matrix (controlWord word b)*cleanFrame N-
      cleanFrame N*controlLift N (matrix word)‖≤4*(rotationCount word:ℝ)/(2:ℝ)^b := by
  rw [controlWord_intertwining word b hw,← Matrix.mul_sub]
  calc
    _≤‖cleanFrame N‖*‖referenceWord word b-controlLift N (matrix word)‖ := Matrix.l2_opNorm_mul _ _
    _≤1*‖referenceWord word b-controlLift N (matrix word)‖ :=
      mul_le_mul_of_nonneg_right (isometry_norm_le (cleanFrame_isometry N)) (norm_nonneg _)
    _≤4*(rotationCount word:ℝ)/(2:ℝ)^b := by
      simpa only [one_mul] using referenceWord_error word b hw

theorem controlWord_inverse_operator_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) :
    ‖matrix (wordAdjoint (controlWord word b))*cleanFrame N-
      cleanFrame N*controlLift N ((matrix word)ᴴ)‖≤4*(rotationCount word:ℝ)/(2:ℝ)^b := by
  rw [controlWord_inverse_intertwining word b hw,← Matrix.mul_sub]
  calc
    _≤‖cleanFrame N‖*‖(referenceWord word b)ᴴ-controlLift N ((matrix word)ᴴ)‖ := Matrix.l2_opNorm_mul _ _
    _≤1*‖(referenceWord word b)ᴴ-controlLift N ((matrix word)ᴴ)‖ :=
      mul_le_mul_of_nonneg_right (isometry_norm_le (cleanFrame_isometry N)) (norm_nonneg _)
    _≤4*(rotationCount word:ℝ)/(2:ℝ)^b := by
      simpa only [one_mul] using inverse_referenceWord_error word b hw

/-- Full physical vector error for arbitrary coherent external-control and
old-work input. The sole initialized bit is the actual new AND scratch. -/
theorem controlWord_output_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+1))) :
    ‖toEuclidean_fromVec
      (matrix (controlWord word b)*ᵥ(cleanFrame N*ᵥψ)-
        cleanFrame N*ᵥ(controlLift N (matrix word)*ᵥψ))‖≤
      (4*(rotationCount word:ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  have ha : matrix (controlWord word b)*ᵥ(cleanFrame N*ᵥψ)=
      cleanFrame N*ᵥ(referenceWord word b*ᵥψ) := by
    simpa only [Matrix.mulVec_mulVec] using
      congrArg (fun M => M*ᵥψ) (controlWord_intertwining word b hw)
  rw [ha,← Matrix.mulVec_sub,← Matrix.sub_mulVec,isometry_mulVec_norm (cleanFrame_isometry N)]
  exact (l2_norm_mulVec_fromVec_le
    (referenceWord word b-controlLift N (matrix word)) ψ).trans
      (mul_le_mul_of_nonneg_right (referenceWord_error word b hw) (norm_nonneg _))

/-- Same full-output guarantee for the actual paid literal inverse. -/
theorem controlWord_inverse_output_error {N : ℕ} (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+1))) :
    ‖toEuclidean_fromVec
      (matrix (wordAdjoint (controlWord word b))*ᵥ(cleanFrame N*ᵥψ)-
        cleanFrame N*ᵥ(controlLift N ((matrix word)ᴴ)*ᵥψ))‖≤
      (4*(rotationCount word:ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  have ha : matrix (wordAdjoint (controlWord word b))*ᵥ(cleanFrame N*ᵥψ)=
      cleanFrame N*ᵥ((referenceWord word b)ᴴ*ᵥψ) := by
    simpa only [Matrix.mulVec_mulVec] using
      congrArg (fun M => M*ᵥψ) (controlWord_inverse_intertwining word b hw)
  rw [ha,← Matrix.mulVec_sub,← Matrix.sub_mulVec,isometry_mulVec_norm (cleanFrame_isometry N)]
  exact (l2_norm_mulVec_fromVec_le
    ((referenceWord word b)ᴴ-controlLift N ((matrix word)ᴴ)) ψ).trans
      (mul_le_mul_of_nonneg_right (inverse_referenceWord_error word b hw) (norm_nonneg _))

/-- The actual complete words retain the producer's full paid gate ledger. -/
theorem physical_resources {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((controlWord word b).map interpret) ∧
      QueryCount (reflectionCompile ((controlWord word b).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlWord word b).map interpret))≤31*word.length :=
  controlWord_resources word b

theorem physical_inverse_resources {N : ℕ} (word : List (Instruction N)) (b : ℕ) :
    reflectionLegal ((wordAdjoint (controlWord word b)).map interpret) ∧
      (wordAdjoint (controlWord word b)).length=(controlWord word b).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (controlWord word b)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (controlWord word b)).map interpret))≤31*word.length :=
  inverse_resources word b

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
