import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import QuantumAlgorithmResearch.MultivarQsp.EncodingCore.PairedPrepareConsumers
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Paid known-word Hadamard preparation. P and C are actual finite known words
on the entire old N-wire register, including any purification environment
and old implementation work. The input is the known seed beta, not an
unpriced state vector. No condition that C restores an old frame is used.

The physical chronology is shifted P, H on outer wire zero, the actual paid
controller of C, then H on wire zero. Only the one appended AND scratch is
initialized by J. The reference is the existing Frozen gramReadoutCircuit;
it is a proof object and is never read by the finite producer.

The resulting full-output bound is 4*rotationCount(C)/2^b. It is not exact
controlled C when C has rotations. Gate charges retain P, both Hadamards
and the complete controller. The finite P is an explicit paid input; its
classical production is not supplied by this module. No AE, probability-error or fixed-alphabet
completion is asserted. The computational seed beta is the given initial
basis state. Preparing a nonzero beta from all zeros is outside this word
ledger; choosing beta = ZeroStr needs no seed-flip word.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidKnownHadamard

open Matrix Qatlib TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord FiniteKnownControlReference
open scoped Classical BigOperators Matrix.Norms.L2Operator

def prefixHadamard (N : ℕ) : List (Instruction (N+1)) := [.h 0]
def outerHadamard (N : ℕ) : List (Instruction (N+2)) := [.h (outer N)]

/-- Executed constructors inspect tags and addresses only. -/
def instructions {N : ℕ} (P C : List (Instruction N)) (b : ℕ) :
    List (Instruction (N+2)) :=
  ((TaylorPrefixLift.prefixWord 1 (FinitePauliControlPrefix.prependWord P) ++
    outerHadamard N) ++ controlWord C b) ++ outerHadamard N

private theorem legal_append {N : ℕ} (u v : List (Instruction N))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append, reflectionLegal_append]
  exact ⟨hu,hv⟩

theorem prefixHadamard_legal (N : ℕ) :
    reflectionLegal ((prefixHadamard N).map interpret) := by
  intro g hg
  have he : g = Sum.inl ((0 : Fin (N+1)), Hadamard) := by
    simpa [prefixHadamard, interpret] using hg
  subst g
  exact hadamard_unitary

theorem outerHadamard_eq_prefix (N : ℕ) :
    outerHadamard N = TaylorPrefixLift.prefixWord 1 (prefixHadamard N) := rfl

theorem outerHadamard_legal (N : ℕ) :
    reflectionLegal ((outerHadamard N).map interpret) := by
  rw [outerHadamard_eq_prefix]
  exact (TaylorPrefixLift.prefixWord_resources 1 _ (prefixHadamard_legal N)).1

theorem instructions_legal {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    reflectionLegal ((instructions P C b).map interpret) := by
  have hp := (TaylorPrefixLift.prefixWord_resources 1 _
    (FinitePauliControlPrefix.prependWord_legal P hP)).1
  exact legal_append _ _
    (legal_append _ _ (legal_append _ _ hp (outerHadamard_legal N))
      (controlWord_legal C b)) (outerHadamard_legal N)

theorem instructions_length_le {N : ℕ} (P C : List (Instruction N)) (b : ℕ) :
    (instructions P C b).length ≤ P.length+31*C.length+2 := by
  have hc := controlWord_length_le C b
  simp only [instructions, List.length_append, TaylorPrefixLift.prefixWord_length,
    FinitePauliControlPrefix.prependWord_length, outerHadamard, List.length_cons,
    List.length_nil] at *
  omega

theorem resources {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    reflectionLegal ((instructions P C b).map interpret) ∧
      QueryCount (reflectionCompile ((instructions P C b).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions P C b).map interpret))≤P.length+31*C.length+2 := by
  refine ⟨instructions_legal P C b hP, queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, List.length_map]
  exact instructions_length_le P C b

theorem unitary {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    matrix (instructions P C b) ∈ Matrix.unitaryGroup (Reg (N+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal P C b hP)

theorem inverse_resources {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions P C b)).map interpret) ∧
      (wordAdjoint (instructions P C b)).length=(instructions P C b).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions P C b)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions P C b)).map interpret))≤
        P.length+31*C.length+2 := by
  refine ⟨?_, wordAdjoint_length _, queryCount_reflectionCompile _, ?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal P C b hP)
  · rw [gateCount_reflectionCompile, List.length_map, wordAdjoint_length]
    exact instructions_length_le P C b

theorem inverse_matrix {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    matrix (wordAdjoint (instructions P C b))=(matrix (instructions P C b))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal P C b hP)

/-- Exact actual old-prefix preparation through its first Hadamard. -/
noncomputable def preReference {N : ℕ} (P : List (Instruction N)) :
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ :=
  matrix (FinitePauliControlPrefix.prependWord P ++ prefixHadamard N)

noncomputable def reference {N : ℕ} (P C : List (Instruction N)) (b : ℕ) :
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ :=
  matrix (prefixHadamard N) * FiniteKnownControlWhole.referenceWord C b * preReference P

noncomputable def idealReference {N : ℕ} (P C : List (Instruction N)) :
    Matrix (Reg (N+1)) (Reg (N+1)) ℂ :=
  matrix (prefixHadamard N) * controlLift N (matrix C) * preReference P

/-- The whole actual output stays in J; no old workspace is discarded. -/
theorem intertwining {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    matrix (instructions P C b)*cleanFrame N=cleanFrame N*reference P C b := by
  have hp := prefix_intertwining (FinitePauliControlPrefix.prependWord P)
    (FinitePauliControlPrefix.prependWord_legal P hP)
  have hh : matrix (outerHadamard N)*cleanFrame N=cleanFrame N*matrix (prefixHadamard N) := by
    rw [outerHadamard_eq_prefix]
    exact prefix_intertwining _ (prefixHadamard_legal N)
  have hc := FiniteKnownControlWhole.controlWord_intertwining C b hC
  have hpH := compose_intertwining _ _ _ _ _ hp hh
  have hpHC := compose_intertwining _ _ _ _ _ hpH hc
  have hall := compose_intertwining _ _ _ _ _ hpHC hh
  simpa only [instructions, matrix_append, reference, preReference, Matrix.mul_assoc] using hall

theorem reference_error {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    ‖reference P C b-idealReference P C‖≤
      4*(FiniteKnownControlWhole.rotationCount C:ℝ)/(2:ℝ)^b := by
  have hH := reflectionProgramMatrix_unitary _ (prefixHadamard_legal N)
  have hpre := reflectionProgramMatrix_unitary _
    (legal_append _ _ (FinitePauliControlPrefix.prependWord_legal P hP) (prefixHadamard_legal N))
  have he : reference P C b-idealReference P C =
      matrix (prefixHadamard N) *
        (FiniteKnownControlWhole.referenceWord C b-controlLift N (matrix C)) * preReference P := by
    dsimp [reference, idealReference]
    noncomm_ring
  rw [he]
  exact (l2_norm_sandwich_le _ _ _ (l2_norm_unitary_le_one hH)
    (l2_norm_unitary_le_one hpre)).trans (FiniteKnownControlWhole.referenceWord_error C b hC)

/-- Full physical vector error, with every old input coordinate unrestricted. -/
theorem output_error {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+1))) :
    ‖toEuclidean_fromVec (matrix (instructions P C b)*ᵥ(cleanFrame N*ᵥψ)-
      cleanFrame N*ᵥ(idealReference P C*ᵥψ))‖≤
        (4*(FiniteKnownControlWhole.rotationCount C:ℝ)/(2:ℝ)^b)*‖toEuclidean_fromVec ψ‖ := by
  have h := congrArg (fun M => M*ᵥψ) (intertwining P C b hP hC)
  simp only [← Matrix.mulVec_mulVec] at h
  rw [h, ← Matrix.mulVec_sub, ← Matrix.sub_mulVec,
    isometry_mulVec_norm (cleanFrame_isometry N)]
  exact (l2_norm_mulVec_fromVec_le (reference P C b-idealReference P C) ψ).trans
    (mul_le_mul_of_nonneg_right (reference_error P C b hP hC) (norm_nonneg _))

private theorem prefixHadamard_matrix (N : ℕ) :
    matrix (prefixHadamard N)=wireGate (N+1) 0 Hadamard := by
  simp only [matrix, prefixHadamard, List.map_cons, List.map_nil, interpret,
    reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul]

private theorem outer_reader_gate (N : ℕ) (U : Matrix Bool Bool ℂ) :
    relabelGate (FinitePauliControlPrefix.readEquiv N) (wireGate (N+1) 0 U)=
      TensorGate U (1 : Matrix (Reg N) (Reg N) ℂ) := by
  ext ⟨a,x⟩ ⟨c,y⟩
  change wireGate (N+1) 0 U (join N a x) (join N c y)=_
  rw [wireGate_apply]
  have hs : (∀ k : Fin (N+1), k≠0 → join N a x k=join N c y k) ↔ x=y := by
    constructor
    · intro h
      funext i
      exact h i.succ (Fin.succ_ne_zero i)
    · rintro rfl k hk
      refine Fin.cases ?_ (fun _ _ => rfl) k hk
      intro h0
      exact False.elim (h0 rfl)
  have hi : (if ∀ k : Fin (N+1), k≠0 → join N a x k=join N c y k
      then U (join N a x 0) (join N c y 0) else (0:ℂ)) =
      (if x=y then U a c else 0) := ite_cond_congr (propext hs)
  erw [hi]
  by_cases hxy : x=y <;> simp [TensorGate, hxy]

private theorem prefixHadamard_joint (N : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg N)) :
    ApplyGate (matrix (prefixHadamard N))
        (relabelState (FinitePauliControlPrefix.readEquiv N).symm ψ)=
      relabelState (FinitePauliControlPrefix.readEquiv N).symm
        (ApplyGate (TensorGate Hadamard (1 : Matrix (Reg N) (Reg N) ℂ)) ψ) := by
  have h := congrArg (fun M => relabelGate (FinitePauliControlPrefix.readEquiv N).symm M)
    (outer_reader_gate N Hadamard)
  simp only [relabelGate_relabelGate] at h
  rw [prefixHadamard_matrix, h, applyGate_relabelGate]

private theorem parallel_tensor (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ) :
    parallelOracle (J := Bool) U=TensorGate (1 : Matrix Bool Bool ℂ) U := by
  ext ⟨a,x⟩ ⟨c,y⟩
  simp [parallelOracle, Qatlib.Concepts.BlockEncoding.LCU.select, TensorGate, Matrix.one_apply]

/-- Actual paid preparation, with normalization derived from P and beta. -/
noncomputable def preparedState {N : ℕ} (P : List (Instruction N)) (β : Reg N) :
    Qatlib.Foundations.PureStateMath.QState (Reg N) := matrix P*ᵥQatlib.Foundations.PureStateMath.Ket β

theorem preparedState_normalized {N : ℕ} (P : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (preparedState P β) :=
  normalized_applyGate (reflectionProgramMatrix_unitary _ hP) (normalized_ket β)

noncomputable def prefixInput {N : ℕ} (β : Reg N) : Qatlib.Foundations.PureStateMath.QState (Reg (N+1)) :=
  relabelState (FinitePauliControlPrefix.readEquiv N).symm
    (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket β))

noncomputable def input {N : ℕ} (β : Reg N) : Qatlib.Foundations.PureStateMath.QState (Reg (N+2)) :=
  cleanFrame N*ᵥprefixInput β

private theorem preReference_action {N : ℕ} (P : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) :
    ApplyGate (preReference P) (prefixInput β)=
      relabelState (FinitePauliControlPrefix.readEquiv N).symm
        (ApplyGate (TensorGate Hadamard (1 : Matrix (Reg N) (Reg N) ℂ))
          (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (preparedState P β))) := by
  rw [preReference, matrix_append, applyGate_mul]
  have hp := FinitePauliControlPrefix.prependWord_run_joint P hP
    (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket β))
  simp only [run_reflectionCompile] at hp
  change ApplyGate (matrix (FinitePauliControlPrefix.prependWord P))
      (relabelState (FinitePauliControlPrefix.readEquiv N).symm
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket β))) =
    relabelState (FinitePauliControlPrefix.readEquiv N).symm
      (ApplyGate (parallelOracle (J := Bool) (matrix P))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.Ket β))) at hp
  rw [prefixInput, hp, parallel_tensor, applyGate_tensorGate, applyGate_one,
    prefixHadamard_joint]
  rfl

/-- The comparison output is exactly the Frozen Hadamard circuit on the
state actually prepared by P, then the same real J and physical reader. -/
noncomputable def idealOutput {N : ℕ} (P C : List (Instruction N)) (β : Reg N) :
    Qatlib.Foundations.PureStateMath.QState (Reg (N+2)) :=
  cleanFrame N*ᵥ(relabelState (FinitePauliControlPrefix.readEquiv N).symm
    (Run 1 (gramReadoutCircuit (matrix C) false)
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (preparedState P β))))

theorem idealReference_action {N : ℕ} (P C : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) :
    ApplyGate (idealReference P C) (prefixInput β)=
      relabelState (FinitePauliControlPrefix.readEquiv N).symm
        (Run 1 (gramReadoutCircuit (matrix C) false)
          (TensorState (Qatlib.Foundations.PureStateMath.Ket false) (preparedState P β))) := by
  rw [idealReference, applyGate_mul, applyGate_mul, preReference_action P β hP,
    controlLift_run_joint, prefixHadamard_joint]
  simp only [gramReadoutCircuit, Bool.false_eq_true, if_false, List.append_nil,
    List.cons_append, List.nil_append, run_gate, run_nil]

/-- Final seed-to-full-output guarantee. P's preparation, its environment and
all old C work remain part of the actual state and its paid word. -/
theorem paid_output_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((instructions P C b).map interpret)) (input β)-
        idealOutput P C β)‖≤4*(FiniteKnownControlWhole.rotationCount C:ℝ)/(2:ℝ)^b := by
  have hn : ‖toEuclidean_fromVec (prefixInput β)‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp
      (normalized_relabelState _ (normalized_tensorState (normalized_ket false) (normalized_ket β)))
  have h := output_error P C b hP hC (prefixInput β)
  rw [hn, mul_one] at h
  rw [run_reflectionCompile]
  change ‖toEuclidean_fromVec
    (matrix (instructions P C b)*ᵥ(cleanFrame N*ᵥprefixInput β)-idealOutput P C β)‖≤_
  rw [idealOutput, ← idealReference_action P C β hP]
  exact h

end QuantumAlgorithmResearch.DenseHistory.PaidKnownHadamard
