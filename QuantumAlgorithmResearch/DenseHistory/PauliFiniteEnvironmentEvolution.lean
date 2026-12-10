import QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Dimension-free extension of the actual finite rational-input Pauli evolution
to an additional arbitrary e-qubit environment. The emitted instructions are
the actual known word renamed to the low oldWidth wires, with the environment
appended physically. No environment bit is initialized, measured or discarded.

The old complete-output theorem is first converted, using its quantifier over
every data vector, to the rectangular L2 bound on E F - F U. A rectangular
Kronecker norm theorem then extends that operator bound to arbitrary entangled
data/environment vectors. No inference from individual basis columns is used.
F is the same actual original initialization frame, including every old bank
and workspace. The environment-extended frame is its literal rectangular
Kronecker product with identity in the actual regAppend physical coordinates.

No controlled-evolution candidate is imported. The same packet, kappa, internal
precision and originalCut target are retained. This candidate supplies neither
an environment preparation word nor AE or a fixed-gate compiler.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution

open Matrix Qatlib TaylorFiniteInstructions
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

/-- Full-output error on every input vector implies a genuine rectangular
operator bound, with no dimension factor. The all-vector premise is essential. -/
theorem operator_error_of_full_output {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (E : Matrix O O ℂ) (F : Matrix O I ℂ)
    (U : Matrix I I ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec (E *ᵥ (F *ᵥ ψ) - F *ᵥ (U *ᵥ ψ))‖ ≤
        ε * ‖toEuclidean_fromVec ψ‖) : ‖E * F - F * U‖ ≤ ε := by
  apply l2_opNorm_le_of_mulVec_le hε
  intro ψ
  simpa only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] using h ψ

/-- Exact rectangular tensor algebra for the same output residual. -/
theorem tensor_residual {O I A : Type*} [Fintype O] [Fintype I] [Fintype A]
    [DecidableEq A] (E : Matrix O O ℂ) (F : Matrix O I ℂ) (U : Matrix I I ℂ) :
    (E ⊗ₖ (1 : Matrix A A ℂ)) * (F ⊗ₖ (1 : Matrix A A ℂ)) -
        (F ⊗ₖ (1 : Matrix A A ℂ)) * (U ⊗ₖ (1 : Matrix A A ℂ)) =
      (E * F - F * U) ⊗ₖ (1 : Matrix A A ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext ⟨o, a⟩ ⟨i, b⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]

/-- Arbitrary environment dimension, including an empty abstract index type.
For physical Reg e the identity norm is one; the contraction bound suffices. -/
theorem tensor_operator_error {O I A : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (E : Matrix O O ℂ) (F : Matrix O I ℂ) (U : Matrix I I ℂ)
    (ε : ℝ) (h : ‖E * F - F * U‖ ≤ ε) :
    ‖(E ⊗ₖ (1 : Matrix A A ℂ)) * (F ⊗ₖ (1 : Matrix A A ℂ)) -
        (F ⊗ₖ (1 : Matrix A A ℂ)) * (U ⊗ₖ (1 : Matrix A A ℂ))‖ ≤ ε := by
  rw [tensor_residual, l2_norm_kronecker]
  exact (mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le).trans h

/-- The tensor bound acts on all joint vectors, not just product states. -/
theorem tensor_full_output_error {O I A : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (E : Matrix O O ℂ) (F : Matrix O I ℂ) (U : Matrix I I ℂ)
    (ε : ℝ) (h : ‖E * F - F * U‖ ≤ ε) (Ψ : Qatlib.Foundations.PureStateMath.QState (I × A)) :
    ‖toEuclidean_fromVec
      ((E ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ ((F ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ Ψ) -
        (F ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ ((U ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ Ψ))‖ ≤
      ε * ‖toEuclidean_fromVec Ψ‖ := by
  have hn := l2_norm_mulVec_fromVec_le
    ((E ⊗ₖ (1 : Matrix A A ℂ)) * (F ⊗ₖ (1 : Matrix A A ℂ)) -
      (F ⊗ₖ (1 : Matrix A A ℂ)) * (U ⊗ₖ (1 : Matrix A A ℂ))) Ψ
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (tensor_operator_error E F U ε h) (norm_nonneg _))

/-- Relabel only the output coordinates of an actual rectangular frame.
This is a description of its physical wires, not a routed unitary operation. -/
noncomputable def rowRelabel {O P I : Type*} (e : O ≃ P) (F : Matrix O I ℂ) : Matrix P I ℂ :=
  fun p i => F (e.symm p) i

theorem rowRelabel_mulVec {O P I : Type*} [Fintype I]
    (e : O ≃ P) (F : Matrix O I ℂ) (Ψ : Qatlib.Foundations.PureStateMath.QState I) :
    rowRelabel e F *ᵥ Ψ = relabelState e (F *ᵥ Ψ) := rfl

private theorem relabel_mulVec {O P : Type*} [Fintype O] [Fintype P]
    (e : O ≃ P) (U : Matrix O O ℂ) (v : Qatlib.Foundations.PureStateMath.QState O) :
    relabelGate e U *ᵥ relabelState e v = relabelState e (U *ᵥ v) :=
  applyGate_relabelGate e U v

theorem rowRelabel_isometry {O P I : Type*} [Fintype O] [DecidableEq O]
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (e : O ≃ P) (F : Matrix O I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (rowRelabel e F) := by
  change Fᴴ * F = 1 at hF
  change (rowRelabel e F)ᴴ * rowRelabel e F = 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowRelabel]
  rw [e.symm.sum_comp (fun o : O => star (F o i) * F o j)]
  exact congrFun (congrFun hF i) j

theorem tensor_frame_isometry {O I A : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (F : Matrix O I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (F ⊗ₖ (1 : Matrix A A ℂ)) := by
  change Fᴴ * F = 1 at hF
  change (F ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (F ⊗ₖ (1 : Matrix A A ℂ)) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hF, Matrix.one_mul, Matrix.one_kronecker_one]

abbrev oldWidth (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteInputEvolution.wireCount n R hRn T s h J

def oldInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s h J)) :=
  TaylorKnownExtraction.pauliInstructions n R hRn T s h J

/-- Emit actual renamed elementary gates, leaving the appended environment
untouched. No initial value of any environment bit is read or required. -/
def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s h J + e)) :=
  TaylorPrefixLift.prefixWord e (oldInstructions n R hRn T s h J)

noncomputable def oldFrame (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    Matrix (Reg (oldWidth n R hRn T s h J)) (Reg n) ℂ :=
  PauliFiniteInputEvolution.embeddingFrame (PauliFiniteInputEvolution.dataPacket n R hRn T s h J)
    T (s + 1)

theorem oldFrame_isometry (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oldFrame n R hRn T s h J) :=
  PauliFiniteInputEvolution.embeddingFrame_isometry _ _ _

theorem oldFrame_mulVec (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    oldFrame n R hRn T s h J *ᵥ ψ = PauliFiniteInputEvolution.embedState n R hRn T s h J ψ :=
  PauliFiniteInputEvolution.embeddingFrame_mulVec _ _ _ ψ

noncomputable def target (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) : Matrix (Reg n) (Reg n) ℂ :=
  hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ)

/-- Actual old initialization tensored with a fully arbitrary environment.
The row relabel is precisely the physical low-old/high-environment layout. -/
noncomputable def environmentFrame (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) :
    Matrix (Reg (oldWidth n R hRn T s h J + e)) (Reg n × Reg e) ℂ :=
  rowRelabel (regAppendEquiv (oldWidth n R hRn T s h J) e).symm
    (oldFrame n R hRn T s h J ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ))

theorem environmentFrame_isometry (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (environmentFrame n R hRn T s e h J) :=
  rowRelabel_isometry _ _ (tensor_frame_isometry _ (oldFrame_isometry n R hRn T s h J))

theorem environmentFrame_mulVec (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    environmentFrame n R hRn T s e h J *ᵥ Ψ =
      relabelState (regAppendEquiv (oldWidth n R hRn T s h J) e).symm
        ((oldFrame n R hRn T s h J ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)) *ᵥ Ψ) := rfl

theorem environmentFrame_norm (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec (environmentFrame n R hRn T s e h J *ᵥ Ψ)‖ =
      ‖toEuclidean_fromVec Ψ‖ :=
  isometry_mulVec_norm (environmentFrame_isometry n R hRn T s e h J) Ψ

theorem instructions_matrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) :
    reflectionProgramMatrix ((instructions n R hRn T s e h J).map interpret) =
      relabelGate (regAppendEquiv (oldWidth n R hRn T s h J) e).symm
        (TensorGate (PauliFiniteInputEvolution.evolutionMatrix n R hRn T s h J)
          (1 : Matrix (Reg e) (Reg e) ℂ)) := by
  have hh := TaylorPrefixLift.prefixWord_matrix e (oldInstructions n R hRn T s h J)
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J)
  simpa only [instructions, oldInstructions, TaylorKnownExtraction.pauli_matrix] using hh

theorem resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((instructions n R hRn T s e h J).map interpret) ∧
      (instructions n R hRn T s e h J).length =
        (TaylorKnownExtraction.pauliInstructions n R hRn T s h J).length ∧
      QueryCount (reflectionCompile ((instructions n R hRn T s e h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions n R hRn T s e h J).map interpret)) =
        adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := TaylorPrefixLift.prefixWord_resources e (oldInstructions n R hRn T s h J)
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J)
  simpa only [instructions, oldInstructions, TaylorKnownExtraction.pauli_length] using hh

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((wordAdjoint (instructions n R hRn T s e h J)).map interpret) ∧
      (wordAdjoint (instructions n R hRn T s e h J)).length =
        (instructions n R hRn T s e h J).length ∧
      QueryCount (reflectionCompile
        ((wordAdjoint (instructions n R hRn T s e h J)).map interpret)) = 0 ∧
      GateCount (reflectionCompile
        ((wordAdjoint (instructions n R hRn T s e h J)).map interpret)) =
        adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  refine ⟨?_, wordAdjoint_length _, queryCount_reflectionCompile _, ?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn T s e h J).1
  · rw [gateCount_reflectionCompile, List.length_map, wordAdjoint_length]
    exact (resources n R hRn T s e h J).2.1.trans
      (TaylorKnownExtraction.pauli_length n R hRn T s h J)

/-- The inverse is the same actual old inverse placed on the same prefix. -/
theorem inverse_prefix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    wordAdjoint (instructions n R hRn T s e h J) =
      TaylorPrefixLift.prefixWord e (wordAdjoint (oldInstructions n R hRn T s h J)) :=
  (TaylorPrefixLift.prefixWord_adjoint e _).symm

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ) :
    reflectionProgramMatrix ((wordAdjoint (instructions n R hRn T s e h J)).map interpret) =
      (reflectionProgramMatrix ((instructions n R hRn T s e h J).map interpret))ᴴ := by
  rw [interpret_wordAdjoint, reflectionAdjoint_matrix _ (resources n R hRn T s e h J).1]

/-- The original actual all-vector theorem gives the required rectangular
operator residual, rather than only one fresh-bank basis column. -/
theorem actual_operator_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    ‖PauliFiniteInputEvolution.evolutionMatrix n R hRn T s h J * oldFrame n R hRn T s h J -
      oldFrame n R hRn T s h J * target n R T h J‖ ≤ 1 / (2 : ℝ) ^ s := by
  apply operator_error_of_full_output _ _ _ _ (by positivity)
  intro ψ
  simpa only [oldFrame_mulVec, target] using
    PauliFiniteInputEvolution.original_hamiltonian_consumer n R hRn T s h J ψ

set_option maxHeartbeats 800000 in
/-- Same physical finite word on arbitrary entangled data/environment input.
All environment amplitudes are retained and the error constant is independent
of e. The target is exp(originalCut) tensor identity on that environment. -/
theorem original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (reflectionProgramMatrix ((instructions n R hRn T s e h J).map interpret) *ᵥ
          (environmentFrame n R hRn T s e h J *ᵥ Ψ) -
        environmentFrame n R hRn T s e h J *ᵥ
          (TensorGate (target n R T h J) (1 : Matrix (Reg e) (Reg e) ℂ) *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ := by
  rw [instructions_matrix]
  simp only [environmentFrame_mulVec]
  rw [relabel_mulVec]
  change ‖toEuclidean_fromVec (relabelState
    (regAppendEquiv (oldWidth n R hRn T s h J) e).symm
    ((PauliFiniteInputEvolution.evolutionMatrix n R hRn T s h J ⊗ₖ
        (1 : Matrix (Reg e) (Reg e) ℂ)) *ᵥ
        ((oldFrame n R hRn T s h J ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)) *ᵥ Ψ) -
      (oldFrame n R hRn T s h J ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)) *ᵥ
        ((target n R T h J ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)) *ᵥ Ψ)))‖ ≤ _
  rw [norm_toEuclidean_relabelState]
  exact tensor_full_output_error _ _ _ _ (actual_operator_error n R hRn T s h J) Ψ

/-- The complete environment-extended physical residual is bounded as a
rectangular operator too, with no caller environment-action premise. -/
theorem physical_operator_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ)
    (h J : ℕ → ℚ) :
    ‖reflectionProgramMatrix ((instructions n R hRn T s e h J).map interpret) *
        environmentFrame n R hRn T s e h J -
      environmentFrame n R hRn T s e h J *
        TensorGate (target n R T h J) (1 : Matrix (Reg e) (Reg e) ℂ)‖ ≤
      1 / (2 : ℝ) ^ s := by
  apply operator_error_of_full_output _ _ _ _ (by positivity)
  exact original_output_error n R hRn T s e h J

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
