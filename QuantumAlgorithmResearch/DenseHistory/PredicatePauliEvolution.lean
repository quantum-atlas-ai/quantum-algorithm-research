import QuantumAlgorithmResearch.DenseHistory.FinitePredicateControl
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteSharedFrame
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Finite predicate selection of the actual Pauli evolution, on arbitrary
entangled original-data/passive input. The source word, T-dependent packet,
kappa and internal precision are exactly those of the rational-input producer.
The k passive clock bits are never initialized. The original source/OAA work
uses its proved zeroFrame; the predicate flag and controller AND bit use the
actual two-zero inputFrame of FinitePredicateControl.

The ideal selected transport is proved from the rectangular F tensor identity
and a diagonal Boolean mask. Masking cannot enlarge the existing complete
environment output error. The finite guarded word contributes the separately
paid Whole controller error. Full output norms include all source work,
passive bits, predicate flag and AND work; exact reset of an approximately
evolved flag or source workspace is never assumed.

Zero-time/empty-body cases retain actual compute/uncompute charges. No common
pool across distinct packets, pulse-list composition, density preparation,
signal, AE or fixed-alphabet completion is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PredicatePauliEvolution

open Matrix TaylorFiniteInstructions
open FinitePredicateControl
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

/-- Proof-side projector, not an executed oracle or a supplied predicate law. -/
noncomputable def mask {I : Type*} [DecidableEq I] (f : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if f i then 1 else 0)

theorem mask_norm_le {I : Type*} [Fintype I] [DecidableEq I] (f : I → Bool) :
    ‖mask f‖ ≤ 1 := by
  rw [mask, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  cases hf : f i <;> simp

noncomputable def columnSelect {I : Type*} [DecidableEq I] (f : I → Bool)
    (A : Matrix I I ℂ) : Matrix I I ℂ :=
  fun x y => if f y then A x y else (1 : Matrix I I ℂ) x y

theorem columnSelect_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Bool) (A : Matrix I I ℂ) : columnSelect f A = A * mask f + (1 - mask f) := by
  ext x y
  simp only [columnSelect, mask, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_apply]
  cases hf : f y <;> by_cases hxy : x = y <;> simp_all [Matrix.one_apply]

/-- Pure rectangular algebra: a transported predicate masks only columns of
the original complete-output residual. No unitarity or successful-source law. -/
theorem selected_residual {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (fo : O → Bool) (fi : I → Bool)
    (E : Matrix O O ℂ) (F : Matrix O I ℂ) (U : Matrix I I ℂ)
    (hmask : mask fo * F = F * mask fi) :
    columnSelect fo E * F - F * columnSelect fi U = (E * F - F * U) * mask fi := by
  simp only [columnSelect_eq]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  simp only [hmask]
  abel

/-- The actual rectangular prefix frame transports every passive-bit mask,
including coherent correlations between data and passive inputs. -/
theorem passive_mask_frame {I : Type*} [Fintype I] [DecidableEq I]
    (N k : ℕ) (g : Guard k) (F : Matrix (Reg N) I ℂ) :
    mask (fun z : Reg (N+k) => g.enabled (passiveRead N k z)) *
        PauliFiniteEnvironmentEvolution.rowRelabel (regAppendEquiv N k).symm
          (F ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ)) =
      PauliFiniteEnvironmentEvolution.rowRelabel (regAppendEquiv N k).symm
          (F ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ)) *
        mask (fun z : I × Reg k => g.enabled z.2) := by
  ext z p
  rcases p with ⟨i, a⟩
  simp only [mask, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if g.enabled (passiveRead N k z) then (1 : ℂ) else 0) *
      (F (sourceRead N k z) i * (1 : Matrix (Reg k) (Reg k) ℂ) (passiveRead N k z) a) =
    (F (sourceRead N k z) i * (1 : Matrix (Reg k) (Reg k) ℂ) (passiveRead N k z) a) *
      (if g.enabled a then 1 else 0)
  by_cases ha : passiveRead N k z = a <;> simp [Matrix.one_apply, ha]

/-- Logical selected original evolution, keeping each passive label intact.
This is a semantic comparison object and never enters a finite constructor. -/
noncomputable def logicalSelected {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (g : Guard k) (U : Matrix I I ℂ) :
    Matrix (I × Reg k) (I × Reg k) ℂ :=
  relabelGate (Equiv.prodComm (Reg k) I)
    (Qatlib.Concepts.BlockEncoding.LCU.select (fun a : Reg k => if g.enabled a then U else 1))

theorem logicalSelected_eq_columnSelect {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (g : Guard k) (U : Matrix I I ℂ) :
    logicalSelected g U = columnSelect (fun z : I × Reg k => g.enabled z.2)
      (TensorGate U (1 : Matrix (Reg k) (Reg k) ℂ)) := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hab : a = b <;> cases hg : g.enabled b <;>
    simp [logicalSelected, relabelGate, Qatlib.Concepts.BlockEncoding.LCU.select, columnSelect, TensorGate,
      Matrix.one_apply, Prod.mk.injEq, hab, hg]

theorem logicalSelected_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (g : Guard k) (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    logicalSelected g U ∈ Matrix.unitaryGroup (I × Reg k) ℂ := by
  apply (relabelGate_mem_unitaryGroup (Equiv.prodComm (Reg k) I) _).2
  apply Qatlib.Concepts.BlockEncoding.LCU.select_unitary
  intro a
  cases hg : g.enabled a <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact Submonoid.one_mem _
  · exact hU

abbrev sourceWidth (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteInputEvolution.wireCount n R hRn T s h J

/-- The same actual word and exact same T,s-dependent rational packet. -/
def sourceWord (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (sourceWidth n R hRn T s h J)) :=
  TaylorKnownExtraction.pauliInstructions n R hRn T s h J

def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    {k : ℕ} (g : Guard k) : List (Instruction (sourceWidth n R hRn T s h J + k + 2)) :=
  guardedWord g (sourceWord n R hRn T s h J) b

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    {k : ℕ} (g : Guard k) : List (Instruction (sourceWidth n R hRn T s h J + k + 2)) :=
  wordAdjoint (instructions n R hRn T s b h J g)

/-- The original initialization is literally its proved source/OAA zeroFrame,
tensor an arbitrary passive register, in the actual append coordinates. -/
theorem environmentFrame_zero (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ)
    (h J : ℕ → ℚ) :
    PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J =
      PauliFiniteEnvironmentEvolution.rowRelabel
        (regAppendEquiv (sourceWidth n R hRn T s h J) k).symm
        (PauliFiniteZeroFrame.zeroFrame
          (PauliFiniteSharedFrame.pauliAux n R hRn T s h J) n
          (PauliFiniteSharedFrame.pauliWork n R hRn T s h J) ⊗ₖ
            (1 : Matrix (Reg k) (Reg k) ℂ)) := by
  unfold PauliFiniteEnvironmentEvolution.environmentFrame PauliFiniteEnvironmentEvolution.oldFrame
  rw [PauliFiniteZeroFrame.embeddingFrame_eq_zeroFrame]
  rfl

/-- Two extra real zero bits, then the actual source frame and arbitrary
passive data. Its isometry is proved from the actual component frames. -/
noncomputable def initialFrame (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ)
    (h J : ℕ → ℚ) :
    Matrix (Reg (sourceWidth n R hRn T s h J + k + 2)) (Reg n × Reg k) ℂ :=
  inputFrame (sourceWidth n R hRn T s h J) k *
    PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J

theorem initialFrame_isometry (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ)
    (h J : ℕ → ℚ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame n R hRn T s k h J) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (inputFrame_isometry _ _)
    (PauliFiniteEnvironmentEvolution.environmentFrame_isometry n R hRn T s k h J)

noncomputable def target (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) :
    Matrix (Reg n × Reg k) (Reg n × Reg k) ℂ :=
  logicalSelected g (PauliFiniteEnvironmentEvolution.target n R T h J)

theorem target_unitary (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) :
    target n R T h J g ∈ Matrix.unitaryGroup (Reg n × Reg k) ℂ :=
  logicalSelected_unitary _ _
    (hamiltonianEvolution_unitary (PauliFiniteInputEvolution.originalCut_hermitian n R h J) (T : ℝ))

/-- Masking the actual environment residual cannot enlarge it. This proves
the ideal predicate transport on arbitrary joint inputs, not basis columns. -/
theorem selected_operator_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) :
    ‖selectedMatrix g (sourceWord n R hRn T s h J) *
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J -
      PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J * target n R T h J g‖ ≤
      1 / (2 : ℝ) ^ s := by
  change ‖columnSelect (fun z => g.enabled (passiveRead (sourceWidth n R hRn T s h J) k z))
      (FiniteKnownControlWord.matrix (prefixBody k (sourceWord n R hRn T s h J))) *
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J -
      PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J *
        logicalSelected g (PauliFiniteEnvironmentEvolution.target n R T h J)‖ ≤ _
  rw [logicalSelected_eq_columnSelect]
  erw [
    selected_residual _ _ _ _ _ (passive_mask_frame _ _ g
      (PauliFiniteEnvironmentEvolution.oldFrame n R hRn T s h J))]
  calc
    _ ≤ ‖FiniteKnownControlWord.matrix (prefixBody k (sourceWord n R hRn T s h J)) *
          PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J *
          TensorGate (PauliFiniteEnvironmentEvolution.target n R T h J)
            (1 : Matrix (Reg k) (Reg k) ℂ)‖ *
        ‖mask (fun z : Reg n × Reg k => g.enabled z.2)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖FiniteKnownControlWord.matrix (prefixBody k (sourceWord n R hRn T s h J)) *
          PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J *
          TensorGate (PauliFiniteEnvironmentEvolution.target n R T h J)
            (1 : Matrix (Reg k) (Reg k) ℂ)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (mask_norm_le _)
    _ ≤ _ := PauliFiniteEnvironmentEvolution.physical_operator_error n R hRn T s k h J

theorem selected_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (selectedMatrix g (sourceWord n R hRn T s h J) *ᵥ
          (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J *ᵥ Ψ) -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J *ᵥ
          (target n R T h J g *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ := by
  have hn := l2_norm_mulVec_fromVec_le
    (selectedMatrix g (sourceWord n R hRn T s h J) *
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J -
      PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J * target n R T h J g) Ψ
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (selected_operator_error n R hRn T s h J g) (norm_nonneg _))

private theorem wrapped_triangle {I : Type*} [Fintype I] (u v w : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (u - w)‖ ≤
      ‖toEuclidean_fromVec (u - v)‖ + ‖toEuclidean_fromVec (v - w)‖ := by
  have he : u - w = (u - v) + (v - w) := by abel
  rw [he]
  exact norm_add_le (toEuclidean_fromVec (u - v)) (toEuclidean_fromVec (v - w))

set_option maxHeartbeats 800000 in
/-- The actual finite predicate-controlled Pauli original-cut consumer.
Real flag leakage is included in the complete physical output residual. -/
theorem original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J g) *ᵥ
          (initialFrame n R hRn T s k h J *ᵥ Ψ) -
        initialFrame n R hRn T s k h J *ᵥ (target n R T h J g *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (prefixBody k (sourceWord n R hRn T s h J)) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec Ψ‖ := by
  let F := PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J
  let Q := inputFrame (sourceWidth n R hRn T s h J) k
  let v := selectedMatrix g (sourceWord n R hRn T s h J) *ᵥ (F *ᵥ Ψ)
  have hc := guarded_output_error g (sourceWord n R hRn T s h J) b
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J) (F *ᵥ Ψ)
  rw [isometry_mulVec_norm (PauliFiniteEnvironmentEvolution.environmentFrame_isometry n R hRn T s k h J)] at hc
  have hs : ‖toEuclidean_fromVec
      (Q *ᵥ v - Q *ᵥ (F *ᵥ (target n R T h J g *ᵥ Ψ)))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ := by
    rw [← Matrix.mulVec_sub, isometry_mulVec_norm (inputFrame_isometry _ _)]
    exact selected_output_error n R hRn T s h J g Ψ
  simp only [initialFrame, ← Matrix.mulVec_mulVec]
  change ‖toEuclidean_fromVec
    (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J g) *ᵥ (Q *ᵥ (F *ᵥ Ψ)) -
      Q *ᵥ (F *ᵥ (target n R T h J g *ᵥ Ψ)))‖ ≤ _
  calc
    _ ≤ ‖toEuclidean_fromVec
          (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J g) *ᵥ (Q *ᵥ (F *ᵥ Ψ)) -
            Q *ᵥ v)‖ +
        ‖toEuclidean_fromVec (Q *ᵥ v - Q *ᵥ (F *ᵥ (target n R T h J g *ᵥ Ψ)))‖ :=
      wrapped_triangle _ _ _
    _ ≤ (4 * (FiniteKnownControlWhole.rotationCount (prefixBody k (sourceWord n R hRn T s h J)) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec Ψ‖ +
        (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec Ψ‖ := add_le_add hc hs
    _ = _ := by ring

theorem instructions_length_le (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) :
    (instructions n R hRn T s b h J g).length ≤
      31 * (sourceWord n R hRn T s h J).length + 2 * g.computeCost :=
  FinitePredicateControl.guarded_length_le g (sourceWord n R hRn T s h J) b

theorem resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    {k : ℕ} (g : Guard k) :
    reflectionLegal ((instructions n R hRn T s b h J g).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn T s b h J g).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions n R hRn T s b h J g).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) + 2 * g.computeCost := by
  have hh := FinitePredicateControl.resources g (sourceWord n R hRn T s h J) b
  simpa only [instructions, sourceWord, TaylorKnownExtraction.pauli_length] using hh

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    {k : ℕ} (g : Guard k) :
    reflectionLegal ((inverseInstructions n R hRn T s b h J g).map interpret) ∧
      (inverseInstructions n R hRn T s b h J g).length = (instructions n R hRn T s b h J g).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn T s b h J g).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn T s b h J g).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) + 2 * g.computeCost := by
  have hh := FinitePredicateControl.inverse_resources g (sourceWord n R hRn T s h J) b
  simpa only [inverseInstructions, instructions, FinitePredicateControl.inverseWord,
    sourceWord, TaylorKnownExtraction.pauli_length] using hh

set_option maxHeartbeats 800000 in
/-- Literal inverse of the same emitted word on the same complete initial
frame, deduced from actual and ideal unitarity and the proved forward error. -/
theorem original_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) {k : ℕ} (g : Guard k) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s b h J g) *ᵥ
          (initialFrame n R hRn T s k h J *ᵥ Ψ) -
        initialFrame n R hRn T s k h J *ᵥ ((target n R T h J g)ᴴ *ᵥ Ψ))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (prefixBody k (sourceWord n R hRn T s h J)) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec Ψ‖ := by
  rw [show FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s b h J g) =
      (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J g))ᴴ from
    FinitePredicateControl.inverse_matrix g (sourceWord n R hRn T s h J) b]
  exact PauliFiniteControlledEvolution.inverse_old_error _ _ _
    (reflectionProgramMatrix_unitary _ (resources n R hRn T s b h J g).1)
    (target_unitary n R T h J g) _ (original_output_error n R hRn T s b h J g) Ψ

end QuantumAlgorithmResearch.DenseHistory.PredicatePauliEvolution
