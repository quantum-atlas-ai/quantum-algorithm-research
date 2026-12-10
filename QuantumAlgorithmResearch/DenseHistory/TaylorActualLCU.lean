import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationOperator
import QuantumAlgorithmResearch.DenseHistory.TaylorReferenceLCU
import QuantumAlgorithmResearch.DenseHistory.TaylorWeightedPolynomial
import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalPreparedLCU
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-!
The actual chronological PREPARE / SELECT / literal inverse word, its matrix,
costs and compressed error against the derived reference polynomial.

Only the original supplied fixed-port controlled-access contract is assumed.
The initial frame is the actual zero-preparation/seed-bank/data basis frame;
its isometry is proved from the real data-wire values, not supplied by a caller.
K=0 executes only known padding and needs no fictitious bank port or Q unitarity.

The finite alphabet still includes parameterized rational rotations.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU

open Matrix Qatlib
open TaylorStageAction TaylorRoutedStage TaylorReferenceLCU TaylorPrefixMasses
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The actual placed finite PREPARE, with no query-dependent constructor data. -/
def prepareWord (weights : List ℕ) (k K a n : ℕ) :
    List (TaylorQueryInstructions.Instruction
      (TaylorSelectStage.wireCount (width weights) K a n)) :=
  TaylorSelectStage.knownWord (TaylorPreparationPlacement.instructions weights k K a n)

/-- Chronological first P, then the actual SELECT, then P's literal inverse. -/
def instructions (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    List (TaylorQueryInstructions.Instruction
      (TaylorSelectStage.wireCount (width weights) K a n)) :=
  let p := prepareWord weights k K a n
  let s := TaylorSelectWord.instructions (width weights) K a n τ
  (p ++ s) ++ TaylorQueryInstructions.wordAdjoint p

noncomputable def preparationMatrix (weights : List ℕ) (k K a n : ℕ) :
    Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ :=
  reflectionProgramMatrix ((TaylorPreparationPlacement.instructions weights k K a n).map
    TaylorFiniteInstructions.interpret)

noncomputable def selectMatrix (q K a n : ℕ) (τ : ℚ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ) :
    Matrix (Physical q K a n) (Physical q K a n) ℂ :=
  evaluate Q (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ))

private theorem legal_append {N : ℕ} (p s : List (TaylorQueryInstructions.Instruction N))
    (hp : TaylorQueryInstructions.Legal p) (hs : TaylorQueryInstructions.Legal s) :
    TaylorQueryInstructions.Legal (p ++ s) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hp g) (hs g)

private theorem legal_adjoint {N : ℕ} (p : List (TaylorQueryInstructions.Instruction N))
    (hp : TaylorQueryInstructions.Legal p) :
    TaylorQueryInstructions.Legal (TaylorQueryInstructions.wordAdjoint p) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  have ht := hp tag (List.mem_reverse.mp htag)
  cases tag with
  | known tagData =>
    change reflectionGateLegal
      (TaylorFiniteInstructions.interpret (TaylorFiniteInstructions.instructionAdjoint tagData))
    rw [TaylorFiniteInstructions.interpret_adjoint]
    exact reflectionGateAdjoint_legal _ ht
  | forward => trivial
  | backward => trivial

theorem prepareWord_legal (weights : List ℕ) (k K a n : ℕ) :
    TaylorQueryInstructions.Legal (prepareWord weights k K a n) :=
  TaylorQueryInstructions.legal_known _ (TaylorPreparationPlacement.resources weights k K a n).1

theorem instructions_legal (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    TaylorQueryInstructions.Legal (instructions weights k K a n τ) :=
  legal_append _ _
    (legal_append _ _ (prepareWord_legal weights k K a n)
      (TaylorSelectWord.instructions_legal (width weights) K a n τ))
    (legal_adjoint _ (prepareWord_legal weights k K a n))

theorem prepareWord_matrix (weights : List ℕ) (k K a n : ℕ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (prepareWord weights k K a n)) =
      preparationMatrix weights k K a n :=
  TaylorQueryInstructions.evaluate_known Q (TaylorPreparationPlacement.instructions weights k K a n)

/-- Matrix of the same actual finite word; no supplied stage/LCU matrix law. -/
theorem instructions_matrix (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)) =
      (preparationMatrix weights k K a n)ᴴ *
        selectMatrix (width weights) K a n τ Q * preparationMatrix weights k K a n := by
  rw [instructions, TaylorQueryInstructions.evaluate_compile_append,
    TaylorQueryInstructions.evaluate_compile_append,
    TaylorQueryInstructions.evaluate_wordAdjoint Q _ (prepareWord_legal weights k K a n),
    prepareWord_matrix]
  simp only [selectMatrix, Matrix.mul_assoc]

private theorem known_counts {N : ℕ} (p : List (TaylorFiniteInstructions.Instruction N)) :
    TaylorQueryInstructions.forwardCount (TaylorSelectStage.knownWord p) = 0 ∧
      TaylorQueryInstructions.backwardCount (TaylorSelectStage.knownWord p) = 0 ∧
      TaylorQueryInstructions.gateCount (TaylorSelectStage.knownWord p) = p.length := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons tag p ih =>
    exact ⟨ih.1,ih.2.1,congrArg (fun r : ℕ => r+1) ih.2.2⟩

private theorem prepareWord_counts (weights : List ℕ) (k K a n : ℕ) :
    TaylorQueryInstructions.forwardCount (prepareWord weights k K a n) = 0 ∧
      TaylorQueryInstructions.backwardCount (prepareWord weights k K a n) = 0 ∧
      TaylorQueryInstructions.gateCount (prepareWord weights k K a n) =
        (TaylorPreparationPlacement.instructions weights k K a n).length :=
  known_counts (TaylorPreparationPlacement.instructions weights k K a n)

theorem direction_counts (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    TaylorQueryInstructions.forwardCount (instructions weights k K a n τ) = K ∧
      TaylorQueryInstructions.backwardCount (instructions weights k K a n τ) = 0 := by
  have hp := prepareWord_counts weights k K a n
  have hs := TaylorSelectWord.direction_counts (width weights) K a n τ
  constructor
  · simp only [instructions, TaylorQueryInstructions.forwardCount_append,
      TaylorQueryInstructions.forwardCount_wordAdjoint, hp.1, hp.2.1,
      hs.1, Nat.zero_add, Nat.add_zero]
  · simp only [instructions, TaylorQueryInstructions.backwardCount_append,
      TaylorQueryInstructions.backwardCount_wordAdjoint, hp.1, hp.2.1,
      hs.2, Nat.add_zero]

/-- All original PREPARE tags and their literal inverse are charged. -/
theorem gateCount_le (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    TaylorQueryInstructions.gateCount (instructions weights k K a n τ) ≤
      2*(TaylorPreparationPlacement.instructions weights k K a n).length +
        K*(1200*width weights+604+6*a)+1200*width weights+606 := by
  have hp := (prepareWord_counts weights k K a n).2.2
  have hs := TaylorSelectWord.gateCount_le (width weights) K a n τ
  simp only [instructions, TaylorQueryInstructions.gateCount_append,
    TaylorQueryInstructions.gateCount_wordAdjoint, hp]
  omega

/-- Same emitted word and same compile used by instructions_matrix. -/
theorem compiled_resources (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions weights k K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n τ)) ≤
        2*(TaylorPreparationPlacement.instructions weights k K a n).length +
          K*(1200*width weights+604+6*a)+1200*width weights+606 := by
  constructor
  · rw [TaylorQueryInstructions.compiled_queryCount,
      (direction_counts weights k K a n τ).1, (direction_counts weights k K a n τ).2,
      Nat.add_zero]
  · rw [TaylorQueryInstructions.compiled_gateCount]
    exact gateCount_le weights k K a n τ

theorem compiled_gateCount_descriptor_bound (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n τ)) ≤
      2*((32*width weights+4)*(TaylorPrefixMasses.produce weights).length) +
        K*(1200*width weights+604+6*a)+1200*width weights+606 := by
  have hp := (TaylorPreparationPlacement.resources weights k K a n).2.1
  have hs := (compiled_resources weights k K a n τ).2
  omega

/-- The actual SELECT is unitary under the original source-access condition.
At degree zero the queried matrix may be arbitrary because no query executes. -/
theorem selectMatrix_unitary (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V) :
    selectMatrix q K a n τ Q ∈ Matrix.unitaryGroup (Physical q K a n) ℂ := by
  by_cases hK : 0 < K
  · have hQu : Q ∈ Matrix.unitaryGroup (Physical q K a n) ℂ := by
      rw [hQ hK]
      exact portOracle_unitary q K a n ⟨0,hK⟩ V hV
    exact TaylorQueryInstructions.evaluate_unitary _
      (TaylorSelectWord.instructions_legal q K a n τ) Q hQu
  · have hz : K=0 := by omega
    subst K
    rw [selectMatrix, TaylorSelectWord.zero_degree, TaylorSelectStage.knownWord,
      TaylorQueryInstructions.evaluate_known]
    exact reflectionProgramMatrix_unitary _ (TaylorSelectWord.paddingInstructions_legal q 0 a n)

theorem preparationMatrix_unitary (weights : List ℕ) (k K a n : ℕ) :
    preparationMatrix weights k K a n ∈
      Matrix.unitaryGroup (Physical (width weights) K a n) ℂ :=
  reflectionProgramMatrix_unitary _ (TaylorPreparationPlacement.resources weights k K a n).1

theorem referenceMatrix_unitary (weights : List ℕ) (K a n : ℕ) :
    referenceMatrix weights K a n ∈ Matrix.unitaryGroup (Physical (width weights) K a n) ℂ :=
  reflectionProgramMatrix_unitary _
    (knownWireMapList_legal (TaylorPreparationPlacement.placement (width weights) K a n) _
      (TaylorMassTreeWord.referenceWord_legal weights))

theorem actual_unitary (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V) :
    evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)) ∈
      Matrix.unitaryGroup (Physical (width weights) K a n) ℂ := by
  rw [instructions_matrix]
  exact (Matrix.unitaryGroup _ ℂ).mul_mem
    ((Matrix.unitaryGroup _ ℂ).mul_mem
      (adjoint_unitary (preparationMatrix_unitary weights k K a n))
      (selectMatrix_unitary (width weights) K a n τ V hV Q hQ))
    (preparationMatrix_unitary weights k K a n)

/-- The real point used in initialFrame, not a newly assumed encoding. -/
def initialPoint (q K a n : ℕ) (seed : Reg a) (i : Reg n) : Physical q K a n :=
  TaylorPreparationPlacement.cleanBackground q K a n (background q K a n seed i)

private theorem initialPoint_data (q K a n : ℕ) (seed : Reg a) (i : Reg n) :
    (stageReadEquiv q K a n (initialPoint q K a n seed i)).2.2.2 = i := by
  funext b
  change TaylorPreparationPlacement.cleanBackground q K a n (background q K a n seed i)
    (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n b) = i b
  have hge : TaylorPreparationPlacement.bankOffset q ≤
      (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n b).val := by
    change TaylorSelectStage.bankOffset q ≤ TaylorSelectStage.bankOffset q+K*a+b.val
    omega
  rw [TaylorPreparationPlacement.cleanBackground, if_neg (Nat.not_lt_of_ge hge)]
  have h := congrArg (fun z : TaylorStageAction.StageSpace q K a n => z.2.2.2 b)
    ((stageReadEquiv q K a n).apply_symm_apply
      (ZeroStr (TaylorSelectStage.compareWidth q),
        (ZeroStr (q-2), (fun _ : Fin K => seed,i))))
  exact h

theorem initialPoint_injective (q K a n : ℕ) (seed : Reg a) :
    Function.Injective (initialPoint q K a n seed) := by
  intro i j hij
  have h := congrArg (fun z : Physical q K a n => (stageReadEquiv q K a n z).2.2.2) hij
  simpa only [initialPoint_data] using h

private theorem pointFrame_isometry {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (f : I → H) (hf : Function.Injective f) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (Matrix.of (fun y i => Qatlib.Foundations.PureStateMath.Ket (f i) y)) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hs (x : H) : star (Qatlib.Foundations.PureStateMath.Ket (f i) x) = Qatlib.Foundations.PureStateMath.Ket (f i) x := by simp [Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [hs]
  unfold Qatlib.Foundations.PureStateMath.Ket
  rw [sum_fiber_mul_left]
  by_cases hij : i=j
  · subst j
    simp
  · have hne : f i ≠ f j := fun he => hij (hf he)
    simp only [hne, if_false, Matrix.one_apply_ne hij]

/-- Isometry follows from the actual retained data wires of the real frame. -/
theorem initialFrame_isometry (weights : List ℕ) (K a n : ℕ) (seed : Reg a) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame weights K a n seed) :=
  pointFrame_isometry (initialPoint (width weights) K a n seed)
    (initialPoint_injective (width weights) K a n seed)

set_option maxHeartbeats 800000 in
/-- Whole actual sandwich error against the same SELECT and reference PREPARE.
The reference matrix is derived from placed referenceSteps, not supplied. -/
theorem whole_sandwich_error (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V) :
    ‖evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)) -
      (referenceMatrix weights K a n)ᴴ * selectMatrix (width weights) K a n τ Q *
        referenceMatrix weights K a n‖ ≤ 2*(1/(2:ℝ)^k) := by
  rw [instructions_matrix]
  have h := weight_sandwich_error (preparationMatrix weights k K a n)
    (referenceMatrix weights K a n) (selectMatrix (width weights) K a n τ Q)
    (preparationMatrix_unitary weights k K a n)
    (referenceMatrix_unitary weights K a n)
    (selectMatrix_unitary (width weights) K a n τ V hV Q hQ)
  exact h.trans (mul_le_mul_of_nonneg_left
    (TaylorPreparationOperator.automatic_operator_error weights k K a n) (by norm_num))

set_option maxHeartbeats 800000 in
/-- Compression on the real initial frame costs no dimension factor.
No isometry or LCU correctness law is supplied as an input. -/
theorem compressed_reference_error (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (seed : Reg a) :
    ‖compress (initialFrame weights K a n seed)
        (evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)))
        (initialFrame weights K a n seed) -
      compress (initialFrame weights K a n seed)
        ((referenceMatrix weights K a n)ᴴ * selectMatrix (width weights) K a n τ Q *
          referenceMatrix weights K a n) (initialFrame weights K a n seed)‖ ≤
      2*(1/(2:ℝ)^k) :=
  (weight_compress_error (initialFrame weights K a n seed)
    (initialFrame_isometry weights K a n seed) _ _).trans
    (whole_sandwich_error weights k K a n τ V hV Q hQ)

/-- Explicit reference polynomial, retaining all raw labels and both real pads. -/
noncomputable def polynomialTarget (weights : List ℕ) (K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (seed : Reg a) :
    Matrix (Reg n) (Reg n) ℂ :=
  ∑ l : Fin (2^width weights),
    (((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) : ℂ)) •
      ((if decide (l.val=K+2) then (-1:ℂ) else 1) •
        (TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ) ^
            (TaylorFreshCorner.selectedSlots K l.val).length •
          (compress (encodingFiber seed) V (encodingFiber seed)) ^
            (TaylorFreshCorner.selectedSlots K l.val).length))

set_option maxHeartbeats 800000 in
/-- Same actual finite word encodes the explicit table polynomial to 2δ.
Positive total mass is used only to identify the reference preparation. -/
theorem actual_polynomial_error (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (hM : 0 < weights.sum) (seed : Reg a) :
    ‖compress (initialFrame weights K a n seed)
        (evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)))
        (initialFrame weights K a n seed) -
      polynomialTarget weights K a n τ V seed‖ ≤ 2*(1/(2:ℝ)^k) := by
  have h := compressed_reference_error weights k K a n τ V hV Q hQ seed
  change ‖compress (initialFrame weights K a n seed)
      (evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)))
      (initialFrame weights K a n seed) -
    compress (initialFrame weights K a n seed)
      ((referenceMatrix weights K a n)ᴴ *
        evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)) *
        referenceMatrix weights K a n) (initialFrame weights K a n seed)‖ ≤
      2*(1/(2:ℝ)^k) at h
  rw [TaylorReferenceLCU.reference_polynomial_corner weights K a n τ V Q hQ hM seed] at h
  exact h

/-- Unified consumer: all statements refer to this one finite program. -/
theorem actual_lcu (weights : List ℕ) (k K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (hM : 0 < weights.sum) (seed : Reg a) :
    TaylorQueryInstructions.Legal (instructions weights k K a n τ) ∧
      adjointQueryCount (TaylorQueryInstructions.compile (instructions weights k K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions weights k K a n τ)) ≤
        2*(TaylorPreparationPlacement.instructions weights k K a n).length +
          K*(1200*width weights+604+6*a)+1200*width weights+606 ∧
      evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)) ∈
        Matrix.unitaryGroup (Physical (width weights) K a n) ℂ ∧
      ‖compress (initialFrame weights K a n seed)
          (evaluate Q (TaylorQueryInstructions.compile (instructions weights k K a n τ)))
          (initialFrame weights K a n seed) -
        polynomialTarget weights K a n τ V seed‖ ≤ 2*(1/(2:ℝ)^k) :=
  ⟨instructions_legal weights k K a n τ,
    (compiled_resources weights k K a n τ).1,
    (compiled_resources weights k K a n τ).2,
    actual_unitary weights k K a n τ V hV Q hQ,
    actual_polynomial_error weights k K a n τ V hV Q hQ hM seed⟩

noncomputable def taylorTarget (p Q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (seed : Reg a) :
    Matrix (Reg n) (Reg n) ℂ :=
  ∑ l : Fin (K+1),
    (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) •
      (TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ)^l.val •
        (compress (encodingFiber seed) V (encodingFiber seed))^l.val)

set_option maxHeartbeats 800000 in
/-- The actual approximate finite program consumes the emitted Taylor table.
The two real padding sectors cancel in the reference comparison only; no
ideal support assumption is made about the actual approximate amplitudes. -/
theorem actual_half_taylor_error (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a) :
    ‖compress (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed) -
      (1/2:ℂ) • taylorTarget p Q K a n τ V seed‖ ≤ 2*(1/(2:ℝ)^k) := by
  have h := compressed_reference_error (TaylorWeightedPolynomial.lengthTable p Q K)
    k K a n τ V hV Qsrc hsrc seed
  simp only [selectMatrix] at h
  rw [TaylorWeightedPolynomial.reference_half_taylor p Q K a n hQpos hp τ V Qsrc hsrc seed] at h
  exact h

set_option maxHeartbeats 800000 in
/-- Normalization two doubles the half-block error: its PREPARE contribution
is 4*2^-k for the unhalved polynomial, rather than 2*2^-k. -/
theorem actual_normalized_taylor_error (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a) :
    ‖(2:ℂ) • compress (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed) -
      taylorTarget p Q K a n τ V seed‖ ≤ 4*(1/(2:ℝ)^k) := by
  let A := compress (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
    (evaluate Qsrc (TaylorQueryInstructions.compile
      (instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
    (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
  let T := taylorTarget p Q K a n τ V seed
  have h : ‖A - (1/2:ℂ) • T‖ ≤ 2*(1/(2:ℝ)^k) :=
    actual_half_taylor_error p Q K k a n hQpos hp τ V hV Qsrc hsrc seed
  have he : (2:ℂ) • A - T = (2:ℂ) • (A - (1/2:ℂ) • T) := by
    simp only [smul_sub, smul_smul]
    norm_num
  change ‖(2:ℂ) • A - T‖ ≤ 4*(1/(2:ℝ)^k)
  rw [he, norm_smul, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

end QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU
