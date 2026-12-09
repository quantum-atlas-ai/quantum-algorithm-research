import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFT
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual two-axis local QFT, the original nodal Fourier ports, and spectator transport. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem nq_pow (n : ℕ) : 2^(n+1) = 2*2^n := by rw [pow_succ, Nat.mul_comm]

private theorem nq_index_injective (m : ℕ) : Function.Injective (q1LSBQFTIndex m) := by
  intro x y h
  have hf := (bitVecEquiv m).injective h
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

private theorem nq_word_value (m t : ℕ) :
    booleanWordLSBValue m (booleanWordLSBFromNat m t) = t % 2^m :=
  (boolean_word_lsb_from_nat_and_castSucc m t (fun _ => false)).1

private theorem nq_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro x y h
  apply nq_index_injective m
  exact Fin.ext h

private theorem nq_alias_axis (n : ℕ) (e : Fin 2) (k : Fin (2^n)) :
    Fin.snoc (booleanWordLSBFromNat n k.val) (decide (e.val=1)) =
      booleanWordLSBFromNat (n+1) (e.val*2^n+k.val) := by
  apply nq_lsb_injective (n+1)
  have hs := (boolean_word_lsb_from_nat_and_castSucc n 0
    (Fin.snoc (booleanWordLSBFromNat n k.val) (decide (e.val=1)))).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, nq_word_value, Nat.mod_eq_of_lt k.isLt] at hs
  rw [hs, nq_word_value, Nat.mod_eq_of_lt]
  · have he := e.isLt
    by_cases h : e.val=1
    · simp [h, Nat.add_comm]
    · have hz : e.val=0 := by omega
      simp [hz]
  · rw [nq_pow]
    have he := e.isLt
    have hk := k.isLt
    interval_cases e.val <;> simp_all <;> omega

private theorem nq_alias_word (n : ℕ) (a : Q1AliasCoords (2^n)) :
    q1NodalQFTAliasWord n a =
      q1NodalQFTNodeWord n (q1NodalAliasIndex2D (2^n) a) := by
  unfold q1NodalQFTAliasWord q1NodalQFTNodeWord
  congr 1
  apply Prod.ext
  · simpa [q1NodalAliasIndex2D, q1AliasTensorShuffle, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using nq_alias_axis n a.1.1 a.2.1
  · simpa [q1NodalAliasIndex2D, q1AliasTensorShuffle, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using nq_alias_axis n a.1.2 a.2.2

private def nqDecode (n : ℕ) (x : Reg (n+1)) : Fin (2*2^n) :=
  ⟨(q1LSBQFTIndex (n+1) x).val, by rw [← nq_pow]; exact (q1LSBQFTIndex (n+1) x).isLt⟩

private noncomputable def nqAxis (n : ℕ) : Fin (2*2^n) ≃ Reg (n+1) where
  toFun i := booleanWordLSBFromNat (n+1) i.val
  invFun := nqDecode n
  left_inv i := by
    apply Fin.ext
    have hi : i.val < 2^(n+1) := by rw [nq_pow]; exact i.isLt
    change booleanWordLSBValue (n+1) (booleanWordLSBFromNat (n+1) i.val) = i.val
    rw [nq_word_value, Nat.mod_eq_of_lt hi]
  right_inv x := by
    apply nq_index_injective (n+1)
    exact (q1_lsb_qft_positive_matrix (n+1)).2.2.1 (q1LSBQFTIndex (n+1) x)

private noncomputable def nqNodeEquiv (n : ℕ) :
    (Fin (2*2^n) × Fin (2*2^n)) ≃ Reg (q1NodalQFTWidth n) :=
  (Equiv.prodCongr (nqAxis n) (nqAxis n)).trans (q1NodalQFTSplit n).symm

private theorem nq_node_equiv (n : ℕ) (i : Fin (2*2^n) × Fin (2*2^n)) :
    q1NodalQFTNodeWord n i = nqNodeEquiv n i := by rfl

private theorem nq_delta_isometry {H A : Type*} [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] (f : A → H) (hf : Function.Injective f) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (fun h a => Qatlib.Foundations.PureStateMath.Ket (f a) h) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket]
  · have hn : f i ≠ f j := fun he => h (hf he)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Ket, Ne.symm hn, h]

private theorem nq_node_injective (n : ℕ) : Function.Injective (q1NodalQFTNodeWord n) :=
  (nqNodeEquiv n).injective

private theorem nq_alias_injective (n : ℕ) : Function.Injective (q1NodalQFTAliasWord n) := by
  intro a b h
  apply (q1NodalAliasIndex2D (2^n)).injective
  apply nq_node_injective n
  simpa only [nq_alias_word] using h

private theorem nq_first_extend (n : ℕ) (x y : Reg ((n+1))) :
    wireContextExtend (q1NodalQFTFirstWires n)
      ((q1NodalQFTSplit n).symm ((fun _ => false), y)) x =
        (q1NodalQFTSplit n).symm (x,y) := by
  apply (q1NodalQFTSplit n).injective
  apply Prod.ext
  · funext i
    change wireContextExtend (q1NodalQFTFirstWires n)
      ((q1NodalQFTSplit n).symm ((fun _ => false), y)) x
        (q1NodalQFTFirstWires n i) = _
    rw [(wire_context_extend _ _ _ _).1 x i]
    exact (congrArg (fun z => z.1 i) ((q1NodalQFTSplit n).apply_symm_apply (x,y))).symm
  · funext i
    have hn : ¬ ∃ j, q1NodalQFTFirstWires n j =
        Fin.natAdd ((n+1)) i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change j.val = (n+1) + i.val at hv
      have := j.isLt
      omega
    change wireContextExtend (q1NodalQFTFirstWires n)
      ((q1NodalQFTSplit n).symm ((fun _ => false), y)) x
        (Fin.natAdd ((n+1)) i) = _
    rw [(wire_context_extend _ _ _ _).2.1 x _ hn]
    change ((q1NodalQFTSplit n)
      ((q1NodalQFTSplit n).symm ((fun _ => false),y))).2 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.2 i) ((q1NodalQFTSplit n).apply_symm_apply (x,y))).symm

private theorem nq_second_extend (n : ℕ) (x y : Reg ((n+1))) :
    wireContextExtend (q1NodalQFTSecondWires n)
      ((q1NodalQFTSplit n).symm (x,(fun _ => false))) y =
        (q1NodalQFTSplit n).symm (x,y) := by
  apply (q1NodalQFTSplit n).injective
  apply Prod.ext
  · funext i
    have hn : ¬ ∃ j, q1NodalQFTSecondWires n j =
        Fin.castAdd ((n+1)) i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change (n+1) + j.val = i.val at hv
      have := i.isLt
      omega
    change wireContextExtend (q1NodalQFTSecondWires n)
      ((q1NodalQFTSplit n).symm (x,(fun _ => false))) y
        (Fin.castAdd ((n+1)) i) = _
    rw [(wire_context_extend _ _ _ _).2.1 y _ hn]
    change ((q1NodalQFTSplit n)
      ((q1NodalQFTSplit n).symm (x,(fun _ => false)))).1 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.1 i) ((q1NodalQFTSplit n).apply_symm_apply (x,y))).symm
  · funext i
    change wireContextExtend (q1NodalQFTSecondWires n)
      ((q1NodalQFTSplit n).symm (x,(fun _ => false))) y
        (q1NodalQFTSecondWires n i) = _
    rw [(wire_context_extend _ _ _ _).1 y i]
    exact (congrArg (fun z => z.2 i) ((q1NodalQFTSplit n).apply_symm_apply (x,y))).symm

private theorem nq_first_embed (n : ℕ) (y : Reg ((n+1)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg ((n+1)))) (s : Reg (q1NodalQFTWidth n)) :
    wireContextEmbed (q1NodalQFTFirstWires n)
      ((q1NodalQFTSplit n).symm ((fun _ => false),y)) ψ s =
        ψ (q1NodalQFTSplit n s).1 * Qatlib.Foundations.PureStateMath.Ket y (q1NodalQFTSplit n s).2 := by
  have he (x : Reg ((n+1))) :
      s = (q1NodalQFTSplit n).symm (x,y) ↔
        (q1NodalQFTSplit n s).1 = x ∧ (q1NodalQFTSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, nq_first_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hy : (q1NodalQFTSplit n s).2 = y <;> simp [hy]

private theorem nq_second_embed (n : ℕ) (x : Reg ((n+1)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg ((n+1)))) (s : Reg (q1NodalQFTWidth n)) :
    wireContextEmbed (q1NodalQFTSecondWires n)
      ((q1NodalQFTSplit n).symm (x,(fun _ => false))) ψ s =
        Qatlib.Foundations.PureStateMath.Ket x (q1NodalQFTSplit n s).1 * ψ (q1NodalQFTSplit n s).2 := by
  have he (y : Reg ((n+1))) :
      s = (q1NodalQFTSplit n).symm (x,y) ↔
        (q1NodalQFTSplit n s).1 = x ∧ (q1NodalQFTSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, nq_second_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hx : (q1NodalQFTSplit n s).1 = x <;> simp [hx]

private theorem nq_first_operator (n : ℕ)
    (gs : List (ReflectionGate ((n+1)))) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (q1NodalQFTFirstWires n))) =
      (reflectionProgramMatrix gs ⊗ₖ (1 : Matrix (Reg ((n+1)))
        (Reg ((n+1))) ℂ)).submatrix
          (q1NodalQFTSplit n) (q1NodalQFTSplit n) := by
  ext s t
  have h := wire_context_program ((n+1)) (q1NodalQFTWidth n)
    (q1NodalQFTFirstWires n)
    ((q1NodalQFTSplit n).symm ((fun _ => false),(q1NodalQFTSplit n t).2))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (q1NodalQFTSplit n t).1)
  rw [wire_context_ket, nq_first_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, nq_first_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

private theorem nq_second_operator (n : ℕ)
    (gs : List (ReflectionGate ((n+1)))) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (q1NodalQFTSecondWires n))) =
      ((1 : Matrix (Reg ((n+1))) (Reg ((n+1))) ℂ) ⊗ₖ
        reflectionProgramMatrix gs).submatrix
          (q1NodalQFTSplit n) (q1NodalQFTSplit n) := by
  ext s t
  have h := wire_context_program ((n+1)) (q1NodalQFTWidth n)
    (q1NodalQFTSecondWires n)
    ((q1NodalQFTSplit n).symm ((q1NodalQFTSplit n t).1,(fun _ => false)))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (q1NodalQFTSplit n t).2)
  rw [wire_context_ket, nq_second_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, nq_second_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

/-- Exact costs of the two actual coordinate words and their actual inverse. -/
theorem q1_nodal_qft_resources :
  ∀ n : ℕ,
    reflectionLegal (q1NodalQFTSteps n) ∧
    reflectionLegal (q1NodalQFTAdjointSteps n) ∧
    reflectionProgramMatrix (q1NodalQFTSteps n) ∈
      Matrix.unitaryGroup (Reg (q1NodalQFTWidth n)) ℂ ∧
    (q1NodalQFTSteps n).length = 2*q1LSBQFTGateBudget (n+1) ∧
    (q1NodalQFTAdjointSteps n).length = 2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTSteps n)) = 2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTAdjointSteps n)) = 2*q1LSBQFTGateBudget (n+1) ∧
    QueryCount (reflectionCompile (q1NodalQFTSteps n)) = 0 ∧
    QueryCount (reflectionCompile (q1NodalQFTAdjointSteps n)) = 0 ∧
    2*q1LSBQFTGateBudget (n+1) ≤ 5*(n+1)^2 := by
  intro n
  have h := q1_lsb_qft_resources.1 (n+1)
  have hl : reflectionLegal (q1NodalQFTSteps n) := by
    rw [q1NodalQFTSteps, reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ h.1, knownWireMapList_legal _ _ h.1⟩
  have hi : reflectionLegal (q1NodalQFTAdjointSteps n) := reflectionAdjoint_legal _ hl
  have hlen : (q1NodalQFTSteps n).length = 2*q1LSBQFTGateBudget (n+1) := by
    simp only [q1NodalQFTSteps, List.length_append, List.length_map, h.2.2.2.1]
    omega
  have hilen : (q1NodalQFTAdjointSteps n).length = 2*q1LSBQFTGateBudget (n+1) :=
    (reflectionAdjoint_length _).trans hlen
  refine ⟨hl, hi, reflectionProgramMatrix_unitary _ hl, hlen, hilen,
    (gateCount_reflectionCompile _).trans hlen, (gateCount_reflectionCompile _).trans hilen,
    queryCount_reflectionCompile _, queryCount_reflectionCompile _, ?_⟩
  have hp := Nat.div_mul_le_self ((n+1)*n) 2
  have hs := Nat.div_mul_le_self (n+1) 2
  simp only [q1LSBQFTGateBudget, Nat.add_sub_cancel]
  nlinarith

/-- The full workspace matrix is the tensor of the two actual positive QFTs. -/
theorem q1_nodal_qft_full_operator :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1NodalQFTSteps n) =
      (q1LSBQFTTarget (n+1) ⊗ₖ q1LSBQFTTarget (n+1)).submatrix
        (q1NodalQFTSplit n) (q1NodalQFTSplit n) ∧
    reflectionProgramMatrix (q1NodalQFTAdjointSteps n) =
      (reflectionProgramMatrix (q1NodalQFTSteps n))ᴴ := by
  intro n
  refine ⟨?_, reflectionAdjoint_matrix _ (q1_nodal_qft_resources n).1⟩
  have h := (q1_lsb_qft_resources.1 (n+1)).1
  rw [q1NodalQFTSteps, reflectionProgramMatrix_append,
    nq_second_operator n _ h, nq_first_operator n _ h, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (q1_lsb_qft_positive_matrix (n+1)).1]

private theorem nq_qft_entry (n : ℕ) (x : Reg (n+1)) (i : Fin (2*2^n)) :
    q1LSBQFTTarget (n+1) x (booleanWordLSBFromNat (n+1) i.val) =
      QFTMatrix (2*2^n) (nqDecode n x) i := by
  have hi : i.val < 2^(n+1) := by rw [nq_pow]; exact i.isLt
  have hw : (q1LSBQFTIndex (n+1) (booleanWordLSBFromNat (n+1) i.val)).val = i.val := by
    change booleanWordLSBValue (n+1) (booleanWordLSBFromNat (n+1) i.val) = i.val
    rw [nq_word_value, Nat.mod_eq_of_lt hi]
  simp only [q1LSBQFTTarget, QFTMatrix, Matrix.of_apply, hw, nqDecode, nq_pow]

private noncomputable def nqFourier (n : ℕ) := QFTMatrix (2*2^n) ⊗ₖ QFTMatrix (2*2^n)

private theorem nq_forward_entry (n : ℕ) (x : Reg (q1NodalQFTWidth n))
    (i : Fin (2*2^n) × Fin (2*2^n)) :
    reflectionProgramMatrix (q1NodalQFTSteps n) x (q1NodalQFTNodeWord n i) =
      nqFourier n ((nqNodeEquiv n).symm x) i := by
  rw [(q1_nodal_qft_full_operator n).1]
  simp only [Matrix.submatrix_apply, q1NodalQFTNodeWord, Equiv.apply_symm_apply]
  change q1LSBQFTTarget (n+1) ((q1NodalQFTSplit n) x).1
      (booleanWordLSBFromNat (n+1) i.1.val) *
    q1LSBQFTTarget (n+1) ((q1NodalQFTSplit n) x).2
      (booleanWordLSBFromNat (n+1) i.2.val) = _
  exact congrArg₂ (·*·) (nq_qft_entry n _ i.1) (nq_qft_entry n _ i.2)

private theorem nq_frame_mul (n : ℕ) {J : Type*}
    (M : Matrix (Fin (2*2^n) × Fin (2*2^n)) J ℂ)
    (x : Reg (q1NodalQFTWidth n)) (j : J) :
    (q1NodalQFTNodeFrame n * M) x j = M ((nqNodeEquiv n).symm x) j := by
  have he (i : Fin (2*2^n) × Fin (2*2^n)) :
      x = nqNodeEquiv n i ↔ i=(nqNodeEquiv n).symm x := by
    constructor
    · intro h
      simpa using (congrArg (nqNodeEquiv n).symm h).symm
    · intro h
      subst i
      exact ((nqNodeEquiv n).apply_symm_apply x).symm
  simp [Matrix.mul_apply, q1NodalQFTNodeFrame, Qatlib.Foundations.PureStateMath.Ket, nq_node_equiv, he]

private theorem nq_forward (n : ℕ) :
    reflectionProgramMatrix (q1NodalQFTSteps n) * q1NodalQFTAliasFrame n =
      q1NodalQFTNodeFrame n * q1NodalAliasFourier2D (2^n) := by
  ext x a
  rw [nq_frame_mul]
  change (∑ y, reflectionProgramMatrix (q1NodalQFTSteps n) x y *
    Qatlib.Foundations.PureStateMath.Ket (q1NodalQFTAliasWord n a) y) = _
  simp only [Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [nq_alias_word, nq_forward_entry]
  rfl

/-- Literal high-alias-bit ports implement the original full nodal Fourier synthesis. -/
theorem q1_nodal_qft_original_W :
  ∀ n : ℕ,
    (∀ a : Q1AliasCoords (2^n),
      q1NodalQFTAliasWord n a =
        q1NodalQFTNodeWord n (q1NodalAliasIndex2D (2^n) a)) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTNodeFrame n) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTAliasFrame n) ∧
    reflectionProgramMatrix (q1NodalQFTSteps n) * q1NodalQFTAliasFrame n =
      q1NodalQFTNodeFrame n * q1NodalAliasFourier2D (2^n) ∧
    reflectionProgramMatrix (q1NodalQFTAdjointSteps n) * q1NodalQFTNodeFrame n =
      q1NodalQFTAliasFrame n * (q1NodalAliasFourier2D (2^n))ᴴ ∧
    (q1NodalQFTNodeFrame n)ᴴ * reflectionProgramMatrix (q1NodalQFTSteps n) *
      q1NodalQFTAliasFrame n = q1NodalAliasFourier2D (2^n) := by
  intro n
  have hj : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTNodeFrame n) :=
    nq_delta_isometry _ (nq_node_injective n)
  have ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTAliasFrame n) :=
    nq_delta_isometry _ (nq_alias_injective n)
  have hf := nq_forward n
  have hi : reflectionProgramMatrix (q1NodalQFTAdjointSteps n) * q1NodalQFTNodeFrame n =
      q1NodalQFTAliasFrame n * (q1NodalAliasFourier2D (2^n))ᴴ := by
    rw [(q1_nodal_qft_full_operator n).2]
    have hu : (reflectionProgramMatrix (q1NodalQFTSteps n))ᴴ *
        reflectionProgramMatrix (q1NodalQFTSteps n) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (q1_nodal_qft_resources n).2.2.1
    have hw := (q1_nodal_alias_fourier_2d_unitary (2^n)).2
    calc
      _ = (reflectionProgramMatrix (q1NodalQFTSteps n))ᴴ *
          (q1NodalQFTNodeFrame n * q1NodalAliasFourier2D (2^n)) *
            (q1NodalAliasFourier2D (2^n))ᴴ := by
        simp only [Matrix.mul_assoc, hw, Matrix.mul_one]
      _ = (reflectionProgramMatrix (q1NodalQFTSteps n))ᴴ *
          (reflectionProgramMatrix (q1NodalQFTSteps n) * q1NodalQFTAliasFrame n) *
            (q1NodalAliasFourier2D (2^n))ᴴ := by rw [hf]
      _ = _ := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  refine ⟨nq_alias_word n, hj, ha, hf, hi, ?_⟩
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hj, Matrix.one_mul]

private noncomputable def nqLiftMatrix {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L) :
    Matrix (Reg L) (Reg d) ℂ := fun x y => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s y) x

private theorem nq_lift_frame {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L)
    {A : Type*} (f : A → Reg d) :
    Matrix.of (fun x a => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s (f a)) x) =
      nqLiftMatrix e s * Matrix.of (fun y a => Qatlib.Foundations.PureStateMath.Ket (f a) y) := by
  ext x a
  simp [nqLiftMatrix, Matrix.mul_apply, Qatlib.Foundations.PureStateMath.Ket]

private theorem nq_lift_operator {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L)
    (gs : List (ReflectionGate d)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap e)) * nqLiftMatrix e s =
      nqLiftMatrix e s * reflectionProgramMatrix gs := by
  ext x i
  have hh := wire_context_program d L e s gs hgs (Qatlib.Foundations.PureStateMath.Ket i)
  rw [wire_context_ket, run_reflectionCompile, run_reflectionCompile] at hh
  have h := congrFun hh x
  simpa [ApplyGate, mulVec_ket_apply,
    nqLiftMatrix, Matrix.mul_apply, wireContextEmbed, mul_comm, Qatlib.Foundations.PureStateMath.Ket] using h

private theorem nq_lift_isometry {d L : ℕ} (e : Fin d ↪ Fin L) (s : Reg L)
    {A : Type*} [Fintype A] [DecidableEq A] (F : Matrix (Reg d) A ℂ)
    (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (nqLiftMatrix e s * F) := by
  have hT : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (nqLiftMatrix e s) :=
    nq_delta_isometry _ (wire_context_extend d L e s).2.2
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at hF hT ⊢
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (nqLiftMatrix e s),
    hT, Matrix.one_mul]
  exact hF

private theorem nq_adjoint_map {d L : ℕ} (e : Fin d ↪ Fin L)
    (gs : List (ReflectionGate d)) :
    reflectionAdjoint (gs.map (knownWireGateMap e)) =
      (reflectionAdjoint gs).map (knownWireGateMap e) := by
  have hc : (fun g : ReflectionGate d => reflectionGateAdjoint (knownWireGateMap e g)) =
      (fun g : ReflectionGate d => knownWireGateMap e (reflectionGateAdjoint g)) := by
    funext g
    rcases g with ⟨w,U⟩ | ⟨c,t⟩ <;> rfl
  simp only [reflectionAdjoint, List.map_reverse, List.map_map, Function.comp_def, hc]

/-- The same actual two-axis word transports both ports in every spectator context. -/
theorem q1_nodal_qft_lift :
  ∀ (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L),
    reflectionLegal (q1NodalQFTLiftSteps n e) ∧
    reflectionLegal (q1NodalQFTLiftAdjointSteps n e) ∧
    q1NodalQFTLiftAdjointSteps n e =
      (q1NodalQFTAdjointSteps n).map (knownWireGateMap e) ∧
    GateCount (reflectionCompile (q1NodalQFTLiftSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) ∧
    GateCount (reflectionCompile (q1NodalQFTLiftAdjointSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) ∧
    QueryCount (reflectionCompile (q1NodalQFTLiftSteps n e)) = 0 ∧
    QueryCount (reflectionCompile (q1NodalQFTLiftAdjointSteps n e)) = 0 ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTLiftNodeFrame n e s) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1NodalQFTLiftAliasFrame n e s) ∧
    reflectionProgramMatrix (q1NodalQFTLiftSteps n e) * q1NodalQFTLiftAliasFrame n e s =
      q1NodalQFTLiftNodeFrame n e s * q1NodalAliasFourier2D (2^n) ∧
    reflectionProgramMatrix (q1NodalQFTLiftAdjointSteps n e) *
        q1NodalQFTLiftNodeFrame n e s =
      q1NodalQFTLiftAliasFrame n e s * (q1NodalAliasFourier2D (2^n))ᴴ := by
  intro n L e s
  have h := q1_nodal_qft_resources n
  have hl : reflectionLegal (q1NodalQFTLiftSteps n e) := knownWireMapList_legal e _ h.1
  have hi : reflectionLegal (q1NodalQFTLiftAdjointSteps n e) := reflectionAdjoint_legal _ hl
  have hword : q1NodalQFTLiftAdjointSteps n e =
      (q1NodalQFTAdjointSteps n).map (knownWireGateMap e) := nq_adjoint_map e _
  have hg : GateCount (reflectionCompile (q1NodalQFTLiftSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) := by
    rw [gateCount_reflectionCompile, q1NodalQFTLiftSteps, List.length_map, h.2.2.2.1]
  have hgi : GateCount (reflectionCompile (q1NodalQFTLiftAdjointSteps n e)) =
      2*q1LSBQFTGateBudget (n+1) := by
    rw [gateCount_reflectionCompile, q1NodalQFTLiftAdjointSteps, reflectionAdjoint_length,
      q1NodalQFTLiftSteps, List.length_map, h.2.2.2.1]
  have hj : q1NodalQFTLiftNodeFrame n e s = nqLiftMatrix e s * q1NodalQFTNodeFrame n :=
    nq_lift_frame e s _
  have ha : q1NodalQFTLiftAliasFrame n e s = nqLiftMatrix e s * q1NodalQFTAliasFrame n :=
    nq_lift_frame e s _
  have hw := q1_nodal_qft_original_W n
  refine ⟨hl, hi, hword, hg, hgi, queryCount_reflectionCompile _,
    queryCount_reflectionCompile _, ?_, ?_, ?_, ?_⟩
  · rw [hj]
    exact nq_lift_isometry e s _ hw.2.1
  · rw [ha]
    exact nq_lift_isometry e s _ hw.2.2.1
  · rw [ha, hj, q1NodalQFTLiftSteps, ← Matrix.mul_assoc, nq_lift_operator e s _ h.1,
      Matrix.mul_assoc, hw.2.2.2.1, Matrix.mul_assoc]
  · rw [hj, ha, hword, ← Matrix.mul_assoc, nq_lift_operator e s _ h.2.1,
      Matrix.mul_assoc, hw.2.2.2.2.1, Matrix.mul_assoc]

end QuantumAlgorithmResearch.RitzQuantumAccess
