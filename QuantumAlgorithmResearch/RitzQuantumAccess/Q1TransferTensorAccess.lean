import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferTensorAccessData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferAccess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding

/-!
# Two actual mapped local words encode the assembled reduced transfer

Each axis retains its own averaging flag and borrow workspace. The tensor
matrix identity is derived from the actual two mapped lists; it is not a
tensor operator supplied as a single gate. Finite-tag generation and local
gate counts do not assert a complete machine-clock or factory bound.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem tt_first_extend (n : ℕ) (x y : Reg (q1TransferShiftWidth n)) :
    wireContextExtend (q1TransferTensorFirstWires n)
      ((q1TransferTensorSplit n).symm ((fun _ => false), y)) x =
        (q1TransferTensorSplit n).symm (x,y) := by
  apply (q1TransferTensorSplit n).injective
  apply Prod.ext
  · funext i
    change wireContextExtend (q1TransferTensorFirstWires n)
      ((q1TransferTensorSplit n).symm ((fun _ => false), y)) x
        (q1TransferTensorFirstWires n i) = _
    rw [(wire_context_extend _ _ _ _).1 x i]
    exact (congrArg (fun z => z.1 i) ((q1TransferTensorSplit n).apply_symm_apply (x,y))).symm
  · funext i
    have hn : ¬ ∃ j, q1TransferTensorFirstWires n j =
        Fin.natAdd (q1TransferShiftWidth n) i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change j.val = q1TransferShiftWidth n + i.val at hv
      have := j.isLt
      omega
    change wireContextExtend (q1TransferTensorFirstWires n)
      ((q1TransferTensorSplit n).symm ((fun _ => false), y)) x
        (Fin.natAdd (q1TransferShiftWidth n) i) = _
    rw [(wire_context_extend _ _ _ _).2.1 x _ hn]
    change ((q1TransferTensorSplit n)
      ((q1TransferTensorSplit n).symm ((fun _ => false),y))).2 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.2 i) ((q1TransferTensorSplit n).apply_symm_apply (x,y))).symm

private theorem tt_second_extend (n : ℕ) (x y : Reg (q1TransferShiftWidth n)) :
    wireContextExtend (q1TransferTensorSecondWires n)
      ((q1TransferTensorSplit n).symm (x,(fun _ => false))) y =
        (q1TransferTensorSplit n).symm (x,y) := by
  apply (q1TransferTensorSplit n).injective
  apply Prod.ext
  · funext i
    have hn : ¬ ∃ j, q1TransferTensorSecondWires n j =
        Fin.castAdd (q1TransferShiftWidth n) i := by
      rintro ⟨j,h⟩
      have hv := congrArg Fin.val h
      change q1TransferShiftWidth n + j.val = i.val at hv
      have := i.isLt
      omega
    change wireContextExtend (q1TransferTensorSecondWires n)
      ((q1TransferTensorSplit n).symm (x,(fun _ => false))) y
        (Fin.castAdd (q1TransferShiftWidth n) i) = _
    rw [(wire_context_extend _ _ _ _).2.1 y _ hn]
    change ((q1TransferTensorSplit n)
      ((q1TransferTensorSplit n).symm (x,(fun _ => false)))).1 i = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun z => z.1 i) ((q1TransferTensorSplit n).apply_symm_apply (x,y))).symm
  · funext i
    change wireContextExtend (q1TransferTensorSecondWires n)
      ((q1TransferTensorSplit n).symm (x,(fun _ => false))) y
        (q1TransferTensorSecondWires n i) = _
    rw [(wire_context_extend _ _ _ _).1 y i]
    exact (congrArg (fun z => z.2 i) ((q1TransferTensorSplit n).apply_symm_apply (x,y))).symm

/-- The two real mapped words have their exact local cost and legal instructions. -/
theorem q1_transfer_tensor_resources :
  ∀ n : ℕ,
    q1TransferTensorWidth n = 4+4*n ∧
    reflectionLegal (q1TransferTensorSteps n) ∧
    (q1TransferTensorSteps n).length = (if n = 0 then 6 else 66*n+2) ∧
    QueryCount (reflectionCompile (q1TransferTensorSteps n)) = 0 ∧
    GateCount (reflectionCompile (q1TransferTensorSteps n)) =
      (q1TransferTensorSteps n).length ∧
    q1TransferTensorMatrix n ∈ Matrix.unitaryGroup (Reg (q1TransferTensorWidth n)) ℂ := by
  intro n
  have h := q1_transfer_access_resources n
  have hl : reflectionLegal (q1TransferTensorSteps n) := by
    rw [q1TransferTensorSteps, reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ h.1, knownWireMapList_legal _ _ h.1⟩
  refine ⟨by simp [q1TransferTensorWidth, q1TransferShiftWidth]; omega, hl, ?_,
    queryCount_reflectionCompile _, gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ hl⟩
  rw [q1TransferTensorSteps, List.length_append, List.length_map, List.length_map, h.2.1]
  split_ifs <;> omega

private theorem tt_first_embed (n : ℕ) (y : Reg (q1TransferShiftWidth n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n))) (s : Reg (q1TransferTensorWidth n)) :
    wireContextEmbed (q1TransferTensorFirstWires n)
      ((q1TransferTensorSplit n).symm ((fun _ => false),y)) ψ s =
        ψ (q1TransferTensorSplit n s).1 * Qatlib.Foundations.PureStateMath.Ket y (q1TransferTensorSplit n s).2 := by
  have he (x : Reg (q1TransferShiftWidth n)) :
      s = (q1TransferTensorSplit n).symm (x,y) ↔
        (q1TransferTensorSplit n s).1 = x ∧ (q1TransferTensorSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, tt_first_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hy : (q1TransferTensorSplit n s).2 = y <;> simp [hy]

private theorem tt_second_embed (n : ℕ) (x : Reg (q1TransferShiftWidth n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferShiftWidth n))) (s : Reg (q1TransferTensorWidth n)) :
    wireContextEmbed (q1TransferTensorSecondWires n)
      ((q1TransferTensorSplit n).symm (x,(fun _ => false))) ψ s =
        Qatlib.Foundations.PureStateMath.Ket x (q1TransferTensorSplit n s).1 * ψ (q1TransferTensorSplit n s).2 := by
  have he (y : Reg (q1TransferShiftWidth n)) :
      s = (q1TransferTensorSplit n).symm (x,y) ↔
        (q1TransferTensorSplit n s).1 = x ∧ (q1TransferTensorSplit n s).2 = y := by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [wireContextEmbed, tt_second_extend, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, he]
  by_cases hx : (q1TransferTensorSplit n s).1 = x <;> simp [hx]

private theorem tt_first_operator (n : ℕ)
    (gs : List (ReflectionGate (q1TransferShiftWidth n))) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (q1TransferTensorFirstWires n))) =
      (reflectionProgramMatrix gs ⊗ₖ (1 : Matrix (Reg (q1TransferShiftWidth n))
        (Reg (q1TransferShiftWidth n)) ℂ)).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  ext s t
  have h := wire_context_program (q1TransferShiftWidth n) (q1TransferTensorWidth n)
    (q1TransferTensorFirstWires n)
    ((q1TransferTensorSplit n).symm ((fun _ => false),(q1TransferTensorSplit n t).2))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (q1TransferTensorSplit n t).1)
  rw [wire_context_ket, tt_first_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, tt_first_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

private theorem tt_second_operator (n : ℕ)
    (gs : List (ReflectionGate (q1TransferShiftWidth n))) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (gs.map (knownWireGateMap (q1TransferTensorSecondWires n))) =
      ((1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ) ⊗ₖ
        reflectionProgramMatrix gs).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  ext s t
  have h := wire_context_program (q1TransferShiftWidth n) (q1TransferTensorWidth n)
    (q1TransferTensorSecondWires n)
    ((q1TransferTensorSplit n).symm ((q1TransferTensorSplit n t).1,(fun _ => false)))
    gs hgs (Qatlib.Foundations.PureStateMath.Ket (q1TransferTensorSplit n t).2)
  rw [wire_context_ket, tt_second_extend, Equiv.symm_apply_apply] at h
  have hs := congrFun h s
  simpa only [run_reflectionCompile, tt_second_embed, ApplyGate, mulVec_ket_apply,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using hs

/-- The entire actual workspace operator is the two-axis tensor, after reading its wires. -/
theorem q1_transfer_tensor_operator :
  ∀ n : ℕ,
    q1TransferTensorMatrix n =
      (reflectionProgramMatrix (q1TransferAccessSteps n) ⊗ₖ
        reflectionProgramMatrix (q1TransferAccessSteps n)).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  intro n
  have h := (q1_transfer_access_resources n).1
  rw [q1TransferTensorMatrix, q1TransferTensorSteps, reflectionProgramMatrix_append,
    tt_second_operator n _ h, tt_first_operator n _ h, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem tt_frame_isometry (n : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (F : Matrix (Reg (q1TransferShiftWidth n)) I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry ((F ⊗ₖ F).submatrix (q1TransferTensorSplit n) id) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at hF ⊢
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hF,
    Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- The distinct two-axis input and output frames retain orthonormal columns. -/
theorem q1_transfer_tensor_frames :
  ∀ n : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferTensorLeftFrame n) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TransferTensorRightFrame n) := by
  intro n
  exact ⟨tt_frame_isometry n _ (q1_transfer_access_frames n).1,
    tt_frame_isometry n _ (q1_transfer_access_frames n).2⟩

/-- The real local word compresses to the original assembled reduced interpolator. -/
theorem q1_transfer_tensor_corner :
  ∀ n : ℕ,
    (q1TransferTensorLeftFrame n)ᴴ * q1TransferTensorMatrix n *
      q1TransferTensorRightFrame n =
        q1PeriodicReducedTransfer2D (q1TransferAccessNodes n) := by
  intro n
  rw [q1TransferTensorLeftFrame, q1TransferTensorRightFrame, q1_transfer_tensor_operator,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    q1_transfer_access_corner, Matrix.submatrix_id_id]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  unfold q1PeriodicReducedTransfer2D q1PeriodicInterpolation2D
  congr 1
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  simp only [one_div, ← mul_inv, hs]

/-- Exact normalization-one access uses the actual word and both actual ports. -/
theorem q1_transfer_tensor_block_encoding :
  ∀ n : ℕ,
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedTransfer2D (q1TransferAccessNodes n))
      (q1TransferTensorMatrix n) (q1TransferTensorLeftFrame n)
      (q1TransferTensorRightFrame n) 1 0 := by
  intro n
  apply Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding
  exact ⟨(q1_transfer_tensor_resources n).2.2.2.2.2,
    (q1_transfer_tensor_frames n).1, (q1_transfer_tensor_frames n).2,
    q1_transfer_tensor_corner n⟩

private theorem tt_first_gate (n : ℕ) (g : ReflectionGate (q1TransferShiftWidth n))
    (hg : reflectionGateLegal g) :
    reflectionGateMatrix (knownWireGateMap (q1TransferTensorFirstWires n) g) =
      (reflectionGateMatrix g ⊗ₖ (1 : Matrix (Reg (q1TransferShiftWidth n))
        (Reg (q1TransferShiftWidth n)) ℂ)).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  simpa only [List.map_cons, List.map_nil, reflectionProgramMatrix, Matrix.one_mul]
    using tt_first_operator n [g] (by simpa [reflectionLegal] using hg)

private theorem tt_second_gate (n : ℕ) (g : ReflectionGate (q1TransferShiftWidth n))
    (hg : reflectionGateLegal g) :
    reflectionGateMatrix (knownWireGateMap (q1TransferTensorSecondWires n) g) =
      ((1 : Matrix (Reg (q1TransferShiftWidth n))
        (Reg (q1TransferShiftWidth n)) ℂ) ⊗ₖ reflectionGateMatrix g).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  simpa only [List.map_cons, List.map_nil, reflectionProgramMatrix, Matrix.one_mul]
    using tt_second_operator n [g] (by simpa [reflectionLegal] using hg)

private theorem tt_code_first_legal (n : ℕ) (g : FiniteGateCode)
    (hg : finiteCodeLegal (q1TransferShiftWidth n) g = true) :
    finiteCodeLegal (q1TransferTensorWidth n) g = true := by
  cases g <;> simp only [finiteCodeLegal, decide_eq_true_eq] at hg ⊢ <;>
    simp only [q1TransferTensorWidth] <;> omega

private theorem tt_code_second_legal (n : ℕ) (g : FiniteGateCode)
    (hg : finiteCodeLegal (q1TransferShiftWidth n) g = true) :
    finiteCodeLegal (q1TransferTensorWidth n)
      (q1TransferTensorOffsetCode (q1TransferShiftWidth n) g) = true := by
  cases g <;> simp only [finiteCodeLegal, q1TransferTensorOffsetCode, decide_eq_true_eq] at hg ⊢ <;>
    simp only [q1TransferTensorWidth] <;> omega

private theorem tt_code_first_matrix (n : ℕ) (g : FiniteGateCode)
    (hg : finiteCodeLegal (q1TransferShiftWidth n) g = true) :
    finiteCodeMatrix (q1TransferTensorWidth n) g =
      (finiteCodeMatrix (q1TransferShiftWidth n) g ⊗ₖ
        (1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ)).submatrix
            (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  have hb := tt_code_first_legal n g hg
  cases g with
  | h w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : w < q1TransferTensorWidth n := by simpa [finiteCodeLegal] using hb
    have hgate := tt_first_gate n (.inl (⟨w,hw⟩,Hadamard)) hadamard_unitary
    dsimp only [knownWireGateMap, q1TransferTensorFirstWires, knownPrefixWires,
      reflectionGateMatrix] at hgate
    change wireGate (q1TransferTensorWidth n) ⟨w,hW⟩ Hadamard = _ at hgate
    simpa [finiteCodeMatrix, hw, hW] using hgate
  | x w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : w < q1TransferTensorWidth n := by simpa [finiteCodeLegal] using hb
    have hgate := tt_first_gate n (.inl (⟨w,hw⟩,PauliX)) pauliX_unitary
    dsimp only [knownWireGateMap, q1TransferTensorFirstWires, knownPrefixWires,
      reflectionGateMatrix] at hgate
    change wireGate (q1TransferTensorWidth n) ⟨w,hW⟩ PauliX = _ at hgate
    simpa [finiteCodeMatrix, hw, hW] using hgate
  | t w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : w < q1TransferTensorWidth n := by simpa [finiteCodeLegal] using hb
    have hgate := tt_first_gate n (.inl (⟨w,hw⟩,tGate)) tGate_mem_unitary
    dsimp only [knownWireGateMap, q1TransferTensorFirstWires, knownPrefixWires,
      reflectionGateMatrix] at hgate
    change wireGate (q1TransferTensorWidth n) ⟨w,hW⟩ tGate = _ at hgate
    simpa [finiteCodeMatrix, hw, hW] using hgate
  | tdg w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : w < q1TransferTensorWidth n := by simpa [finiteCodeLegal] using hb
    have hgate := tt_first_gate n (.inl (⟨w,hw⟩,tGateAdj)) tGateAdj_mem_unitary
    dsimp only [knownWireGateMap, q1TransferTensorFirstWires, knownPrefixWires,
      reflectionGateMatrix] at hgate
    change wireGate (q1TransferTensorWidth n) ⟨w,hW⟩ tGateAdj = _ at hgate
    simpa [finiteCodeMatrix, hw, hW] using hgate
  | cx c t =>
    have hw : c < q1TransferShiftWidth n ∧ t < q1TransferShiftWidth n ∧ c ≠ t := by
      simpa [finiteCodeLegal] using hg
    have hW : c < q1TransferTensorWidth n ∧ t < q1TransferTensorWidth n ∧ c ≠ t := by
      simpa [finiteCodeLegal] using hb
    have hc : (⟨c,hw.1⟩ : Fin (q1TransferShiftWidth n)) ≠ ⟨t,hw.2.1⟩ :=
      fun h => hw.2.2 (congrArg Fin.val h)
    have hgate := tt_first_gate n (.inr (⟨c,hw.1⟩,⟨t,hw.2.1⟩)) hc
    dsimp only [knownWireGateMap, q1TransferTensorFirstWires, knownPrefixWires,
      reflectionGateMatrix] at hgate
    change cnotGate (q1TransferTensorWidth n) ⟨c,hW.1⟩ ⟨t,hW.2.1⟩ = _ at hgate
    simpa [finiteCodeMatrix, hw, hW] using hgate

private theorem tt_code_second_matrix (n : ℕ) (g : FiniteGateCode)
    (hg : finiteCodeLegal (q1TransferShiftWidth n) g = true) :
    finiteCodeMatrix (q1TransferTensorWidth n)
      (q1TransferTensorOffsetCode (q1TransferShiftWidth n) g) =
      ((1 : Matrix (Reg (q1TransferShiftWidth n))
          (Reg (q1TransferShiftWidth n)) ℂ) ⊗ₖ
        finiteCodeMatrix (q1TransferShiftWidth n) g).submatrix
            (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
  have hb := tt_code_second_legal n g hg
  cases g with
  | h w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : q1TransferShiftWidth n + w < q1TransferTensorWidth n := by
      simpa [finiteCodeLegal, q1TransferTensorOffsetCode] using hb
    have hWrev : w + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    simpa [finiteCodeMatrix, hw, hW, hWrev, q1TransferTensorOffsetCode, knownWireGateMap,
      q1TransferTensorSecondWires, reflectionGateMatrix, Nat.add_comm] using
        tt_second_gate n (.inl (⟨w,hw⟩,Hadamard)) hadamard_unitary
  | x w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : q1TransferShiftWidth n + w < q1TransferTensorWidth n := by
      simpa [finiteCodeLegal, q1TransferTensorOffsetCode] using hb
    have hWrev : w + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    simpa [finiteCodeMatrix, hw, hW, hWrev, q1TransferTensorOffsetCode, knownWireGateMap,
      q1TransferTensorSecondWires, reflectionGateMatrix, Nat.add_comm] using
        tt_second_gate n (.inl (⟨w,hw⟩,PauliX)) pauliX_unitary
  | t w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : q1TransferShiftWidth n + w < q1TransferTensorWidth n := by
      simpa [finiteCodeLegal, q1TransferTensorOffsetCode] using hb
    have hWrev : w + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    simpa [finiteCodeMatrix, hw, hW, hWrev, q1TransferTensorOffsetCode, knownWireGateMap,
      q1TransferTensorSecondWires, reflectionGateMatrix, Nat.add_comm] using
        tt_second_gate n (.inl (⟨w,hw⟩,tGate)) tGate_mem_unitary
  | tdg w =>
    have hw : w < q1TransferShiftWidth n := by simpa [finiteCodeLegal] using hg
    have hW : q1TransferShiftWidth n + w < q1TransferTensorWidth n := by
      simpa [finiteCodeLegal, q1TransferTensorOffsetCode] using hb
    have hWrev : w + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    simpa [finiteCodeMatrix, hw, hW, hWrev, q1TransferTensorOffsetCode, knownWireGateMap,
      q1TransferTensorSecondWires, reflectionGateMatrix, Nat.add_comm] using
        tt_second_gate n (.inl (⟨w,hw⟩,tGateAdj)) tGateAdj_mem_unitary
  | cx c t =>
    have hw : c < q1TransferShiftWidth n ∧ t < q1TransferShiftWidth n ∧ c ≠ t := by
      simpa [finiteCodeLegal] using hg
    have hW : q1TransferShiftWidth n + c < q1TransferTensorWidth n ∧
        q1TransferShiftWidth n + t < q1TransferTensorWidth n ∧
        q1TransferShiftWidth n + c ≠ q1TransferShiftWidth n + t := by
      simpa [finiteCodeLegal, q1TransferTensorOffsetCode] using hb
    have hc : (⟨c,hw.1⟩ : Fin (q1TransferShiftWidth n)) ≠ ⟨t,hw.2.1⟩ :=
      fun h => hw.2.2 (congrArg Fin.val h)
    have hcW : c + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    have htW : t + q1TransferShiftWidth n < q1TransferTensorWidth n := by omega
    simpa [finiteCodeMatrix, hw, hW, hcW, htW, q1TransferTensorOffsetCode, knownWireGateMap,
      q1TransferTensorSecondWires, reflectionGateMatrix, Nat.add_comm] using
        tt_second_gate n (.inr (⟨c,hw.1⟩,⟨t,hw.2.1⟩)) hc


private noncomputable def tt_first_step (n : ℕ) :
    Step (Reg (q1TransferShiftWidth n)) → Step (Reg (q1TransferTensorWidth n))
  | .gate M => .gate ((M ⊗ₖ (1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ)).submatrix
        (q1TransferTensorSplit n) (q1TransferTensorSplit n))
  | .query => .query

private noncomputable def tt_second_step (n : ℕ) :
    Step (Reg (q1TransferShiftWidth n)) → Step (Reg (q1TransferTensorWidth n))
  | .gate M => .gate (((1 : Matrix (Reg (q1TransferShiftWidth n))
      (Reg (q1TransferShiftWidth n)) ℂ) ⊗ₖ M).submatrix
        (q1TransferTensorSplit n) (q1TransferTensorSplit n))
  | .query => .query

private theorem tt_first_reflections (n : ℕ)
    (gs : List (ReflectionGate (q1TransferShiftWidth n))) (hgs : reflectionLegal gs) :
    reflectionCompile (gs.map (knownWireGateMap (q1TransferTensorFirstWires n))) =
      (reflectionCompile gs).map (tt_first_step n) := by
  simp only [reflectionCompile, List.map_map]
  apply List.map_congr_left
  intro g hg
  change Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (reflectionGateMatrix (knownWireGateMap (q1TransferTensorFirstWires n) g)) = _
  have h := tt_first_operator n [g] (by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact hgs k hg)
  have he : reflectionGateMatrix (knownWireGateMap (q1TransferTensorFirstWires n) g) =
      (reflectionGateMatrix g ⊗ₖ (1 : Matrix (Reg (q1TransferShiftWidth n))
        (Reg (q1TransferShiftWidth n)) ℂ)).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
    simpa only [List.map_cons, List.map_nil, reflectionProgramMatrix, Matrix.one_mul] using h
  exact congrArg Qatlib.Foundations.QueryWordCore.Circuit.Step.gate he

private theorem tt_second_reflections (n : ℕ)
    (gs : List (ReflectionGate (q1TransferShiftWidth n))) (hgs : reflectionLegal gs) :
    reflectionCompile (gs.map (knownWireGateMap (q1TransferTensorSecondWires n))) =
      (reflectionCompile gs).map (tt_second_step n) := by
  simp only [reflectionCompile, List.map_map]
  apply List.map_congr_left
  intro g hg
  change Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (reflectionGateMatrix (knownWireGateMap (q1TransferTensorSecondWires n) g)) = _
  have h := tt_second_operator n [g] (by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact hgs k hg)
  have he : reflectionGateMatrix (knownWireGateMap (q1TransferTensorSecondWires n) g) =
      ((1 : Matrix (Reg (q1TransferShiftWidth n)) (Reg (q1TransferShiftWidth n)) ℂ) ⊗ₖ
        reflectionGateMatrix g).submatrix
          (q1TransferTensorSplit n) (q1TransferTensorSplit n) := by
    simpa only [List.map_cons, List.map_nil, reflectionProgramMatrix, Matrix.one_mul] using h
  exact congrArg Qatlib.Foundations.QueryWordCore.Circuit.Step.gate he

private theorem tt_first_codes (n : ℕ) (cs : List FiniteGateCode)
    (hc : finiteWordLegal (q1TransferShiftWidth n) cs = true) :
    finiteCodeCircuit (q1TransferTensorWidth n) cs =
      (finiteCodeCircuit (q1TransferShiftWidth n) cs).map (tt_first_step n) := by
  simp only [finiteCodeCircuit, List.map_map]
  apply List.map_congr_left
  intro g hg
  have h := tt_code_first_matrix n g ((List.all_eq_true.mp hc) g hg)
  exact congrArg Qatlib.Foundations.QueryWordCore.Circuit.Step.gate h

private theorem tt_second_codes (n : ℕ) (cs : List FiniteGateCode)
    (hc : finiteWordLegal (q1TransferShiftWidth n) cs = true) :
    finiteCodeCircuit (q1TransferTensorWidth n)
      (cs.map (q1TransferTensorOffsetCode (q1TransferShiftWidth n))) =
      (finiteCodeCircuit (q1TransferShiftWidth n) cs).map (tt_second_step n) := by
  simp only [finiteCodeCircuit, List.map_map]
  apply List.map_congr_left
  intro g hg
  have h := tt_code_second_matrix n g ((List.all_eq_true.mp hc) g hg)
  exact congrArg Qatlib.Foundations.QueryWordCore.Circuit.Step.gate h

/-- Pure finite tags denote the same complete local instruction list and actual run. -/
theorem q1_transfer_tensor_codes :
  ∀ n : ℕ,
    finiteWordLegal (q1TransferTensorWidth n) (q1TransferTensorCodes n) = true ∧
    finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n) =
      reflectionCompile (q1TransferTensorSteps n) ∧
    (q1TransferTensorCodes n).length = (if n = 0 then 6 else 66*n+2) ∧
    QueryCount (finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n)) = 0 ∧
    GateCount (finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n)) =
      (q1TransferTensorCodes n).length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1TransferTensorWidth n)),
      finiteWordRun (q1TransferTensorWidth n) (q1TransferTensorCodes n) ψ =
        some (Run (1 : Matrix (Reg (q1TransferTensorWidth n))
          (Reg (q1TransferTensorWidth n)) ℂ)
          (reflectionCompile (q1TransferTensorSteps n)) ψ)) := by
  intro n
  have hc := q1_transfer_access_codes n
  have hg := (q1_transfer_access_resources n).1
  have hl : finiteWordLegal (q1TransferTensorWidth n) (q1TransferTensorCodes n) = true := by
    simp only [q1TransferTensorCodes, finiteWordLegal, List.all_append, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro g hmem
      exact tt_code_first_legal n g ((List.all_eq_true.mp hc.1) g hmem)
    · apply List.all_eq_true.mpr
      intro g hmem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      exact tt_code_second_legal n k ((List.all_eq_true.mp hc.1) k hk)
  have he : finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferTensorCodes n) =
      reflectionCompile (q1TransferTensorSteps n) := by
    rw [q1TransferTensorCodes, finiteCodeCircuit, List.map_append]
    change finiteCodeCircuit (q1TransferTensorWidth n) (q1TransferAccessCodes n) ++
      finiteCodeCircuit (q1TransferTensorWidth n)
        ((q1TransferAccessCodes n).map (q1TransferTensorOffsetCode (q1TransferShiftWidth n))) = _
    rw [tt_first_codes n _ hc.1, tt_second_codes n _ hc.1]
    simp only [hc.2.1]
    rw [q1TransferTensorSteps, reflectionCompile_append,
      tt_first_reflections n _ hg, tt_second_reflections n _ hg]
  have hlen : (q1TransferTensorCodes n).length = (if n = 0 then 6 else 66*n+2) := by
    rw [q1TransferTensorCodes, List.length_append, List.length_map, hc.2.2.1]
    split_ifs <;> omega
  have hcounts := finiteCodeCircuit_counts (q1TransferTensorWidth n) (q1TransferTensorCodes n)
  refine ⟨hl, he, hlen, hcounts.1, hcounts.2, ?_⟩
  intro ψ
  simp only [finiteWordRun, hl, ↓reduceIte, he]

end QuantumAlgorithmResearch.RitzQuantumAccess
