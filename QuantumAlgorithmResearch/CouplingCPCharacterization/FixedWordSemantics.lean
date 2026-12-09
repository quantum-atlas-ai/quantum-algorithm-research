import QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWordCore
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownQubitEuler
import Qatlib.Concepts.ReferenceError.RefTraceError.FiniteReferenceTraceError
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Actual finite-word semantics and the paid controlled-adjoint gadget

All statements use the literal fixed H/T syntax and the rejecting finite-code
interpreter. The controlled identity is an equality of full matrices, including
both control cross blocks; no controlled unknown gate is assumed as a primitive.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Matrix
open scoped BigOperators

/-- An accumulated prefix factors to the right of a head-first word. -/
theorem wordMatrix_fold_acc (word : List Bool) (A : Matrix Bool Bool ℂ) :
    word.foldl (fun M letter => letterMatrix letter * M) A = wordMatrix word * A := by
  induction word generalizing A with
  | nil => simp [wordMatrix]
  | cons letter word ih =>
    simp only [List.foldl_cons]
    rw [ih]
    change _ =
      (word.foldl (fun M b => letterMatrix b * M) (letterMatrix letter * 1)) * A
    rw [ih, Matrix.mul_one, Matrix.mul_assoc]

/-- The first executed letter is the rightmost matrix factor. -/
theorem wordMatrix_cons (letter : Bool) (word : List Bool) :
    wordMatrix (letter :: word) = wordMatrix word * letterMatrix letter := by
  unfold wordMatrix
  rw [List.foldl_cons, Matrix.mul_one, wordMatrix_fold_acc]
  rfl

/-- Every actual H/T word is unitary. -/
theorem wordMatrix_unitary (word : List Bool) :
    wordMatrix word ∈ Matrix.unitaryGroup Bool ℂ := by
  induction word with
  | nil => exact Submonoid.one_mem _
  | cons letter word ih =>
    rw [wordMatrix_cons]
    apply (Matrix.unitaryGroup Bool ℂ).mul_mem ih
    cases letter
    · exact hadamard_unitary
    · exact tGate_mem_unitary

/-- Concatenation reverses the two factors in head-first matrix semantics. -/
theorem finiteWordMatrix_append (n : ℕ) (gs hs : List FiniteGateCode) :
    finiteCodeWordMatrix n (gs ++ hs) =
      finiteCodeWordMatrix n hs * finiteCodeWordMatrix n gs := by
  unfold finiteCodeWordMatrix
  rw [List.foldl_append, finite_phase_fold_acc]
  rfl

/-- The syntactic paid inverse denotes the exact adjoint of the actual word. -/
theorem finiteWordMatrix_adjoint (n : ℕ) (gs : List FiniteGateCode)
    (hg : finiteWordLegal n gs = true) :
    finiteCodeWordMatrix n (finiteWordAdjoint gs) =
      (finiteCodeWordMatrix n gs).conjTranspose := by
  induction gs with
  | nil => simp [finiteWordAdjoint, finiteCodeWordMatrix]
  | cons g gs ih =>
    have hh : finiteCodeLegal n g = true ∧ finiteWordLegal n gs = true := by
      simpa only [finiteWordLegal, List.all_cons, Bool.and_eq_true] using hg
    have he := (finiteCodeAdjoint_spec n g hh.1).2
    simp only [finiteWordAdjoint, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, finiteWordMatrix_append, finite_phase_word_cons,
      Matrix.conjTranspose_mul]
    rw [show finiteCodeWordMatrix n [] = 1 by rfl, Matrix.one_mul, he]
    exact congrArg (fun M => (finiteCodeMatrix n g).conjTranspose * M) (ih hh.2)

/-- Mapping H/T letters to any in-range wire is accepted by the actual interpreter. -/
theorem mapped_word_legal (n : ℕ) (wire : Fin n) (word : List Bool) :
    finiteWordLegal n (word.map (code wire.val)) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨letter, _, rfl⟩ := List.mem_map.mp hg
  cases letter <;> simp [code, finiteCodeLegal, wire.isLt]

/-- One literal letter has the same wire-lifted mathematical matrix. -/
theorem code_matrix (n : ℕ) (wire : Fin n) (letter : Bool) :
    finiteCodeMatrix n (code wire.val letter) = wireGate n wire (letterMatrix letter) := by
  cases letter <;> simp [code, letterMatrix, finiteCodeMatrix, wire.isLt]

/-- Actual fixed-code word semantics, valid on every wire and every input amplitude. -/
theorem mapped_word_matrix (n : ℕ) (wire : Fin n) (word : List Bool) :
    finiteCodeWordMatrix n (word.map (code wire.val)) = wireGate n wire (wordMatrix word) := by
  induction word with
  | nil => simp [finiteCodeWordMatrix, wordMatrix, wireGate_one]
  | cons letter word ih =>
    rw [List.map_cons, finite_phase_word_cons, ih, code_matrix, wordMatrix_cons, wireGate_mul]

private def regPairEquiv : Reg 2 ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := funext fun k => by fin_cases k <;> rfl
  right_inv p := by cases p; rfl

private theorem sum_reg_pair (F : Reg 2 → ℂ) :
    (∑ x : Reg 2, F x) =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [← Equiv.sum_comp regPairEquiv.symm F, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (F ![true, true] + F ![true, false]) +
    (F ![false, true] + F ![false, false]) = _
  ring

/-- Two explicit blocks on the physical control wire. -/
private noncomputable def blockPair (A B : Matrix Bool Bool ℂ) :
    Matrix (Reg 2) (Reg 2) ℂ := fun x y =>
  if x 0 = y 0 then (if x 0 then B else A) (x 1) (y 1) else 0

private theorem blockPair_mul (A B C D : Matrix Bool Bool ℂ) :
    blockPair A B * blockPair C D = blockPair (A * C) (B * D) := by
  ext x y
  rw [Matrix.mul_apply, sum_reg_pair]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [blockPair, hx, hy, Matrix.mul_apply] <;> ring

private theorem wireGate_target_block (A : Matrix Bool Bool ℂ) :
    wireGate 2 1 A = blockPair A A := by
  ext x y
  have hs : (∀ k : Fin 2, k ≠ 1 → x k = y k) ↔ x 0 = y 0 := by
    constructor
    · intro h
      exact h 0 (by decide)
    · intro h k hk
      fin_cases k
      · exact h
      · exact False.elim (hk rfl)
  simp only [wireGate_apply, hs, blockPair, ite_self]

private theorem cnot_control_block :
    cnotGate 2 0 1 = blockPair 1 PauliX := by
  ext x y
  have he : x = Function.update y 1 (y 1 ^^ y 0) ↔
      x 0 = y 0 ∧ x 1 = (y 1 ^^ y 0) := by
    constructor
    · intro h
      constructor
      · simpa using congrArg (fun z : Reg 2 => z 0) h
      · simpa using congrArg (fun z : Reg 2 => z 1) h
    · intro h
      funext k
      fin_cases k
      · simpa using h.1
      · simpa using h.2
  simp only [cnotGate, permMatrix, Matrix.of_apply, he]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [blockPair, hx, hy, PauliX, permMatrix, Matrix.one_apply]

private theorem controlledMatrix_block (A : Matrix Bool Bool ℂ) :
    controlledMatrix A = blockPair 1 A := by
  ext x y
  cases hx : x 0 <;> simp [controlledMatrix, blockPair, hx, Matrix.one_apply]

/-- The two-CNOT identity is an equality of complete matrices, not just states. -/
theorem controlled_adjoint_gadget (W : Matrix Bool Bool ℂ)
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) :
    wireGate 2 1 W * cnotGate 2 0 1 *
        (wireGate 2 1 W).conjTranspose * cnotGate 2 0 1 =
      controlledMatrix (W * PauliX * W.conjTranspose * PauliX) := by
  have hWW : W * W.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  rw [wireGate_conjTranspose, wireGate_target_block, wireGate_target_block,
    cnot_control_block, blockPair_mul, blockPair_mul, blockPair_mul]
  simp only [Matrix.mul_one, hWW]
  exact (controlledMatrix_block _).symm

/-- The physical finite-code gadget is legal with both adjoint execution and CNOTs paid. -/
theorem controlled_word_legal (word : List Bool) :
    finiteWordLegal 2 (controlledWord word) = true := by
  have hw := mapped_word_legal 2 (1 : Fin 2) word
  have ha := (finite_gate_word_paid_adjoint_semantics 2 (word.map (code 1))
    (0 : Qatlib.Foundations.PureStateMath.QState (Reg 2)) hw).1
  simpa [controlledWord, finiteWordLegal, finiteCodeLegal] using And.intro ha hw

/-- The exact elementary-gate ledger includes one forward and one inverse word. -/
theorem controlled_word_length (word : List Bool) :
    (controlledWord word).length = 2 * word.length + 2 := by
  simp [controlledWord, finiteWordAdjoint]
  omega

/-- Exact full-matrix semantics for the actual finite alphabet. -/
theorem controlled_word_matrix (word : List Bool) :
    finiteCodeWordMatrix 2 (controlledWord word) =
      controlledMatrix (wordMatrix word * PauliX * (wordMatrix word).conjTranspose * PauliX) := by
  have hw : finiteWordLegal 2 (word.map (code 1)) = true :=
    mapped_word_legal 2 (1 : Fin 2) word
  have hm : finiteCodeWordMatrix 2 (word.map (code 1)) = wireGate 2 1 (wordMatrix word) :=
    mapped_word_matrix 2 (1 : Fin 2) word
  have hc : finiteCodeWordMatrix 2 [.cx 0 1] = cnotGate 2 0 1 := by
    norm_num [finiteCodeWordMatrix, finiteCodeMatrix]
  rw [controlledWord, finiteWordMatrix_append, finiteWordMatrix_append,
    finiteWordMatrix_append, finiteWordMatrix_adjoint 2 _ hw, hc, hm]
  simpa only [Matrix.mul_assoc] using controlled_adjoint_gadget (wordMatrix word)
    (wordMatrix_unitary word)

/-- The complete frozen semantics endpoint, without importing research contracts. -/
theorem semantics_endpoint :
    (∀ word : List Bool,
      finiteWordLegal 1 (word.map (code 0)) = true ∧
      finiteCodeWordMatrix 1 (word.map (code 0)) = wireGate 1 0 (wordMatrix word)) ∧
    (∀ word : List Bool,
      finiteWordLegal 2 (controlledWord word) = true ∧
      (controlledWord word).length = 2 * word.length + 2 ∧
      finiteCodeWordMatrix 2 (controlledWord word) =
        controlledMatrix
          (wordMatrix word * PauliX * (wordMatrix word).conjTranspose * PauliX)) := by
  constructor
  · intro word
    exact ⟨mapped_word_legal 1 0 word, mapped_word_matrix 1 0 word⟩
  · intro word
    exact ⟨controlled_word_legal word, controlled_word_length word, controlled_word_matrix word⟩

/-! ## Phase-safe approximation of the same actual gadget -/

open scoped Matrix.Norms.L2Operator

/-- A comparison expression for the already compiled gadget, not a gate primitive. -/
noncomputable def gadgetMatrix (W : Matrix Bool Bool ℂ) : Matrix (Reg 2) (Reg 2) ℂ :=
  wireGate 2 1 W * cnotGate 2 0 1 * (wireGate 2 1 W).conjTranspose * cnotGate 2 0 1

/-- The comparison expression is the literal finite-code word matrix. -/
theorem controlled_word_gadgetMatrix (word : List Bool) :
    finiteCodeWordMatrix 2 (controlledWord word) = gadgetMatrix (wordMatrix word) :=
  (controlled_word_matrix word).trans
    (controlled_adjoint_gadget (wordMatrix word) (wordMatrix_unitary word)).symm

private theorem wireGate_smul (z : ℂ) (W : Matrix Bool Bool ℂ) :
    wireGate 2 1 (z • W) = z • wireGate 2 1 W := by
  ext x y
  simp only [wireGate_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A common scalar phase cancels exactly, on the whole coherent matrix. -/
theorem gadgetMatrix_phase_cancel (W : Matrix Bool Bool ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    gadgetMatrix (z • W) = gadgetMatrix W := by
  have hnorm : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hzz : z * star z = 1 := by
    rw [mul_comm]
    calc star z * z = (Complex.normSq z : ℂ) :=
          (Complex.normSq_eq_conj_mul_self (z := z)).symm
      _ = 1 := by rw [hnorm]; simp
  unfold gadgetMatrix
  rw [wireGate_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    smul_mul_smul, Matrix.smul_mul, hzz, one_smul]

/-- The library Euler convention has the opposite sign from textbook `Ry`. -/
theorem trineTarget_eq_rotation :
    trineTarget = qubitEulerRotation (-(2 * Real.pi / 3)) := by
  have ha : -(2 * Real.pi / 3) / 2 = -(Real.pi / 3) := by ring
  ext i j
  cases i <;> cases j <;>
    simp [trineTarget, qubitEulerRotation_apply, ha, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

/-- The algebraic trine target is an exact unitary, without numerical assumptions. -/
theorem trineTarget_unitary : trineTarget ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [trineTarget_eq_rotation]
  exact qubitEulerRotation_unitary _

/-- Squaring the textbook half-angle target doubles its angle. -/
theorem trineTarget_squared :
    trineTarget * trineTarget = qubitEulerRotation (-(4 * Real.pi / 3)) := by
  rw [trineTarget_eq_rotation, qubitEulerRotation_mul]
  congr 1
  ring

/-- At the exact target the finite-word gadget's comparison map is controlled Ry(4π/3). -/
theorem gadgetMatrix_trineTarget :
    gadgetMatrix trineTarget = controlledMatrix (trineTarget * trineTarget) := by
  have hx : PauliX * trineTarget.conjTranspose * PauliX = trineTarget := by
    rw [trineTarget_eq_rotation, qubitEulerRotation_conjTranspose,
      pauliX_mul_qubitEulerRotation, neg_neg]
  rw [gadgetMatrix, controlled_adjoint_gadget trineTarget trineTarget_unitary]
  congr 1
  rw [Matrix.mul_assoc trineTarget PauliX trineTarget.conjTranspose,
    Matrix.mul_assoc trineTarget (PauliX * trineTarget.conjTranspose) PauliX, hx]

private theorem wireGate_target_tensor (W : Matrix Bool Bool ℂ) :
    wireGate 2 1 W =
      relabelGate regPairEquiv.symm (TensorGate (1 : Matrix Bool Bool ℂ) W) := by
  rw [wireGate_target_block]
  ext x y
  by_cases h : x 0 = y 0 <;>
    simp [blockPair, relabelGate, regPairEquiv, TensorGate, h]

/-- Lifting the approximated word onto its actual target wire preserves L2 error. -/
theorem wireGate_target_error (U V : Matrix Bool Bool ℂ) :
    ‖wireGate 2 1 U - wireGate 2 1 V‖ = ‖U - V‖ := by
  rw [wireGate_target_tensor, wireGate_target_tensor, l2_norm_relabelGate_sub]
  exact (l2_tensor_ancilla_error (J := Bool) U V).2

/-- Every comparison gadget is unitary when its word matrix is unitary. -/
theorem gadgetMatrix_unitary (W : Matrix Bool Bool ℂ)
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) :
    gadgetMatrix W ∈ Matrix.unitaryGroup (Reg 2) ℂ := by
  have hu := wireGate_unitary 2 1 W hW
  have hc := cnotGate_unitary 2 0 1 (by decide)
  have ha : (wireGate 2 1 W).conjTranspose ∈ Matrix.unitaryGroup (Reg 2) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hu
  exact mul_mem_unitaryGroup (mul_mem_unitaryGroup (mul_mem_unitaryGroup hu hc) ha) hc

/-- The two appearances of the word and its exact adjoint cost exactly two errors. -/
theorem gadgetMatrix_error (U V : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖gadgetMatrix U - gadgetMatrix V‖ ≤ 2 * ‖U - V‖ := by
  let A := wireGate 2 1 U
  let B := wireGate 2 1 V
  let C := cnotGate 2 0 1
  have hA : ‖A‖ ≤ 1 := l2_norm_unitary_le_one (wireGate_unitary 2 1 U hU)
  have hB : ‖B‖ ≤ 1 := l2_norm_unitary_le_one (wireGate_unitary 2 1 V hV)
  have hC : ‖C‖ ≤ 1 := l2_norm_unitary_le_one (cnotGate_unitary 2 0 1 (by decide))
  have hAH : ‖A.conjTranspose‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hA
  have hBH : ‖B.conjTranspose‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB
  have hp : ∀ p ∈ ([(A, B), (C, C), (A.conjTranspose, B.conjTranspose), (C, C)]),
      ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hA, hB⟩
    · exact ⟨hC, hC⟩
    · exact ⟨hAH, hBH⟩
    · exact ⟨hC, hC⟩
  have he := l2_norm_list_prod_sub_prod_le _ hp
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    List.sum_cons, List.sum_nil, sub_self, norm_zero, add_zero, zero_add] at he
  rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at he
  change ‖A * C * A.conjTranspose * C - B * C * B.conjTranspose * C‖ ≤ _
  calc
    _ ≤ ‖A - B‖ + ‖A - B‖ := by simpa only [Matrix.mul_assoc] using he
    _ = 2 * ‖U - V‖ := by rw [show ‖A - B‖ = ‖U - V‖ from wireGate_target_error U V]; ring

/-- Phase-tolerant one-qubit accuracy becomes phase-sensitive controlled accuracy. -/
theorem controlled_word_error (word : List Bool) (z : ℂ) (δ : ℝ)
    (hz : ‖z‖ = 1) (herr : ‖wordMatrix word - z • trineTarget‖ ≤ δ) :
    ‖finiteCodeWordMatrix 2 (controlledWord word) -
      controlledMatrix (trineTarget * trineTarget)‖ ≤ 2 * δ := by
  rw [controlled_word_gadgetMatrix, ← gadgetMatrix_trineTarget,
    ← gadgetMatrix_phase_cancel trineTarget z hz]
  exact (gadgetMatrix_error _ _ (wordMatrix_unitary word)
    (smul_mem_unitaryGroup hz trineTarget_unitary)).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))

/-- All raw matrix inputs and all finite references obey the half trace-norm bound.
The matrices are only reindexed to `Fin 4`; no extra physical gate is inserted. -/
theorem controlled_word_reference_error (word : List Bool) (z : ℂ) (δ : ℝ)
    (hz : ‖z‖ = 1) (herr : ‖wordMatrix word - z • trineTarget‖ ≤ δ)
    (r : ℕ) (X : Matrix (Fin 4 × Fin r) (Fin 4 × Fin r) ℂ) :
    let U : Operator 4 := relabelGate (bitVecEquiv 2)
      (finiteCodeWordMatrix 2 (controlledWord word))
    let V : Operator 4 := relabelGate (bitVecEquiv 2)
      (controlledMatrix (trineTarget * trineTarget))
    Matrix.traceNorm
      (TensorGate U (1 : Operator r) * X * (TensorGate U (1 : Operator r)).conjTranspose -
       TensorGate V (1 : Operator r) * X * (TensorGate V (1 : Operator r)).conjTranspose) / 2 ≤
      2 * δ * Matrix.traceNorm X := by
  dsimp only
  let U : Operator 4 := relabelGate (bitVecEquiv 2)
    (finiteCodeWordMatrix 2 (controlledWord word))
  let V : Operator 4 := relabelGate (bitVecEquiv 2)
    (controlledMatrix (trineTarget * trineTarget))
  have hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply (relabelGate_mem_unitaryGroup (bitVecEquiv 2) _).2
    exact (finite_code_word_determinant_invariant 2 _ (controlled_word_legal word)).1
  have hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply (relabelGate_mem_unitaryGroup (bitVecEquiv 2) _).2
    rw [← gadgetMatrix_trineTarget]
    exact gadgetMatrix_unitary trineTarget trineTarget_unitary
  have he : ‖U - V‖ ≤ 2 * δ := by
    change ‖relabelGate (bitVecEquiv 2) _ - relabelGate (bitVecEquiv 2) _‖ ≤ _
    rw [l2_norm_relabelGate_sub]
    exact controlled_word_error word z δ hz herr
  have hraw := finite_reference_conjugation_error U V r X hU hV
  calc
    _ ≤ (2 * ‖U - V‖ * Matrix.traceNorm X) / 2 :=
      div_le_div_of_nonneg_right hraw (by norm_num)
    _ = ‖U - V‖ * Matrix.traceNorm X := by ring
    _ ≤ (2 * δ) * Matrix.traceNorm X :=
      mul_le_mul_of_nonneg_right he (Matrix.traceNorm_nonneg X)
    _ = _ := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
