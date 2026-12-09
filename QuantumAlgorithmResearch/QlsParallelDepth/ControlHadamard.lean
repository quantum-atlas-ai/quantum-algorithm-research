module

public import QuantumAlgorithmResearch.QlsParallelDepth.FixedGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

Conjugating a CNOT by the fixed one-wire Clifford and phase word
makes the target action Hadamard on the true-control fibre.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ControlHadamard

open FixedGates

/-- One-qubit change of basis taking the X axis into the Hadamard axis. -/
def align {n : ℕ} (t : Fin n) : List (Gate n) :=
  [.tInv t, .tInv t, .h t, .tInv t, .h t, .t t, .t t]

/-- The inverse basis change, one CNOT, and the forward basis change. -/
def word {n : ℕ} (c t : Fin n) : List (Gate n) :=
  adjoint (align t) ++ [.cx c t] ++ align t

/-- The compiled control uses fifteen one- or two-qubit gates. -/
theorem word_length {n : ℕ} (c t : Fin n) : (word c t).length = 15 := rfl

private noncomputable def rotate : Matrix Bool Bool ℂ :=
  tGate * (tGate * (Hadamard * (tGateAdj * (Hadamard * (tGateAdj * tGateAdj)))))

private theorem align_matrix {n : ℕ} (t : Fin n) :
    reflectionProgramMatrix ((align t).map denote) = wireGate n t rotate := by
  simp only [align, List.map_cons, List.map_nil, denote, reflectionProgramMatrix,
    reflectionGateMatrix, one_mul, Matrix.mul_assoc, wireGate_mul, rotate]

private theorem align_legal {n : ℕ} (t : Fin n) :
    reflectionLegal ((align t).map denote) := by
  simp [align, denote, reflectionLegal, reflectionGateLegal, tGate_mem_unitary,
    tGateAdj_mem_unitary, hadamard_unitary]

/-- The literal controlled word is legal and uses no oracle. -/
theorem resources {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    reflectionLegal ((word c t).map denote) ∧
      GateCount (reflectionCompile ((word c t).map denote)) = 15 ∧
      QueryCount (reflectionCompile ((word c t).map denote)) = 0 := by
  refine ⟨?_, by rw [gateCount_reflectionCompile, List.length_map, word_length],
    queryCount_reflectionCompile _⟩
  simp only [word, List.map_append, adjoint_denote, reflectionLegal_append]
  exact ⟨⟨reflectionAdjoint_legal _ (align_legal _),
    by simp [denote, reflectionLegal, reflectionGateLegal, hct]⟩, align_legal _⟩

private theorem phase_eq (neg : Bool) :
    Complex.exp (((if neg then -(Real.pi / 4) else Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 + if neg then -Complex.I else Complex.I) := by
  have hs : ((Real.sqrt 2 : ℝ)⁻¹) = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith
  cases neg <;> apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, ← Complex.ofReal_inv, Real.cos_pi_div_four, Real.sin_pi_div_four, hs]

private theorem rotate_axis : rotate * PauliX * rotateᴴ = Hadamard := by
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hs : s ^ 2 = 2⁻¹ := by
    unfold s
    rw [inv_pow, sqrt2_sq]
  have hsstar : star s = s := by unfold s; simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hT : Complex.exp ((Real.pi / 4 : ℝ) * (Complex.I : ℂ)) = s * (1 + Complex.I) :=
    phase_eq false
  have hT' : Complex.exp ((-(Real.pi / 4) : ℝ) * (Complex.I : ℂ)) = s * (1 - Complex.I) := by
    simpa only [sub_eq_add_neg, Bool.true_eq, ite_true] using phase_eq true
  have hp (k : ℕ) : s ^ (2 * k + 1) * (2 : ℂ) ^ k = s := by
    rw [pow_succ, pow_mul, hs, mul_comm ((2 : ℂ)⁻¹ ^ k), mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, mul_one]
  have hp7 : s ^ 7 * 8 = s := by simpa only [show (2 : ℂ) ^ 3 = 8 by norm_num] using hp 3
  have hp9 : s ^ 9 * 16 = s := by simpa only [show (2 : ℂ) ^ 4 = 16 by norm_num] using hp 4
  have hp11 : s ^ 11 * 32 = s := by simpa only [show (2 : ℂ) ^ 5 = 32 by norm_num] using hp 5
  ext i j
  cases i <;> cases j <;>
    simp only [rotate, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      tGate, tGateAdj, Rz, Matrix.diagonal_apply, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false, Hadamard, Matrix.of_apply, Bool.and_false, Bool.and_true,
      PauliX, permMatrix, Bool.not_false, Bool.not_true, mul_one, one_mul, mul_zero, zero_mul,
      add_zero, zero_add, hT, hT', ← show s = (Real.sqrt 2 : ℂ)⁻¹ from rfl,
      star_add, star_sub, star_mul, star_neg, star_one, hsstar, hI] <;>
    ring_nf <;> simp [Complex.I_sq, hp7, hp9] <;> ring_nf
  linear_combination -hp11

/-- A legal controlled word preserves the false-control fibre and
acts by the physical one-wire Hadamard on the true-control fibre. -/
theorem run_word {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Reg n) :
    run (word c t) (Ket x) =
      ApplyGate (wireGate n t (if x c then Hadamard else 1)) (Ket x) := by
  let z := rotate
  have hA : reflectionProgramMatrix ((adjoint (align t)).map denote) = wireGate n t zᴴ := by
    rw [adjoint_denote, reflectionAdjoint_matrix _ (align_legal _), align_matrix, wireGate_conjTranspose]
  have hZ : reflectionProgramMatrix ((align t).map denote) = wireGate n t z := align_matrix t
  have hI : z * zᴴ = 1 := by
    have hU := reflectionProgramMatrix_unitary ((align (0 : Fin 1)).map denote) (align_legal _)
    rw [align_matrix, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, wireGate_conjTranspose,
      wireGate_mul, ← wireGate_one 1 (0 : Fin 1)] at hU
    ext i j
    have he := congrFun (congrFun hU (fun _ => i)) (fun _ => j)
    simpa [wireGate_apply] using he
  have hC (b : Bool) :
      ApplyGate (cnotGate n c t) (Ket (Function.update x t b)) =
        ApplyGate (wireGate n t (if x c then PauliX else 1)) (Ket (Function.update x t b)) := by
    rw [applyGate_cnotGate_ket _ _ _ hct, Function.update_of_ne hct, Function.update_self]
    cases x c
    · simp [wireGate_one, applyGate_one, Function.update_idem]
    · rw [applyGate_wireGate_ket]
      cases b <;> simp [PauliX, permMatrix, Function.update_idem]
  unfold word
  rw [FixedGates.run_append, FixedGates.run_append]
  unfold run
  simp only [run_reflectionCompile, hZ, hA, List.map_cons, List.map_nil, denote,
    reflectionProgramMatrix, reflectionGateMatrix, one_mul]
  change ApplyGate (wireGate n t z) (ApplyGate (cnotGate n c t) (ApplyGate (wireGate n t zᴴ) (Ket x))) = _
  have hc : ApplyGate (cnotGate n c t) (ApplyGate (wireGate n t zᴴ) (Ket x)) =
      ApplyGate (wireGate n t (if x c then PauliX else 1)) (ApplyGate (wireGate n t zᴴ) (Ket x)) := by
    rw [applyGate_wireGate_ket, reflectionApplyGate_add, reflectionApplyGate_add]
    simp only [reflectionApplyGate_smul, hC]
  rw [hc, ← applyGate_mul, ← applyGate_mul, wireGate_mul, wireGate_mul]
  cases x c
  · simp [hI]
  · simp only [ite_true]
    rw [show z * PauliX * zᴴ = Hadamard from rotate_axis]

end QuantumAlgorithmResearch.QlsParallelDepth.ControlHadamard
