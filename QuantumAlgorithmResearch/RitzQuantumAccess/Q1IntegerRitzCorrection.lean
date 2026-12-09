import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzCorrectionData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLift
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreenData
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer 4x4 joint Ritz correction block and all-frequency pipeline

Using the executed 4x3 integer lift `(K, L)` and 3x3 finite signed Schur inverse
`W`, this module proves the exact integer quotient formula, entrywise and 4x4
`L2Operator` rounding error bounds (`≤ 1 / 2^b` and `≤ 4 / 2^b`), word-length
and scan-fee bounds (`≤ 1048576 * (b + d + L_K + L_W + 8)^2`), the explicit
zero-mode detail Green scan `q1IntegerZeroGreenScan`, and the unified non-zero
frequency pipeline certificate `q1AngleRitzCorrectionScan`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem dot3_scan_value (u v : Fin 3 → ℤ) :
    (q1IntegerDot3Scan u v).value = ∑ m : Fin 3, u m * v m := by
  simp only [q1IntegerDot3Scan, gaussianScanIntAdd, gaussian_scan_int_mul_value,
    Fin.sum_univ_three, add_assoc]

private theorem scaled_div_scan_value (scale num : ℤ) (denAbs : ℕ) :
    (q1IntegerScaledDivScan scale num denAbs).value = (scale * num) / (denAbs : ℤ) := by
  simp only [q1IntegerScaledDivScan, gaussian_scan_int_mul_value, gaussian_scan_int_div_value]

theorem q1_integer_ritz_correction_value (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ) (d b : ℕ) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    C.denominator = (2 : ℤ) ^ d * (K * K) ∧
      ∀ i j, C.entries i j =
        ((2 : ℤ) ^ b * (L * W * L.transpose) i j) / (C.denominator.natAbs : ℤ) := by
  refine ⟨?_, ?_⟩
  · simp only [q1IntegerRitzCorrectionScan, gaussianScanNatCast,
      gaussian_scan_pow2_value, gaussian_scan_int_mul_value, Nat.cast_pow, Nat.cast_ofNat]
  · intro i j
    simp only [q1IntegerRitzCorrectionScan, scaled_div_scan_value, dot3_scan_value,
      gaussianScanNatCast, gaussian_scan_pow2_value, gaussian_scan_int_mul_value,
      Nat.cast_pow, Nat.cast_ofNat, Matrix.mul_apply, Matrix.transpose_apply]

private theorem q1_matrix_norm_le_general {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : n → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

private theorem fin2x2_l2_norm_le_of_entry (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 4 * ε := by
  refine q1_matrix_norm_le_general A (4 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) (0, 0)‖ ^ 2 + ‖(A *ᵥ v) (0, 1)‖ ^ 2 +
        ‖(A *ᵥ v) (1, 0)‖ ^ 2 + ‖(A *ᵥ v) (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hrow (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ≤ ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) := by
    have heq : (A *ᵥ v) i =
        A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) +
          A i (1, 0) * v (1, 0) + A i (1, 1) * v (1, 1) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    rw [heq]
    have h1 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1) + A i (1, 0) * v (1, 0))
      (A i (1, 1) * v (1, 1))
    have h2 := norm_add_le (A i (0, 0) * v (0, 0) + A i (0, 1) * v (0, 1))
      (A i (1, 0) * v (1, 0))
    have h3 := norm_add_le (A i (0, 0) * v (0, 0)) (A i (0, 1) * v (0, 1))
    rw [norm_mul] at h1 h2 h3
    rw [norm_mul] at h3
    have m00 := mul_le_mul_of_nonneg_right (hA i (0, 0)) (norm_nonneg (v (0, 0)))
    have m01 := mul_le_mul_of_nonneg_right (hA i (0, 1)) (norm_nonneg (v (0, 1)))
    have m10 := mul_le_mul_of_nonneg_right (hA i (1, 0)) (norm_nonneg (v (1, 0)))
    have m11 := mul_le_mul_of_nonneg_right (hA i (1, 1)) (norm_nonneg (v (1, 1)))
    linarith
  have hrow_sq (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ^ 2 ≤ 4 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤
        (ε * (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖)) ^ 2 := by nlinarith
    have hcs : (‖v (0, 0)‖ + ‖v (0, 1)‖ + ‖v (1, 0)‖ + ‖v (1, 1)‖) ^ 2 ≤
        4 * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v (0, 0)‖ - ‖v (0, 1)‖), sq_nonneg (‖v (0, 0)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 0)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (0, 1)‖ - ‖v (1, 0)‖),
        sq_nonneg (‖v (0, 1)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (1, 0)‖ - ‖v (1, 1)‖)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (4 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h00 := hrow_sq (0, 0)
    have h01 := hrow_sq (0, 1)
    have h10 := hrow_sq (1, 0)
    have h11 := hrow_sq (1, 1)
    nlinarith [hAv_sq, h00, h01, h10, h11]
  have hnonneg : 0 ≤ 4 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]

private theorem fin2x2_entry_norm_le_l2 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i j : Fin 2 × Fin 2) :
    ‖A i j‖ ≤ ‖A‖ := by
  let ej : Fin 2 × Fin 2 → ℂ := fun k => if k = j then 1 else 0
  have hej_norm : ‖WithLp.toLp 2 ej‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ej : EuclideanSpace ℂ (Fin 2 × Fin 2))]
    change ∑ k : Fin 2 × Fin 2, ‖ej k‖ ^ 2 = 1
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hAej_eq : (A *ᵥ ej) i = A i j := by
    simp [Matrix.mulVec, dotProduct, ej]
  have hAej_le : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ ej)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ ej) : EuclideanSpace ℂ (Fin 2 × Fin 2)), ← hAej_eq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖(A *ᵥ ej) k‖) (Finset.mem_univ i)
  have hop : ‖WithLp.toLp 2 (A *ᵥ ej)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 ej‖ := by
    have h := ContinuousLinearMap.le_opNorm
      ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) (WithLp.toLp 2 ej)
    change ‖WithLp.toLp 2 (A *ᵥ ej)‖ ≤
      ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖ * ‖WithLp.toLp 2 ej‖ at h
    simpa only [Matrix.l2_opNorm_def] using h
  have hop_sq : ‖WithLp.toLp 2 (A *ᵥ ej)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have h1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ ej)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖A‖ * ‖WithLp.toLp 2 ej‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hej_norm]
  nlinarith [norm_nonneg (A i j), norm_nonneg A, hAej_le, hop_sq]

private theorem unreduced_pos_div_error (num den : ℤ) (b : ℕ) (hden : 0 < den) :
    let q := ((2 : ℤ) ^ b * num) / (den.natAbs : ℤ)
    |(q : ℝ) / (2 : ℝ) ^ b - (num : ℝ) / (den : ℝ)| ≤ 1 / (2 : ℝ) ^ b := by
  intro q
  have hq : q = gaussianRationalRound b ((num : ℚ) / (den.natAbs : ℕ)) := by
    dsimp [q]
    exact gaussian_unreduced_round_eq num den.natAbs b
  have hnat_z : ((den.natAbs : ℕ) : ℤ) = den := Int.natAbs_of_nonneg hden.le
  have hnat : ((den.natAbs : ℕ) : ℝ) = (den : ℝ) := by
    have h1 : (((den.natAbs : ℕ) : ℤ) : ℝ) = (den : ℝ) := congr_arg Int.cast hnat_z
    simpa using h1
  have herr := gaussian_rational_round_error b ((num : ℚ) / (den.natAbs : ℕ))
  rw [← hq] at herr
  have hcast : (((num : ℚ) / (den.natAbs : ℕ) : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by
    push_cast
    rw [hnat]
  rw [hcast] at herr
  exact herr

private theorem joint_block_entry_eq (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (J : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ) (d : ℕ) (hK : 0 < K)
    (hJ : (1 / (K : ℂ)) • (fun i m => (L i m : ℂ)) = J)
    (i j : Fin 2 × Fin 2) :
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun m n => (((W m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    let den : ℤ := (2 : ℤ) ^ d * (K * K)
    (J * S_inv * Jᴴ) i j =
      ((((L * W * L.transpose) i j : ℝ) / (den : ℝ) : ℝ) : ℂ) := by
  intro S_inv den
  have hJ_entry (r : Fin 2 × Fin 2) (m : Fin 3) :
      J r m = (((L r m : ℝ) / (K : ℝ) : ℝ) : ℂ) := by
    have h := congr_arg (fun X : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ => X r m) hJ.symm
    dsimp at h
    rw [h]
    push_cast
    ring
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hDc : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, hJ_entry, S_inv, den, Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp [hKc, hDc]

theorem q1_integer_ritz_correction_error (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (J : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ) (d b : ℕ) (hK : 0 < K)
    (hJ : (1 / (K : ℂ)) • (fun i m => (L i m : ℂ)) = J) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun m n => (((W m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i j => (((C.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ i j, ‖D_out i j - (J * S_inv * Jᴴ) i j‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b := by
  let C := q1IntegerRitzCorrectionScan K L W d b
  let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun m n => (((W m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
  let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun i j => (((C.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
  obtain ⟨hden_eq, hentries⟩ := q1_integer_ritz_correction_value K L W d b
  have hden_pos : 0 < C.denominator := by
    rw [hden_eq]
    exact mul_pos (by positivity) (mul_pos hK hK)
  have hentry_err (i j : Fin 2 × Fin 2) :
      ‖D_out i j - (J * S_inv * Jᴴ) i j‖ ≤ 1 / (2 : ℝ) ^ b := by
    change ‖(((C.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) - (J * S_inv * Jᴴ) i j‖ ≤ 1 / (2 : ℝ) ^ b
    rw [joint_block_entry_eq K L W J d hK hJ i j, ← hden_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, hentries i j]
    exact unreduced_pos_div_error ((L * W * L.transpose) i j) C.denominator b hden_pos
  have hop_err : ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b := by
    have h4 := fin2x2_l2_norm_le_of_entry (D_out - J * S_inv * Jᴴ)
      (1 / (2 : ℝ) ^ b) (by positivity) (fun i j => hentry_err i j)
    simpa only [mul_one_div] using h4
  exact ⟨hden_pos, hentry_err, hop_err⟩

private theorem dot3_words_and_charge (u v : Fin 3 → ℤ) (L₁ L₂ W : ℕ)
    (hu : ∀ m, (u m).natAbs.size ≤ L₁) (hv : ∀ m, (v m).natAbs.size ≤ L₂)
    (hW : L₁ + L₂ + 4 ≤ W) :
    (q1IntegerDot3Scan u v).value.natAbs.size ≤ L₁ + L₂ + 2 ∧
      (q1IntegerDot3Scan u v).charge ≤ 4608 * W ^ 2 := by
  let p₀ := gaussianScanIntMul (u 0) (v 0)
  let p₁ := gaussianScanIntMul (u 1) (v 1)
  let p₂ := gaussianScanIntMul (u 2) (v 2)
  let s₀₁ := gaussianScanIntAdd p₀.value p₁.value
  let s := gaussianScanIntAdd s₀₁.value p₂.value
  have hp₀ : p₀.value.natAbs.size ≤ L₁ + L₂ := by
    dsimp [p₀]; rw [gaussian_scan_int_mul_value]
    exact gaussian_integer_mul_bits (u 0) (v 0) L₁ L₂ (hu 0) (hv 0)
  have hp₁ : p₁.value.natAbs.size ≤ L₁ + L₂ := by
    dsimp [p₁]; rw [gaussian_scan_int_mul_value]
    exact gaussian_integer_mul_bits (u 1) (v 1) L₁ L₂ (hu 1) (hv 1)
  have hp₂ : p₂.value.natAbs.size ≤ L₁ + L₂ := by
    dsimp [p₂]; rw [gaussian_scan_int_mul_value]
    exact gaussian_integer_mul_bits (u 2) (v 2) L₁ L₂ (hu 2) (hv 2)
  have hs₀₁ : s₀₁.value.natAbs.size ≤ L₁ + L₂ + 1 := by
    dsimp [s₀₁, gaussianScanIntAdd]
    have h := gaussian_integer_add_bits p₀.value p₁.value (L₁ + L₂) (L₁ + L₂) hp₀ hp₁
    omega
  have hs : s.value.natAbs.size ≤ L₁ + L₂ + 2 := by
    dsimp [s, gaussianScanIntAdd]
    have h := gaussian_integer_add_bits s₀₁.value p₂.value (L₁ + L₂ + 1) (L₁ + L₂) hs₀₁ hp₂
    omega
  refine ⟨hs, ?_⟩
  have hW1 : 1 ≤ W := by omega
  have hW2 : W ≤ W ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left W hW1
  have hfp₀ : p₀.charge ≤ 1152 * W ^ 2 := by
    have hstep : (u 0).natAbs.size + (v 0).natAbs.size + 2 ≤ 3 * W := by have := hu 0; have := hv 0; omega
    calc
      p₀.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge (u 0) (v 0)).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 1152 * W ^ 2 := by ring
  have hfp₁ : p₁.charge ≤ 1152 * W ^ 2 := by
    have hstep : (u 1).natAbs.size + (v 1).natAbs.size + 2 ≤ 3 * W := by have := hu 1; have := hv 1; omega
    calc
      p₁.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge (u 1) (v 1)).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 1152 * W ^ 2 := by ring
  have hfp₂ : p₂.charge ≤ 1152 * W ^ 2 := by
    have hstep : (u 2).natAbs.size + (v 2).natAbs.size + 2 ≤ 3 * W := by have := hu 2; have := hv 2; omega
    calc
      p₂.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge (u 2) (v 2)).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 1152 * W ^ 2 := by ring
  have hadds : s₀₁.charge + s.charge ≤ 16 * W := by
    have c₁ : s₀₁.charge = 4 * (p₀.value.natAbs.size + p₁.value.natAbs.size + 2) := rfl
    have c₂ : s.charge = 4 * (s₀₁.value.natAbs.size + p₂.value.natAbs.size + 2) := rfl
    rw [c₁, c₂]; omega
  have hadds2 : s₀₁.charge + s.charge ≤ 16 * W ^ 2 :=
    hadds.trans (Nat.mul_le_mul_left 16 hW2)
  change p₀.charge + p₁.charge + p₂.charge + s₀₁.charge + s.charge ≤ 4608 * W ^ 2
  omega

private theorem scaled_div_words_and_charge (scale num : ℤ) (denAbs : ℕ)
    (L_s L_n L_d W : ℕ) (hs : scale.natAbs.size ≤ L_s) (hn : num.natAbs.size ≤ L_n)
    (hd : denAbs.size ≤ L_d) (hW : L_s + L_n + L_d + 4 ≤ 4 * W) :
    (q1IntegerScaledDivScan scale num denAbs).value.natAbs.size ≤ L_s + L_n ∧
      (q1IntegerScaledDivScan scale num denAbs).charge ≤ 8192 * W ^ 2 := by
  let prod := gaussianScanIntMul scale num
  let quot := gaussianScanIntDiv prod.value denAbs
  have hprod : prod.value.natAbs.size ≤ L_s + L_n := by
    dsimp [prod]; rw [gaussian_scan_int_mul_value]
    exact gaussian_integer_mul_bits scale num L_s L_n hs hn
  have hquot : quot.value.natAbs.size ≤ L_s + L_n := by
    dsimp [quot]; rw [gaussian_scan_int_div_value]
    by_cases hD : denAbs = 0
    · subst denAbs; simp
    · exact gaussian_integer_div_bits prod.value denAbs (L_s + L_n) (Nat.pos_of_ne_zero hD) hprod
  refine ⟨hquot, ?_⟩
  have hfp : prod.charge ≤ 2048 * W ^ 2 := by
    have hstep : scale.natAbs.size + num.natAbs.size + 2 ≤ 4 * W := by omega
    calc
      prod.charge ≤ 128 * (4 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge scale num).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 2048 * W ^ 2 := by ring
  have hfq : quot.charge ≤ 2048 * W ^ 2 := by
    have hstep : prod.value.natAbs.size + denAbs.size + 2 ≤ 4 * W := by omega
    calc
      quot.charge ≤ 128 * (4 * W) ^ 2 :=
        (gaussian_scan_int_div_charge prod.value denAbs).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 2048 * W ^ 2 := by ring
  change prod.charge + quot.charge ≤ 8192 * W ^ 2
  omega

theorem q1_integer_ritz_correction_words_and_charge (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    let C := q1IntegerRitzCorrectionScan K L W d b
    C.denominator.natAbs.size ≤ d + 2 * L_K + 2 ∧
      (∀ i j, (C.entries i j).natAbs.size ≤ b + 2 * L_K + L_W + 6) ∧
      C.charge ≤ 1048576 * (b + d + L_K + L_W + 8) ^ 2 := by
  let S := b + d + L_K + L_W + 8
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2 : S ≤ S ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left S hS1
  let inputCopies := K.natAbs.size + 1 +
    (∑ i : Fin 2 × Fin 2, ∑ m : Fin 3, ((L i m).natAbs.size + 1)) +
    (∑ m : Fin 3, ∑ n : Fin 3, ((W m n).natAbs.size + 1))
  let U : Fin 2 × Fin 2 → Fin 3 → GaussianScanResult ℤ :=
    fun i m => q1IntegerDot3Scan (fun k => L i k) (fun k => W k m)
  let M : Fin 2 × Fin 2 → Fin 2 × Fin 2 → GaussianScanResult ℤ :=
    fun i j => q1IntegerDot3Scan (fun m => (U i m).value) (fun m => L j m)
  let powD := gaussianScanNatPow2 d
  let scaleD := gaussianScanNatCast powD.value
  let K2 := gaussianScanIntMul K K
  let den := gaussianScanIntMul scaleD.value K2.value
  let denCopy := den.value.natAbs.size + 1
  let powB := gaussianScanNatPow2 b
  let scaleB := gaussianScanNatCast powB.value
  let divs : Fin 2 × Fin 2 → Fin 2 × Fin 2 → GaussianScanResult ℤ :=
    fun i j => q1IntegerScaledDivScan scaleB.value (M i j).value den.value.natAbs
  let entries : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    fun i j => (divs i j).value
  let outputCopies :=
    ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((entries i j).natAbs.size + 1)
  let chargeU := ∑ i : Fin 2 × Fin 2, ∑ m : Fin 3, (U i m).charge
  let chargeM := ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (M i j).charge
  let chargeDivs := ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (divs i j).charge
  have hU_spec (i : Fin 2 × Fin 2) (m : Fin 3) :
      (U i m).value.natAbs.size ≤ L_K + L_W + 2 ∧ (U i m).charge ≤ 4608 * S ^ 2 :=
    dot3_words_and_charge (fun k => L i k) (fun k => W k m) L_K L_W S
      (fun k => hL i k) (fun k => hW k m) (by dsimp [S]; omega)
  have hM_spec (i j : Fin 2 × Fin 2) :
      (M i j).value.natAbs.size ≤ 2 * L_K + L_W + 4 ∧ (M i j).charge ≤ 4608 * (2 * S) ^ 2 := by
    have h := dot3_words_and_charge (fun m => (U i m).value) (fun m => L j m) (L_K + L_W + 2) L_K (2 * S)
      (fun m => (hU_spec i m).1) (fun m => hL j m) (by dsimp [S]; omega)
    exact ⟨h.1.trans (by omega), h.2⟩
  have hpowD_bits : powD.value.size = d + 1 := by
    dsimp [powD]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hscaleD_bits : scaleD.value.natAbs.size ≤ d + 1 := by
    dsimp [scaleD, gaussianScanNatCast]; omega
  have hK2_bits : K2.value.natAbs.size ≤ 2 * L_K := by
    dsimp [K2]; rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits K K L_K L_K hK hK).trans (by omega)
  have hden_bits : den.value.natAbs.size ≤ d + 2 * L_K + 2 := by
    dsimp [den]; rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits scaleD.value K2.value (d + 1) (2 * L_K) hscaleD_bits hK2_bits).trans (by omega)
  have hpowB_bits : powB.value.size = b + 1 := by
    dsimp [powB]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hscaleB_bits : scaleB.value.natAbs.size ≤ b + 1 := by
    dsimp [scaleB, gaussianScanNatCast]; omega
  have hdiv_spec (i j : Fin 2 × Fin 2) :
      (entries i j).natAbs.size ≤ b + 2 * L_K + L_W + 6 ∧
        (divs i j).charge ≤ 8192 * (2 * S) ^ 2 := by
    have h := scaled_div_words_and_charge scaleB.value (M i j).value den.value.natAbs
      (b + 1) (2 * L_K + L_W + 4) (d + 2 * L_K + 2) (2 * S)
      hscaleB_bits (hM_spec i j).1 hden_bits (by dsimp [S]; omega)
    exact ⟨h.1.trans (by omega), h.2⟩
  refine ⟨hden_bits, fun i j => (hdiv_spec i j).1, ?_⟩
  have hchargeU : chargeU ≤ 12 * (4608 * S ^ 2) := by
    calc
      chargeU ≤ ∑ _i : Fin 2 × Fin 2, ∑ _m : Fin 3, (4608 * S ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun m _ => (hU_spec i m).2))
      _ = 12 * (4608 * S ^ 2) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hchargeM : chargeM ≤ 16 * (18432 * S ^ 2) := by
    have hM_fee (i j : Fin 2 × Fin 2) : (M i j).charge ≤ 18432 * S ^ 2 := by
      calc
        (M i j).charge ≤ 4608 * (2 * S) ^ 2 := (hM_spec i j).2
        _ = 18432 * S ^ 2 := by ring
    calc
      chargeM ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 2 × Fin 2, (18432 * S ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hM_fee i j))
      _ = 16 * (18432 * S ^ 2) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hchargeDivs : chargeDivs ≤ 16 * (32768 * S ^ 2) := by
    have hD_fee (i j : Fin 2 × Fin 2) : (divs i j).charge ≤ 32768 * S ^ 2 := by
      calc
        (divs i j).charge ≤ 8192 * (2 * S) ^ 2 := (hdiv_spec i j).2
        _ = 32768 * S ^ 2 := by ring
    calc
      chargeDivs ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 2 × Fin 2, (32768 * S ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hD_fee i j))
      _ = 16 * (32768 * S ^ 2) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hfK2 : K2.charge ≤ 1152 * S ^ 2 := by
    have hstep : K.natAbs.size + K.natAbs.size + 2 ≤ 3 * S := by dsimp [S]; omega
    calc
      K2.charge ≤ 128 * (3 * S) ^ 2 :=
        (gaussian_scan_int_mul_charge K K).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 1152 * S ^ 2 := by ring
  have hfden : den.charge ≤ 1152 * S ^ 2 := by
    have hstep : scaleD.value.natAbs.size + K2.value.natAbs.size + 2 ≤ 3 * S := by dsimp [S]; omega
    calc
      den.charge ≤ 128 * (3 * S) ^ 2 :=
        (gaussian_scan_int_mul_charge scaleD.value K2.value).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
      _ = 1152 * S ^ 2 := by ring
  have hinputCopies : inputCopies ≤ 24 * S := by
    have hsumL : (∑ i : Fin 2 × Fin 2, ∑ m : Fin 3, ((L i m).natAbs.size + 1)) ≤ 12 * (L_K + 1) := by
      calc
        _ ≤ ∑ _i : Fin 2 × Fin 2, ∑ _m : Fin 3, (L_K + 1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun m _ => Nat.add_le_add_right (hL i m) 1))
        _ = 12 * (L_K + 1) := by simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    have hsumW : (∑ m : Fin 3, ∑ n : Fin 3, ((W m n).natAbs.size + 1)) ≤ 9 * (L_W + 1) := by
      calc
        _ ≤ ∑ _m : Fin 3, ∑ _n : Fin 3, (L_W + 1) :=
          Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Nat.add_le_add_right (hW m n) 1))
        _ = 9 * (L_W + 1) := by simp only [Fin.sum_univ_three]; ring
    dsimp [inputCopies, S]; omega
  have houtputCopies : outputCopies ≤ 32 * S := by
    have hsumE : outputCopies ≤ 16 * (b + 2 * L_K + L_W + 7) := by
      calc
        outputCopies ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 2 × Fin 2, (b + 2 * L_K + L_W + 6 + 1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hdiv_spec i j).1 1))
        _ = 16 * (b + 2 * L_K + L_W + 7) := by
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    dsimp [S]; omega
  have hd_size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb_size : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlinear : inputCopies + powD.charge + scaleD.charge + denCopy +
      powB.charge + scaleB.charge + outputCopies ≤ 128 * S := by
    have c_sD : scaleD.charge = powD.value.size + 1 := rfl
    have c_sB : scaleB.charge = powB.value.size + 1 := rfl
    rw [c_sD, c_sB, hpowD_bits, hpowB_bits]
    dsimp only [denCopy, powD, powB, gaussianScanNatPow2, S]
    omega
  have hlinear2 : inputCopies + powD.charge + scaleD.charge + denCopy +
      powB.charge + scaleB.charge + outputCopies ≤ 128 * S ^ 2 :=
    hlinear.trans (Nat.mul_le_mul_left 128 hS2)
  change inputCopies + chargeU + chargeM + powD.charge + scaleD.charge +
    K2.charge + den.charge + denCopy + powB.charge + scaleB.charge + chargeDivs + outputCopies ≤
    1048576 * S ^ 2
  omega

theorem q1_integer_zero_green_scan (b : ℕ) :
    let Z := q1IntegerZeroGreenScan b
    let D_zero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i j => (((Z.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < Z.denominator ∧
      (∀ i j, 0 ≤ Z.entries i j ∧ Z.entries i j ≤ (2 : ℤ) ^ b) ∧
      (∀ i j, (Z.entries i j).natAbs.size ≤ b + 1) ∧
      (∀ i j, ‖D_zero i j - q1SymbolZeroGreen i j‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_zero - q1SymbolZeroGreen‖ ≤ 4 / (2 : ℝ) ^ b ∧
      Z.charge ≤ 65536 * (b + 8) ^ 2 := by
  let Z := q1IntegerZeroGreenScan b
  let D_zero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun i j => (((Z.entries i j : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
  have hden : 0 < Z.denominator := by dsimp [Z, q1IntegerZeroGreenScan]; decide
  have hq12_val : (gaussianScanIntDiv (gaussianScanNatCast (gaussianScanNatPow2 b).value).value 12).value =
      ((2 : ℤ) ^ b) / 12 := by
    simp [gaussianScanNatCast, gaussian_scan_pow2_value, gaussian_scan_int_div_value]
  have hq24_val : (gaussianScanIntDiv (gaussianScanNatCast (gaussianScanNatPow2 b).value).value 24).value =
      ((2 : ℤ) ^ b) / 24 := by
    simp [gaussianScanNatCast, gaussian_scan_pow2_value, gaussian_scan_int_div_value]
  have hq12_bnd : 0 ≤ ((2 : ℤ) ^ b) / 12 ∧ ((2 : ℤ) ^ b) / 12 ≤ (2 : ℤ) ^ b := by
    refine ⟨Int.ediv_nonneg (by positivity) (by decide), ?_⟩
    exact Int.ediv_le_self _ (by positivity)
  have hq24_bnd : 0 ≤ ((2 : ℤ) ^ b) / 24 ∧ ((2 : ℤ) ^ b) / 24 ≤ (2 : ℤ) ^ b := by
    refine ⟨Int.ediv_nonneg (by positivity) (by decide), ?_⟩
    exact Int.ediv_le_self _ (by positivity)
  have hbnd (i j : Fin 2 × Fin 2) : 0 ≤ Z.entries i j ∧ Z.entries i j ≤ (2 : ℤ) ^ b := by
    dsimp [Z, q1IntegerZeroGreenScan]
    rw [hq12_val, hq24_val]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · exact ⟨le_rfl, by positivity⟩
      · exact hq24_bnd
      · exact hq12_bnd
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact ⟨le_rfl, by positivity⟩
  have hwords (i j : Fin 2 × Fin 2) : (Z.entries i j).natAbs.size ≤ b + 1 := by
    obtain ⟨hlo, hhi⟩ := hbnd i j
    apply Nat.size_le.mpr
    have hnat : (Z.entries i j).natAbs ≤ 2 ^ b := by
      have h1 : ((Z.entries i j).natAbs : ℤ) = Z.entries i j := Int.natAbs_of_nonneg hlo
      exact_mod_cast (h1.trans_le hhi)
    exact hnat.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))
  have herr (i j : Fin 2 × Fin 2) : ‖D_zero i j - q1SymbolZeroGreen i j‖ ≤ 1 / (2 : ℝ) ^ b := by
    dsimp [D_zero, Z, q1IntegerZeroGreenScan, q1SymbolZeroGreen]
    rw [hq12_val, hq24_val]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      split_ifs with h00 h11
      · simp
      · have h := unreduced_pos_div_error 1 24 b (by decide)
        dsimp only at h
        rw [mul_one] at h
        have hsub : (((((2 : ℤ) ^ b / 24 : ℤ) : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) - (1 / 24 : ℂ) =
            ((((((2 : ℤ) ^ b / 24 : ℤ) : ℝ) / (2 : ℝ) ^ b - (1 : ℝ) / (24 : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        simpa using h
      · have h := unreduced_pos_div_error 1 12 b (by decide)
        dsimp only at h
        rw [mul_one] at h
        have hsub : (((((2 : ℤ) ^ b / 12 : ℤ) : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) - (1 / 12 : ℂ) =
            ((((((2 : ℤ) ^ b / 12 : ℤ) : ℝ) / (2 : ℝ) ^ b - (1 : ℝ) / (12 : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        simpa using h
    · simp only [Matrix.diagonal_apply_ne _ hij]
      simp
  have hop : ‖D_zero - q1SymbolZeroGreen‖ ≤ 4 / (2 : ℝ) ^ b := by
    have h4 := fin2x2_l2_norm_le_of_entry (D_zero - q1SymbolZeroGreen) (1 / (2 : ℝ) ^ b)
      (by positivity) (fun i j => herr i j)
    simpa only [mul_one_div] using h4
  have hcharge : Z.charge ≤ 65536 * (b + 8) ^ 2 := by
    let W := b + 8
    have hW1 : 1 ≤ W := by dsimp [W]; omega
    have hW2 : W ≤ W ^ 2 := by
      simpa only [mul_one, pow_two] using Nat.mul_le_mul_left W hW1
    let powB := gaussianScanNatPow2 b
    let scaleB := gaussianScanNatCast powB.value
    let q12 := gaussianScanIntDiv scaleB.value 12
    let q24 := gaussianScanIntDiv scaleB.value 24
    have hpowB_bits : powB.value.size = b + 1 := by
      dsimp [powB]; rw [gaussian_scan_pow2_value, Nat.size_pow]
    have hscaleB_bits : scaleB.value.natAbs.size ≤ b + 1 := by
      dsimp [scaleB, gaussianScanNatCast]; omega
    have h12_size : (12 : ℕ).size ≤ 4 := by decide
    have h24_size : (24 : ℕ).size ≤ 5 := by decide
    have hfq12 : q12.charge ≤ 512 * W ^ 2 := by
      have hstep : scaleB.value.natAbs.size + (12 : ℕ).size + 2 ≤ 2 * W := by dsimp [W]; omega
      calc
        q12.charge ≤ 128 * (2 * W) ^ 2 :=
          (gaussian_scan_int_div_charge scaleB.value 12).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
        _ = 512 * W ^ 2 := by ring
    have hfq24 : q24.charge ≤ 512 * W ^ 2 := by
      have hstep : scaleB.value.natAbs.size + (24 : ℕ).size + 2 ≤ 2 * W := by dsimp [W]; omega
      calc
        q24.charge ≤ 128 * (2 * W) ^ 2 :=
          (gaussian_scan_int_div_charge scaleB.value 24).trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hstep 2))
        _ = 512 * W ^ 2 := by ring
    have hcopies : 6 + (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((Z.entries i j).natAbs.size + 1)) ≤ 32 * W := by
      have hsum : (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((Z.entries i j).natAbs.size + 1)) ≤ 16 * (b + 2) := by
        calc
          _ ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 2 × Fin 2, (b + 1 + 1) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hwords i j) 1))
          _ = 16 * (b + 2) := by simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      dsimp [W]; omega
    have hb_size : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
    have hlinear : powB.charge + scaleB.charge +
        (6 + ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((Z.entries i j).natAbs.size + 1)) ≤ 128 * W := by
      have c_sB : scaleB.charge = powB.value.size + 1 := rfl
      rw [c_sB, hpowB_bits]
      dsimp only [powB, gaussianScanNatPow2, W]
      omega
    have hlinear2 : powB.charge + scaleB.charge +
        (6 + ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((Z.entries i j).natAbs.size + 1)) ≤ 128 * W ^ 2 :=
      hlinear.trans (Nat.mul_le_mul_left 128 hW2)
    change powB.charge + scaleB.charge + q12.charge + q24.charge +
      (6 + ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((Z.entries i j).natAbs.size + 1)) ≤ 65536 * W ^ 2
    omega
  exact ⟨hden, hbnd, hwords, herr, hop, hcharge⟩

private theorem entry_int_bounds_of_err (x : ℤ) (y : ℝ) (b : ℕ)
    (herr : |(x : ℝ) / (2 : ℝ) ^ b - y| ≤ 1 / (2 : ℝ) ^ b)
    (hy : |y| ≤ 17) :
    -(18 * (2 : ℤ) ^ b) ≤ x ∧ x ≤ 18 * (2 : ℤ) ^ b ∧ x.natAbs.size ≤ b + 6 := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  have hy1 := (abs_le.mp hy).1
  have hy2 := (abs_le.mp hy).2
  have hlo_div : -(17 : ℝ) - 1 / (2 : ℝ) ^ b ≤ (x : ℝ) / (2 : ℝ) ^ b := by linarith
  have hhi_div : (x : ℝ) / (2 : ℝ) ^ b ≤ 17 + 1 / (2 : ℝ) ^ b := by linarith
  have hlo_r : -((18 : ℝ) * (2 : ℝ) ^ b) ≤ (x : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlo_div hB.le
    rw [sub_mul, div_mul_cancel₀ _ hB.ne', div_mul_cancel₀ _ hB.ne'] at h
    linarith
  have hhi_r : (x : ℝ) ≤ (18 : ℝ) * (2 : ℝ) ^ b := by
    have h := mul_le_mul_of_nonneg_right hhi_div hB.le
    rw [add_mul, div_mul_cancel₀ _ hB.ne', div_mul_cancel₀ _ hB.ne'] at h
    linarith
  have hlo_z : -(18 * (2 : ℤ) ^ b) ≤ x := by exact_mod_cast hlo_r
  have hhi_z : x ≤ 18 * (2 : ℤ) ^ b := by exact_mod_cast hhi_r
  refine ⟨hlo_z, hhi_z, ?_⟩
  apply Nat.size_le.mpr
  have habs_z : |x| ≤ 18 * (2 : ℤ) ^ b := abs_le.mpr ⟨hlo_z, hhi_z⟩
  rw [← Int.natCast_natAbs] at habs_z
  have hlt : 18 * (2 : ℤ) ^ b < (2 : ℤ) ^ (b + 6) := by
    rw [pow_add]
    have hB_z : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
    norm_num
    linarith
  exact_mod_cast habs_z.trans_lt hlt

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1IntegerRitzLiftScan q1AnglePipelineInverseScan Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock q1RitzLiftBlock
  q1IntegerRitzCorrectionScan

theorem q1_angle_ritz_correction_scan (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d b : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun m n => (((P.entries m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    let C := q1AngleRitzCorrectionScan N j l B d b
    let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i k => (((C.entries i k : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ i k, -(18 * (2 : ℤ) ^ b) ≤ C.entries i k ∧ C.entries i k ≤ 18 * (2 : ℤ) ^ b) ∧
      (∀ i k, (C.entries i k).natAbs.size ≤ b + 6) ∧
      (∀ i k, ‖D_out i k - (J * S_inv * Jᴴ) i k‖ ≤ 1 / (2 : ℝ) ^ b) ∧
      ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b ∧
      ‖D_out - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      ‖D_out‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      C.charge ≤ 268435456 * (q + d + b + 8) ^ 3 := by
  let q := 2 * N.size + B + 7
  let Q := (2 : ℝ) ^ q
  let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
  let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
  let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
  let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
  let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
  let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
  let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
  let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
  let P := q1AnglePipelineInverseScan N j l B d
  let L := q1AngleRitzLiftScan N j l B
  let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun m n => (((P.entries m n : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
  let C := q1AngleRitzCorrectionScan N j l B d b
  let D_out : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun i k => (((C.entries i k : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
  obtain ⟨hK_pos, hJ_rep, hwK, hwL, hfL, _, hPert15, hJSJ_norm, hJSinvJ_norm⟩ :=
    q1_angle_ritz_lift_and_correction N j l hne B d
  obtain ⟨_, _, _, _, hwP, _, _, _, hfP⟩ :=
    q1_angle_pipeline_inverse_scan N j l hne B d
  have hC_err := q1_integer_ritz_correction_error L.denominator L.entries P.entries J d b hK_pos hJ_rep
  have hL_le (i : Fin 2 × Fin 2) (m : Fin 3) : (L.entries i m).natAbs.size ≤ 2 * q + 3 := hwL i m
  have hP_le (m n : Fin 3) : (P.entries m n).natAbs.size ≤ d + 1 := hwP m n
  have hC_wc := q1_integer_ritz_correction_words_and_charge L.denominator L.entries P.entries
    d b (2 * q + 3) (d + 1) hwK hL_le hP_le
  have hden_pos : 0 < C.denominator := hC_err.1
  have hentry_err : ∀ i k, ‖D_out i k - (J * S_inv * Jᴴ) i k‖ ≤ 1 / (2 : ℝ) ^ b := hC_err.2.1
  have hop_err : ‖D_out - J * S_inv * Jᴴ‖ ≤ 4 / (2 : ℝ) ^ b := hC_err.2.2
  have hcomb_err : ‖D_out - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b := by
    calc
      ‖D_out - J * S⁻¹ * Jᴴ‖ = ‖(D_out - J * S_inv * Jᴴ) + (J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ)‖ := by
        congr 1; abel
      _ ≤ ‖D_out - J * S_inv * Jᴴ‖ + ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ := norm_add_le _ _
      _ ≤ 4 / (2 : ℝ) ^ b + 15 / (2 : ℝ) ^ d := add_le_add hop_err hPert15
      _ = 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b := by ring
  have hD_norm : ‖D_out‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b := by
    calc
      ‖D_out‖ = ‖J * S⁻¹ * Jᴴ + (D_out - J * S⁻¹ * Jᴴ)‖ := by congr 1; abel
      _ ≤ ‖J * S⁻¹ * Jᴴ‖ + ‖D_out - J * S⁻¹ * Jᴴ‖ := norm_add_le _ _
      _ ≤ (5 / 3 : ℝ) + (15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) := add_le_add hJSJ_norm hcomb_err
      _ = (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b := by ring
  have hbnds_and_words (i k : Fin 2 × Fin 2) :
      -(18 * (2 : ℤ) ^ b) ≤ C.entries i k ∧ C.entries i k ≤ 18 * (2 : ℤ) ^ b ∧
        (C.entries i k).natAbs.size ≤ b + 6 := by
    have hD_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h15_le : 15 / (2 : ℝ) ^ d ≤ 15 := div_le_self (by norm_num) hD_ge1
    have hnorm17 : ‖J * S_inv * Jᴴ‖ ≤ 17 := by linarith [hJSinvJ_norm, h15_le]
    have he_le : ‖(J * S_inv * Jᴴ) i k‖ ≤ 17 :=
      (fin2x2_entry_norm_le_l2 (J * S_inv * Jᴴ) i k).trans hnorm17
    have hreal_entry : (J * S_inv * Jᴴ) i k =
        ((((L.entries * P.entries * L.entries.transpose) i k : ℝ) /
          (((2 : ℤ) ^ d * (L.denominator * L.denominator) : ℤ) : ℝ) : ℝ) : ℂ) :=
      joint_block_entry_eq L.denominator L.entries P.entries J d hK_pos hJ_rep i k
    let y : ℝ := ((L.entries * P.entries * L.entries.transpose) i k : ℝ) /
      (((2 : ℤ) ^ d * (L.denominator * L.denominator) : ℤ) : ℝ)
    have hy_eq : (J * S_inv * Jᴴ) i k = (y : ℂ) := hreal_entry
    have hy_abs : |y| ≤ 17 := by
      rw [hy_eq, Complex.norm_real, Real.norm_eq_abs] at he_le
      exact he_le
    have herr_ik := hentry_err i k
    have hD_sub : D_out i k - (J * S_inv * Jᴴ) i k =
        ((((C.entries i k : ℝ) / (2 : ℝ) ^ b - y) : ℝ) : ℂ) := by
      dsimp [D_out]; rw [hy_eq, ← Complex.ofReal_sub]
    rw [hD_sub, Complex.norm_real, Real.norm_eq_abs] at herr_ik
    exact entry_int_bounds_of_err (C.entries i k) y b herr_ik hy_abs
  let M_scale := q + d + b + 8
  have hM1 : 1 ≤ M_scale := by dsimp [M_scale]; omega
  have hM_23 : M_scale ^ 2 ≤ M_scale ^ 3 := pow_le_pow_right₀ hM1 (by decide : 2 ≤ 3)
  have hfP' : P.charge ≤ 134217728 * M_scale ^ 3 := by
    have hstep : q + d + 8 ≤ M_scale := by dsimp [M_scale, q]; omega
    exact hfP.trans (Nat.mul_le_mul_left 134217728 (Nat.pow_le_pow_left hstep 3))
  have hfL' : L.charge ≤ 65536 * M_scale ^ 3 := by
    have hstep : q + 8 ≤ M_scale := by dsimp [M_scale, q]; omega
    have h1 := hfL.trans (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hstep 2))
    exact h1.trans (Nat.mul_le_mul_left 65536 hM_23)
  have hfC' : (q1IntegerRitzCorrectionScan L.denominator L.entries P.entries d b).charge ≤
      9437184 * M_scale ^ 3 := by
    have hstep : b + d + (2 * q + 3) + (d + 1) + 8 ≤ 3 * M_scale := by dsimp [M_scale, q]; omega
    have h1 := hC_wc.2.2.trans (Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hstep 2))
    have h2 : 1048576 * (3 * M_scale) ^ 2 = 9437184 * M_scale ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left 9437184 hM_23)
  have hcharge : C.charge ≤ 268435456 * M_scale ^ 3 := by
    change P.charge + L.charge +
      (q1IntegerRitzCorrectionScan L.denominator L.entries P.entries d b).charge ≤
      268435456 * M_scale ^ 3
    omega
  exact ⟨hden_pos, fun i k => ⟨(hbnds_and_words i k).1, (hbnds_and_words i k).2.1⟩,
    fun i k => (hbnds_and_words i k).2.2, hentry_err, hop_err, hcomb_err, hD_norm, hcharge⟩

end

end QuantumAlgorithmResearch.RitzQuantumAccess
