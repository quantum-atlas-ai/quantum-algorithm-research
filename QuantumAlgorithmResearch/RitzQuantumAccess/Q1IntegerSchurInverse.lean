import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverseData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurAdjugate
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolNorms
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Executed finite signed-quotient inverse and 3x3 L2 operator error bridge

Using the executed 3x3 integer determinant and adjugate, this module proves the
exact integer quotient formula, entrywise and 3x3 `L2Operator` rounding error
bounds, signed output interval `[-2^d, 2^d]`, output word size `≤ d + 1`, and
the complete scan fee of `q1IntegerSchurInverseScan` without invoking
noncomputable `Matrix.inverse`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem q1_integer_schur_inverse_value (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (d : ℕ) :
    let A := q1IntegerAdjugateScan M
    let I := q1IntegerSchurInverseScan H M d
    let signedH : ℤ := if 0 ≤ A.determinant then H else -H
    I.determinant = A.determinant ∧
      ∀ i j, I.entries i j =
        (((2 : ℤ) ^ d * signedH) * A.adjugate i j) / (A.determinant.natAbs : ℤ) := by
  refine ⟨rfl, ?_⟩
  intro i j
  simp only [q1IntegerSchurInverseScan, q1IntegerInverseEntryScan,
    gaussianScanNatCast, gaussianScanIntNeg, gaussian_scan_pow2_value,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]

private def inverseEntryFraction (H δ c : ℤ) : ℚ :=
  let signedH : ℤ := if 0 ≤ δ then H else -H
  ((signedH * c : ℤ) : ℚ) / (δ.natAbs : ℕ)

private theorem inverse_entry_round (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (d : ℕ) (i j : Fin 3) :
    let A := q1IntegerAdjugateScan M
    (q1IntegerSchurInverseScan H M d).entries i j =
      gaussianRationalRound d (inverseEntryFraction H A.determinant (A.adjugate i j)) := by
  obtain ⟨_, hentries⟩ := q1_integer_schur_inverse_value H M d
  dsimp only [inverseEntryFraction]
  rw [hentries i j, mul_assoc]
  exact gaussian_unreduced_round_eq _ _ _

private theorem signed_div_real_eq (H δ c : ℤ) (hδ : δ ≠ 0) :
    (inverseEntryFraction H δ c : ℝ) = ((H : ℝ) / (δ : ℝ)) * (c : ℝ) := by
  dsimp only [inverseEntryFraction]
  push_cast
  have hδr : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ
  by_cases hnonneg : 0 ≤ δ
  · have hnat : ((δ.natAbs : ℕ) : ℤ) = δ := Int.natAbs_of_nonneg hnonneg
    have hnat_r : ((δ.natAbs : ℕ) : ℝ) = (δ : ℝ) := by
      have h1 : (((δ.natAbs : ℕ) : ℤ) : ℝ) = (δ : ℝ) := congr_arg Int.cast hnat
      simpa using h1
    rw [if_pos hnonneg, hnat_r]
    push_cast
    ring
  · have hneg : δ < 0 := lt_of_not_ge hnonneg
    have hnat : ((δ.natAbs : ℕ) : ℤ) = -δ := Int.ofNat_natAbs_of_nonpos hneg.le
    have hnat_r : ((δ.natAbs : ℕ) : ℝ) = -(δ : ℝ) := by
      have h1 : (((δ.natAbs : ℕ) : ℤ) : ℝ) = ((-δ : ℤ) : ℝ) := congr_arg Int.cast hnat
      simpa using h1
    rw [if_neg hnonneg, hnat_r]
    push_cast
    field_simp [hδr]

private theorem q1_matrix_norm_le_3 (A : Matrix (Fin 3) (Fin 3) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : Fin 3 → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

private theorem fin3_l2_norm_le_of_entry (A : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 3 * ε := by
  refine q1_matrix_norm_le_3 A (3 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))
    simpa [Fin.sum_univ_three] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2 + ‖(A *ᵥ v) 2‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3))
    simpa [Fin.sum_univ_three] using h
  have hrow (i : Fin 3) : ‖(A *ᵥ v) i‖ ≤ ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖) := by
    have heq : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    have h1 : ‖A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2‖ ≤
        ‖A i 0 * v 0‖ + ‖A i 1 * v 1‖ + ‖A i 2 * v 2‖ := by
      linarith [norm_add_le (A i 0 * v 0 + A i 1 * v 1) (A i 2 * v 2),
        norm_add_le (A i 0 * v 0) (A i 1 * v 1)]
    rw [norm_mul, norm_mul, norm_mul] at h1
    have m0 := mul_le_mul_of_nonneg_right (hA i 0) (norm_nonneg (v 0))
    have m1 := mul_le_mul_of_nonneg_right (hA i 1) (norm_nonneg (v 1))
    have m2 := mul_le_mul_of_nonneg_right (hA i 2) (norm_nonneg (v 2))
    linarith
  have hrow_sq (i : Fin 3) : ‖(A *ᵥ v) i‖ ^ 2 ≤ 3 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤ (ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖)) ^ 2 := by nlinarith
    have hcs : (‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2 ≤ 3 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 1‖ - ‖v 2‖), sq_nonneg (‖v 2‖ - ‖v 0‖)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (3 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h0 := hrow_sq 0
    have h1 := hrow_sq 1
    have h2 := hrow_sq 2
    nlinarith [hAv_sq, h0, h1, h2]
  have hnonneg : 0 ≤ 3 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]

private theorem fin3_entry_norm_le_l2 (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖A i j‖ ≤ ‖A‖ := by
  let ej : Fin 3 → ℂ := fun k => if k = j then 1 else 0
  have hej_norm : ‖WithLp.toLp 2 ej‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ej : EuclideanSpace ℂ (Fin 3))]
    change ∑ k : Fin 3, ‖ej k‖ ^ 2 = 1
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hAej_eq : (A *ᵥ ej) i = A i j := by
    simp [Matrix.mulVec, dotProduct, ej]
  have hAej_le : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ ej)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ ej) : EuclideanSpace ℂ (Fin 3)), ← hAej_eq]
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

/-- Nine signed quotient divisions approximate `S⁻¹` within `1 / 2^d` entrywise and `3 / 2^d` in L2 norm. -/
theorem q1_integer_schur_inverse_error (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (d : ℕ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) :
    let I := q1IntegerSchurInverseScan H M d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i j => (((I.entries i j : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    I.determinant ≠ 0 ∧
      (∀ i j, ‖S_inv i j - S⁻¹ i j‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d := by
  obtain ⟨hdet_ne, hnatAbs, hInvRep⟩ :=
    q1_integer_adjugate_representation H M S hH hRep hleft hright
  obtain ⟨hdet_eq, _⟩ := q1_integer_schur_inverse_value H M d
  dsimp only at hdet_ne hnatAbs hInvRep hdet_eq ⊢
  let A := q1IntegerAdjugateScan M
  let I := q1IntegerSchurInverseScan H M d
  let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => (((I.entries i j : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
  have hI_det : I.determinant ≠ 0 := by rw [hdet_eq]; exact hdet_ne
  have hentry_err (i j : Fin 3) : ‖S_inv i j - S⁻¹ i j‖ ≤ 1 / (2 : ℝ) ^ d := by
    have hij := congr_arg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X i j) hInvRep
    change ((H : ℂ) / (A.determinant : ℂ)) * (A.adjugate i j : ℂ) = S⁻¹ i j at hij
    have hround := gaussian_rational_round_error d (inverseEntryFraction H A.determinant (A.adjugate i j))
    rw [← inverse_entry_round H M d i j, signed_div_real_eq H A.determinant (A.adjugate i j) hdet_ne] at hround
    have hS_ij : S⁻¹ i j = ((((H : ℝ) / (A.determinant : ℝ)) * (A.adjugate i j : ℝ) : ℝ) : ℂ) := by
      rw [← hij]
      push_cast
      ring
    change ‖(((I.entries i j : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ) - S⁻¹ i j‖ ≤ 1 / (2 : ℝ) ^ d
    rw [hS_ij, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hround
  have hmat_err : ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d := by
    have h := fin3_l2_norm_le_of_entry (S_inv - S⁻¹) (1 / (2 : ℝ) ^ d) (by positivity) hentry_err
    simpa only [mul_one_div] using h
  exact ⟨hI_det, hentry_err, hmat_err⟩

/-- When `‖S⁻¹‖ ≤ 1`, the downward signed quotients stay in `[-2^d, 2^d]` with word size `≤ d + 1`. -/
theorem q1_integer_schur_inverse_bounds (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (d : ℕ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) (hnorm : ‖S⁻¹‖ ≤ 1) :
    let I := q1IntegerSchurInverseScan H M d
    (∀ i j, -(2 : ℤ) ^ d ≤ I.entries i j ∧ I.entries i j ≤ (2 : ℤ) ^ d) ∧
      ∀ i j, (I.entries i j).natAbs.size ≤ d + 1 := by
  obtain ⟨hdet_ne, _, hInvRep⟩ :=
    q1_integer_adjugate_representation H M S hH hRep hleft hright
  dsimp only at hdet_ne hInvRep ⊢
  let A := q1IntegerAdjugateScan M
  let I := q1IntegerSchurInverseScan H M d
  have hbounds (i j : Fin 3) : -(2 : ℤ) ^ d ≤ I.entries i j ∧ I.entries i j ≤ (2 : ℤ) ^ d := by
    have hij := congr_arg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X i j) hInvRep
    change ((H : ℂ) / (A.determinant : ℂ)) * (A.adjugate i j : ℂ) = S⁻¹ i j at hij
    have hS_ij : S⁻¹ i j = ((((H : ℝ) / (A.determinant : ℝ)) * (A.adjugate i j : ℝ) : ℝ) : ℂ) := by
      rw [← hij]; push_cast; ring
    have hentry_le : ‖S⁻¹ i j‖ ≤ 1 := (fin3_entry_norm_le_l2 S⁻¹ i j).trans hnorm
    rw [hS_ij, Complex.norm_real, Real.norm_eq_abs] at hentry_le
    let q := inverseEntryFraction H A.determinant (A.adjugate i j)
    have hq_eq : (q : ℝ) = ((H : ℝ) / (A.determinant : ℝ)) * (A.adjugate i j : ℝ) :=
      signed_div_real_eq H A.determinant (A.adjugate i j) hdet_ne
    rw [← hq_eq] at hentry_le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hentry_le
    have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [inverse_entry_round H M d i j, gaussian_rational_round_eq_floor]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      have h := mul_le_mul_of_nonneg_left hlo hp.le
      nlinarith only [h]
    · have hf := Int.floor_le ((2 : ℝ) ^ d * (q : ℝ))
      have h := mul_le_mul_of_nonneg_left hhi hp.le
      have hb : (Int.floor ((2 : ℝ) ^ d * (q : ℝ)) : ℝ) ≤ (2 : ℝ) ^ d := by
        nlinarith only [hf, h]
      exact_mod_cast hb
  refine ⟨hbounds, ?_⟩
  intro i j
  have hb := hbounds i j
  have hi : |I.entries i j| ≤ (2 : ℤ) ^ d := abs_le.mpr hb
  have hn : (I.entries i j).natAbs ≤ 2 ^ d := by
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  apply Nat.size_le.mpr
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  have hg : (2 : ℕ) ^ d < 2 ^ (d + 1) := by
    rw [pow_succ]
    omega
  exact hn.trans_lt hg

/-- Generic word-length envelope of the finite signed-quotient inverse entries. -/
theorem q1_integer_schur_inverse_words (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (d L_H L : ℕ) (hH : H.natAbs.size ≤ L_H)
    (hM : ∀ i j, (M i j).natAbs.size ≤ L) :
    let I := q1IntegerSchurInverseScan H M d
    I.determinant.natAbs.size ≤ 3 * L + 3 ∧
      ∀ i j, (I.entries i j).natAbs.size ≤ d + L_H + 2 * L + 2 := by
  obtain ⟨hdet_eq, hentries⟩ := q1_integer_schur_inverse_value H M d
  obtain ⟨hw_det, hw_adj⟩ := q1_integer_adjugate_words M L hM
  dsimp only at hdet_eq hentries hw_det hw_adj ⊢
  refine ⟨by rw [hdet_eq]; exact hw_det, ?_⟩
  intro i j
  let A := q1IntegerAdjugateScan M
  let signedH : ℤ := if 0 ≤ A.determinant then H else -H
  have hs_pow : ((2 : ℤ) ^ d).natAbs.size ≤ d + 1 := by
    simp [Int.natAbs_pow, Nat.size_pow]
  have hs_signedH : signedH.natAbs.size ≤ L_H := by
    dsimp [signedH]
    split_ifs <;> simpa [Int.natAbs_neg] using hH
  have hs_scaledH : ((2 : ℤ) ^ d * signedH).natAbs.size ≤ d + 1 + L_H :=
    gaussian_integer_mul_bits ((2 : ℤ) ^ d) signedH (d + 1) L_H hs_pow hs_signedH
  have hs_num : (((2 : ℤ) ^ d * signedH) * A.adjugate i j).natAbs.size ≤ d + L_H + 2 * L + 2 := by
    have h := gaussian_integer_mul_bits ((2 : ℤ) ^ d * signedH) (A.adjugate i j)
      (d + 1 + L_H) (2 * L + 1) hs_scaledH (hw_adj i j)
    omega
  rw [hentries i j]
  by_cases hdiv : A.determinant.natAbs = 0
  · rw [hdiv]; simp
  · exact gaussian_integer_div_bits _ A.determinant.natAbs (d + L_H + 2 * L + 2)
      (Nat.pos_of_ne_zero hdiv) hs_num

private theorem inverse_entry_scan_fee (scaledH : ℤ) (divisor : ℕ) (c : ℤ) (W : ℕ)
    (hW : 2 ≤ W) (hscaled : scaledH.natAbs.size ≤ 2 * W)
    (hdiv : divisor.size ≤ 3 * W) (hc : c.natAbs.size ≤ 2 * W) :
    (q1IntegerInverseEntryScan scaledH divisor c).charge ≤ 12288 * W ^ 2 := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : W ≤ W ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 2)
  have hnum_bits : (scaledH * c).natAbs.size ≤ 4 * W := by
    have h := gaussian_integer_mul_bits scaledH c (2 * W) (2 * W) hscaled hc
    omega
  have hquo_bits : ((scaledH * c) / (divisor : ℤ)).natAbs.size ≤ 4 * W := by
    by_cases hD : divisor = 0
    · subst divisor; simp
    · exact gaussian_integer_div_bits (scaledH * c) divisor (4 * W) (Nat.pos_of_ne_zero hD) hnum_bits
  have hs_mul : scaledH.natAbs.size + c.natAbs.size + 2 ≤ 5 * W := by omega
  have hmul := (gaussian_scan_int_mul_charge scaledH c).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_mul 2))
  have hs_div : (gaussianScanIntMul scaledH c).value.natAbs.size + divisor.size + 2 ≤ 8 * W := by
    rw [gaussian_scan_int_mul_value]
    omega
  have hdiv_c := (gaussian_scan_int_div_charge (gaussianScanIntMul scaledH c).value divisor).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_div 2))
  have hcopy : (gaussianScanIntDiv (gaussianScanIntMul scaledH c).value divisor).value.natAbs.size + 1 ≤ 5 * W := by
    rw [gaussian_scan_int_div_value, gaussian_scan_int_mul_value]
    omega
  dsimp only [q1IntegerInverseEntryScan]
  nlinarith only [hmul, hdiv_c, hcopy, hW2]

/-- Complete scan fee of the adjugate, scaling, nine signed divisions, and output copies. -/
theorem q1_integer_schur_inverse_charge (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (d L_H L : ℕ) (hH : H.natAbs.size ≤ L_H)
    (hM : ∀ i j, (M i j).natAbs.size ≤ L) :
    (q1IntegerSchurInverseScan H M d).charge ≤ 1048576 * (d + L_H + L + 8) ^ 2 := by
  let W := d + L_H + L + 8
  have hW : 8 ≤ W := by dsimp [W]; omega
  have hW1 : 1 ≤ W := by omega
  have hW2_le : 2 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 2)
  obtain ⟨hw_det, hw_adj⟩ := q1_integer_adjugate_words M L hM
  have hadj_charge : (q1IntegerAdjugateScan M).charge ≤ 65536 * W ^ 2 := by
    have h1 := q1_integer_adjugate_charge M L hM
    have hstep : L + 4 ≤ W := by dsimp [W]; omega
    exact h1.trans (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hstep 2))
  have hd_size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpow_charge : (gaussianScanNatPow2 d).charge +
      (gaussianScanNatCast (gaussianScanNatPow2 d).value).charge ≤ 4 * W := by
    dsimp [gaussianScanNatPow2, gaussianScanNatCast]
    rw [Nat.one_shiftLeft, Nat.size_pow]
    dsimp [W]
    omega
  have hneg_charge : (gaussianScanIntNeg H).charge ≤ 4 * W := by
    dsimp [gaussianScanIntNeg, W]
    omega
  let A := q1IntegerAdjugateScan M
  let signedH : ℤ := if 0 ≤ A.determinant then H else (gaussianScanIntNeg H).value
  have hsignedH_bits : signedH.natAbs.size ≤ L_H := by
    dsimp [signedH, gaussianScanIntNeg]
    split_ifs <;> simpa [Int.natAbs_neg] using hH
  have hscale_bits : (gaussianScanNatCast (gaussianScanNatPow2 d).value).value.natAbs.size ≤ d + 1 := by
    dsimp [gaussianScanNatCast]
    rw [gaussian_scan_pow2_value]
    simp [Nat.size_pow]
  have hs_scaled : (gaussianScanNatCast (gaussianScanNatPow2 d).value).value.natAbs.size +
      signedH.natAbs.size + 2 ≤ 2 * W := by
    dsimp [W]; omega
  have hscaled_charge := (gaussian_scan_int_mul_charge
      (gaussianScanNatCast (gaussianScanNatPow2 d).value).value signedH).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_scaled 2))
  have hscaled_bits : (gaussianScanIntMul (gaussianScanNatCast (gaussianScanNatPow2 d).value).value signedH).value.natAbs.size ≤ 2 * W := by
    rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits
      (gaussianScanNatCast (gaussianScanNatPow2 d).value).value signedH (d + 1) L_H hscale_bits hsignedH_bits
    dsimp [W]; omega
  have hsetup : H.natAbs.size + A.determinant.natAbs.size + 2 ≤ 4 * W := by
    dsimp [A, W] at hw_det ⊢
    omega
  have hentry_each (i j : Fin 3) :
      (q1IntegerInverseEntryScan
        (gaussianScanIntMul (gaussianScanNatCast (gaussianScanNatPow2 d).value).value signedH).value
        A.determinant.natAbs (A.adjugate i j)).charge ≤ 12288 * W ^ 2 := by
    apply inverse_entry_scan_fee _ _ _ W hW2_le hscaled_bits
    · dsimp [A, W] at hw_det ⊢; omega
    · have h := hw_adj i j; dsimp [A, W] at h ⊢; omega
  have hentries_sum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (q1IntegerInverseEntryScan
          (gaussianScanIntMul (gaussianScanNatCast (gaussianScanNatPow2 d).value).value signedH).value
          A.determinant.natAbs (A.adjugate i j)).charge) ≤ 9 * (12288 * W ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (12288 * W ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry_each i j))
      _ = 9 * (12288 * W ^ 2) := by simp only [Fin.sum_univ_three]; ring
  dsimp only [q1IntegerSchurInverseScan]
  dsimp only [A, signedH, W] at hadj_charge hpow_charge hneg_charge hscaled_charge hsetup hentries_sum hW_sq ⊢
  nlinarith only [hadj_charge, hpow_charge, hneg_charge, hscaled_charge, hsetup, hentries_sum, hW_sq]

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator

/-- Actual non-zero frequency pairs obtain a complete finite-precision Schur inverse certificate. -/
theorem q1_angle_schur_inverse_scan (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let I := q1AngleSchurInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((I.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    I.determinant ≠ 0 ∧
      (∀ i k, -(2 : ℤ) ^ d ≤ I.entries i k ∧ I.entries i k ≤ (2 : ℤ) ^ d) ∧
      (∀ i k, (I.entries i k).natAbs.size ≤ d + 1) ∧
      (∀ i k, ‖S_inv i k - S⁻¹ i k‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d ∧
      ‖S_inv‖ ≤ (1 / 3 : ℝ) + 3 / (2 : ℝ) ^ d ∧
      I.charge ≤ 67108864 * (q + d + 8) ^ 2 := by
  let q := 2 * N.size + B + 7
  obtain ⟨hH, hRep, hwH, hwM, _, hleft, hright, hnorm⟩ := q1_angle_schur_matrix N j l hne B
  let R := q1AngleSchurMatrixScan N j l B
  let I := q1AngleSchurInverseScan N j l B d
  let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i k => (((I.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
  have hnorm1 : ‖(Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock
      ((q1AngleTNumerator N j q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleTNumerator N l q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleRNumerator N j q q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleRNumerator N l q q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleSNumerator N j q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleSNumerator N l q q q q : ℝ) / (2 : ℝ) ^ q))⁻¹‖ ≤ 1 := by
    linarith [hnorm]
  obtain ⟨hErr_det, hErr_entry, hErr_mat⟩ :=
    q1_integer_schur_inverse_error R.denominator R.entries _ d hH hRep hleft hright
  have hBnd := q1_integer_schur_inverse_bounds R.denominator R.entries _ d hH hRep hleft hright hnorm1
  have hFee := q1_integer_schur_inverse_charge R.denominator R.entries d (4 * q + 3) (4 * q + 9) hwH hwM
  dsimp only at hBnd
  have hS_inv_norm : ‖S_inv‖ ≤ (1 / 3 : ℝ) + 3 / (2 : ℝ) ^ d := by
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock
      ((q1AngleTNumerator N j q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleTNumerator N l q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleRNumerator N j q q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleRNumerator N l q q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleSNumerator N j q q q q : ℝ) / (2 : ℝ) ^ q)
      ((q1AngleSNumerator N l q q q q : ℝ) / (2 : ℝ) ^ q)
    change ‖S⁻¹‖ ≤ (1 / 3 : ℝ) at hnorm
    change ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d at hErr_mat
    have htri : ‖S_inv‖ ≤ ‖S⁻¹‖ + ‖S_inv - S⁻¹‖ := by
      simpa only [add_sub_cancel] using norm_add_le S⁻¹ (S_inv - S⁻¹)
    linarith [htri, hnorm, hErr_mat]
  have hcharge : I.charge ≤ 67108864 * (q + d + 8) ^ 2 := by
    change (q1IntegerSchurInverseScan R.denominator R.entries d).charge ≤ _
    have hstep : d + (4 * q + 3) + (4 * q + 9) + 8 ≤ 8 * (q + d + 8) := by omega
    have hpow := Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hstep 2)
    have htotal := hFee.trans hpow
    convert htotal using 1
    ring
  exact ⟨hErr_det, hBnd.1, hBnd.2, hErr_entry, hErr_mat, hS_inv_norm, hcharge⟩

end

end QuantumAlgorithmResearch.RitzQuantumAccess
