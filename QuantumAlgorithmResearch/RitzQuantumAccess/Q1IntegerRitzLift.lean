import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLiftData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterScan
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer 4x3 Ritz lift, operator norm, and 4x4 joint correction perturbation

This module proves the value, representation, word-length, and scan-fee bounds
of `q1IntegerRitzLiftScan`, together with the parameterized lift Gram identity,
the operator norm bound `‖q1RitzLiftBlock t₁ t₂ r₁ r₂‖ ^ 2 ≤ 5`, and the 4x4
joint correction perturbation bound `‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ ≤ 15 / 2^d`
over actual non-zero frequency pairs.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem q1_integer_ritz_lift_value (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ) :
    let Q := (2 : ℤ) ^ q
    let P := p₁ + p₂
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    L.denominator = Q * P ∧
      ∀ i j, L.entries i j =
        if i = (0, 0) then (![-(p₂ * n₂), -(p₁ * n₁), 0] j)
        else if i = q1DetailIndex j then Q * P else 0 := by
  refine ⟨?_, ?_⟩
  · simp only [q1IntegerRitzLiftScan, gaussianScanNatCast, gaussianScanIntAdd,
      gaussian_scan_pow2_value, gaussian_scan_int_mul_value, Nat.cast_pow, Nat.cast_ofNat]
  · intro i j
    simp only [q1IntegerRitzLiftScan, gaussianScanNatCast, gaussianScanIntAdd,
      gaussianScanIntNeg, gaussian_scan_pow2_value, gaussian_scan_int_mul_value,
      Nat.cast_pow, Nat.cast_ofNat]

private theorem lift_ratio_complex (x y : ℤ) :
    (1 / (y : ℂ)) * (x : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by
  push_cast
  ring

theorem q1_integer_ritz_lift_representation (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ)
    (hP : 0 < p₁ + p₂) :
    let Q := (2 : ℝ) ^ q
    let J := q1RitzLiftBlock ((p₁ : ℝ) / Q) ((p₂ : ℝ) / Q) ((n₁ : ℝ) / Q) ((n₂ : ℝ) / Q)
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    0 < L.denominator ∧
      (1 / (L.denominator : ℂ)) • (fun i j => (L.entries i j : ℂ)) = J := by
  obtain ⟨hK, hE⟩ := q1_integer_ritz_lift_value p₁ p₂ n₁ n₂ q
  dsimp only at hK hE ⊢
  have hQz : (0 : ℤ) < (2 : ℤ) ^ q := by positivity
  have hK_pos : 0 < (q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).denominator := by
    rw [hK]; exact mul_pos hQz hP
  refine ⟨hK_pos, ?_⟩
  ext i j
  change (1 / ((q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).denominator : ℂ)) *
    ((q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).entries i j : ℂ) = _
  rw [lift_ratio_complex, hK, hE i j]
  have hQr : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hPr : (0 : ℝ) < (p₁ : ℝ) + (p₂ : ℝ) := by exact_mod_cast hP
  have hT : (p₁ : ℝ) / (2 : ℝ) ^ q + (p₂ : ℝ) / (2 : ℝ) ^ q ≠ 0 := by
    rw [← add_div]; exact (div_pos hPr hQr).ne'
  by_cases hi0 : i = (0, 0)
  · subst hi0
    fin_cases j
    · dsimp [q1RitzLiftBlock, q1CouplingRow]
      rw [← Complex.ofReal_neg]
      congr 1
      push_cast
      field_simp [hQr.ne', hPr.ne', hT]
    · dsimp [q1RitzLiftBlock, q1CouplingRow]
      rw [← Complex.ofReal_neg]
      congr 1
      push_cast
      field_simp [hQr.ne', hPr.ne', hT]
    · dsimp [q1RitzLiftBlock, q1CouplingRow]
      push_cast; ring
  · simp only [q1RitzLiftBlock, if_neg hi0]
    by_cases hid : i = q1DetailIndex j
    · simp only [if_pos hid]
      rw [← Complex.ofReal_one]
      congr 1
      push_cast
      field_simp [hQr.ne', hPr.ne']
    · simp only [if_neg hid]
      push_cast; ring

private theorem lift_int_word {x : ℤ} (e : ℕ) (hx : |x| < (2 : ℤ) ^ e) :
    x.natAbs.size ≤ e := by
  apply Nat.size_le.mpr
  rw [← Int.natCast_natAbs] at hx
  exact_mod_cast hx

theorem q1_integer_ritz_lift_words_and_charge (p₁ p₂ n₁ n₂ : ℤ) (q : ℕ)
    (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3 * (2 : ℤ) ^ q) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3 * (2 : ℤ) ^ q)
    (hn₁ : |n₁| ≤ 2 * (2 : ℤ) ^ q) (hn₂ : |n₂| ≤ 2 * (2 : ℤ) ^ q) :
    let L := q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q
    L.denominator.natAbs.size ≤ 2 * q + 3 ∧
      (∀ i j, (L.entries i j).natAbs.size ≤ 2 * q + 3) ∧
      L.charge ≤ 65536 * (q + 8) ^ 2 := by
  let Q := (2 : ℤ) ^ q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ2 : 0 < Q ^ 2 := pow_pos hQ 2
  have hp₁a : |p₁| ≤ 3 * Q := by rw [abs_of_nonneg hp₁.1]; exact hp₁.2
  have hp₂a : |p₂| ≤ 3 * Q := by rw [abs_of_nonneg hp₂.1]; exact hp₂.2
  have hK_abs : |Q * (p₁ + p₂)| ≤ 6 * Q ^ 2 := by
    rw [abs_mul, abs_of_pos hQ, abs_of_nonneg (by linarith [hp₁.1, hp₂.1])]
    nlinarith only [hp₁.2, hp₂.2, hQ]
  have hpn₁_abs : |-(p₁ * n₁)| ≤ 6 * Q ^ 2 := by
    rw [abs_neg, abs_mul]
    have h := mul_le_mul hp₁a hn₁ (abs_nonneg n₁) (by linarith [hQ])
    nlinarith only [h]
  have hpn₂_abs : |-(p₂ * n₂)| ≤ 6 * Q ^ 2 := by
    rw [abs_neg, abs_mul]
    have h := mul_le_mul hp₂a hn₂ (abs_nonneg n₂) (by linarith [hQ])
    nlinarith only [h]
  have he2 : (2 : ℤ) ^ (2 * q + 3) = 8 * Q ^ 2 := by
    dsimp [Q]
    rw [pow_add, show 2 * q = q * 2 by omega, pow_mul]
    norm_num; ring
  have hw_bound (x : ℤ) (hx : |x| ≤ 6 * Q ^ 2) : x.natAbs.size ≤ 2 * q + 3 := by
    apply lift_int_word
    rw [he2]; nlinarith only [hx, hQ2]
  obtain ⟨hK_val, hE_val⟩ := q1_integer_ritz_lift_value p₁ p₂ n₁ n₂ q
  dsimp only at hK_val hE_val ⊢
  have hwK : (q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).denominator.natAbs.size ≤ 2 * q + 3 := by
    rw [hK_val]; exact hw_bound _ hK_abs
  have hwE (i : Fin 2 × Fin 2) (j : Fin 3) :
      ((q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).entries i j).natAbs.size ≤ 2 * q + 3 := by
    rw [hE_val i j]
    split_ifs with h0 hd
    · fin_cases j
      · exact hw_bound _ hpn₂_abs
      · exact hw_bound _ hpn₁_abs
      · simp
    · exact hw_bound _ hK_abs
    · simp
  refine ⟨hwK, hwE, ?_⟩
  let W := q + 8
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left W hW1
  have he1 : (2 : ℤ) ^ (q + 2) = 4 * Q := by dsimp [Q]; rw [pow_add]; norm_num; ring
  have hwp₁ : p₁.natAbs.size ≤ q + 2 := by
    apply lift_int_word; rw [he1]; nlinarith only [hp₁a, hQ]
  have hwp₂ : p₂.natAbs.size ≤ q + 2 := by
    apply lift_int_word; rw [he1]; nlinarith only [hp₂a, hQ]
  have hwn₁ : n₁.natAbs.size ≤ q + 2 := by
    apply lift_int_word; rw [he1]; nlinarith only [hn₁, hQ]
  have hwn₂ : n₂.natAbs.size ≤ q + 2 := by
    apply lift_int_word; rw [he1]; nlinarith only [hn₂, hQ]
  have hqS : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  let inputs := p₁.natAbs.size + p₂.natAbs.size + n₁.natAbs.size + n₂.natAbs.size + 4
  let power := gaussianScanNatPow2 q
  let Q_scan := gaussianScanNatCast power.value
  let P := gaussianScanIntAdd p₁ p₂
  let K := gaussianScanIntMul Q_scan.value P.value
  let pn₂ := gaussianScanIntMul p₂ n₂
  let c₀ := gaussianScanIntNeg pn₂.value
  let pn₁ := gaussianScanIntMul p₁ n₁
  let c₁ := gaussianScanIntNeg pn₁.value
  let entries := (q1IntegerRitzLiftScan p₁ p₂ n₁ n₂ q).entries
  let copies := K.value.natAbs.size + 1 +
    ∑ i : Fin 2 × Fin 2, ∑ j : Fin 3, ((entries i j).natAbs.size + 1)
  have hpow_bits : power.value.size = q + 1 := by
    dsimp [power]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hQ_bits : Q_scan.value.natAbs.size ≤ q + 1 := by
    dsimp [Q_scan, gaussianScanNatCast]; omega
  have hP_bits : P.value.natAbs.size ≤ q + 3 :=
    (gaussian_integer_add_bits p₁ p₂ (q + 2) (q + 2) hwp₁ hwp₂).trans (by omega)
  have hs_K : Q_scan.value.natAbs.size + P.value.natAbs.size + 2 ≤ 3 * W := by dsimp [W]; omega
  have hf_K : K.charge ≤ (128 * 3 ^ 2) * W ^ 2 := by
    calc
      K.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge Q_scan.value P.value).trans
          (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_K 2))
      _ = (128 * 3 ^ 2) * W ^ 2 := by ring
  have hs_pn₂ : p₂.natAbs.size + n₂.natAbs.size + 2 ≤ 3 * W := by dsimp [W]; omega
  have hf_pn₂ : pn₂.charge ≤ (128 * 3 ^ 2) * W ^ 2 := by
    calc
      pn₂.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge p₂ n₂).trans
          (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_pn₂ 2))
      _ = (128 * 3 ^ 2) * W ^ 2 := by ring
  have hs_pn₁ : p₁.natAbs.size + n₁.natAbs.size + 2 ≤ 3 * W := by dsimp [W]; omega
  have hf_pn₁ : pn₁.charge ≤ (128 * 3 ^ 2) * W ^ 2 := by
    calc
      pn₁.charge ≤ 128 * (3 * W) ^ 2 :=
        (gaussian_scan_int_mul_charge p₁ n₁).trans
          (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs_pn₁ 2))
      _ = (128 * 3 ^ 2) * W ^ 2 := by ring
  have hpn₂_bits : pn₂.value.natAbs.size ≤ 2 * q + 4 := by
    dsimp [pn₂]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits p₂ n₂ (q + 2) (q + 2) hwp₂ hwn₂; omega
  have hpn₁_bits : pn₁.value.natAbs.size ≤ 2 * q + 4 := by
    dsimp [pn₁]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits p₁ n₁ (q + 2) (q + 2) hwp₁ hwn₁; omega
  have hcopies : copies ≤ 32 * W := by
    have hsum : (∑ i : Fin 2 × Fin 2, ∑ j : Fin 3, ((entries i j).natAbs.size + 1)) ≤ 12 * (2 * q + 4) := by
      calc
        _ ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 3, (2 * q + 3 + 1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hwE i j) 1))
        _ = 12 * (2 * q + 4) := by
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    have hK_size : K.value.natAbs.size ≤ 2 * q + 3 := hwK
    dsimp [copies, W]; omega
  have hlinear : inputs + power.charge + Q_scan.charge + P.charge +
      c₀.charge + c₁.charge + copies ≤ 128 * W := by
    have c_Q : Q_scan.charge = power.value.size + 1 := rfl
    have c_P : P.charge = 4 * (p₁.natAbs.size + p₂.natAbs.size + 2) := rfl
    rw [c_Q, c_P, hpow_bits]
    dsimp only [inputs, power, c₀, c₁, gaussianScanNatPow2, gaussianScanIntNeg, W]
    omega
  have hlinear2 : inputs + power.charge + Q_scan.charge + P.charge +
      c₀.charge + c₁.charge + copies ≤ 128 * W ^ 2 :=
    hlinear.trans (Nat.mul_le_mul_left 128 hW2)
  change inputs + power.charge + Q_scan.charge + P.charge + K.charge +
    pn₂.charge + c₀.charge + pn₁.charge + c₁.charge + copies ≤ 65536 * W ^ 2
  omega

private theorem q1_row_norm_sq' (C : Matrix (Fin 1) (Fin 3) ℂ) (a b : ℝ)
    (hC : C = fun _ => ![(a : ℂ), (b : ℂ), 0]) :
    ‖C‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hCC : C * Cᴴ = (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.smul_apply, pow_two]
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self Cᴴ
  rw [Matrix.conjTranspose_conjTranspose, hCC, norm_smul, CStarRing.norm_one,
    mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    Matrix.l2_opNorm_conjTranspose] at hnorm
  nlinarith only [hnorm]

private theorem q1_ritz_lift_block_gram (t₁ t₂ r₁ r₂ : ℝ) :
    (q1RitzLiftBlock t₁ t₂ r₁ r₂)ᴴ * q1RitzLiftBlock t₁ t₂ r₁ r₂ =
      1 + (q1CouplingRow t₁ t₂ r₁ r₂)ᴴ * q1CouplingRow t₁ t₂ r₁ r₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, q1RitzLiftBlock, q1DetailIndex,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem q1_ritz_lift_block_norm_and_perturbation (t₁ t₂ r₁ r₂ : ℝ)
    (S_inv S_true_inv : Matrix (Fin 3) (Fin 3) ℂ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    ‖J‖ ^ 2 ≤ 5 ∧
      ‖J * S_inv * Jᴴ - J * S_true_inv * Jᴴ‖ ≤ 5 * ‖S_inv - S_true_inv‖ := by
  let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
  let T := t₁ + t₂
  have hr₁_sq : r₁ ^ 2 ≤ 4 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hr₁; nlinarith
  have hr₂_sq : r₂ ^ 2 ≤ 4 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hr₂; nlinarith
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hsum_sq : t₁ ^ 2 + t₂ ^ 2 ≤ T ^ 2 := by
    dsimp [T]; nlinarith [mul_nonneg ht₁ ht₂]
  have hc_bound : (t₂ * r₂ / T) ^ 2 + (t₁ * r₁ / T) ^ 2 ≤ 4 := by
    rw [div_pow, div_pow, ← add_div]
    apply (div_le_iff₀ hT_sq).mpr
    have h1 : (t₂ * r₂) ^ 2 ≤ 4 * t₂ ^ 2 := by
      have ht₂2 : 0 ≤ t₂ ^ 2 := sq_nonneg t₂
      nlinarith [mul_le_mul_of_nonneg_left hr₂_sq ht₂2]
    have h2 : (t₁ * r₁) ^ 2 ≤ 4 * t₁ ^ 2 := by
      have ht₁2 : 0 ≤ t₁ ^ 2 := sq_nonneg t₁
      nlinarith [mul_le_mul_of_nonneg_left hr₁_sq ht₁2]
    nlinarith [h1, h2, hsum_sq]
  have hC_norm : ‖q1CouplingRow t₁ t₂ r₁ r₂‖ ^ 2 ≤ 4 := by
    rw [q1_row_norm_sq' (q1CouplingRow t₁ t₂ r₁ r₂) _ _ rfl]
    exact hc_bound
  have hJ_sq : ‖J‖ ^ 2 ≤ 5 := by
    calc
      ‖J‖ ^ 2 = ‖Jᴴ * J‖ := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ = ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) +
          (q1CouplingRow t₁ t₂ r₁ r₂)ᴴ * q1CouplingRow t₁ t₂ r₁ r₂‖ := by
        rw [q1_ritz_lift_block_gram]
      _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ +
          ‖(q1CouplingRow t₁ t₂ r₁ r₂)ᴴ * q1CouplingRow t₁ t₂ r₁ r₂‖ := norm_add_le _ _
      _ = 1 + ‖q1CouplingRow t₁ t₂ r₁ r₂‖ ^ 2 := by
        rw [CStarRing.norm_one, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ ≤ 5 := by linarith
  refine ⟨hJ_sq, ?_⟩
  have hdiff : J * S_inv * Jᴴ - J * S_true_inv * Jᴴ = J * (S_inv - S_true_inv) * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  have hmul1 : ‖J * (S_inv - S_true_inv) * Jᴴ‖ ≤ ‖J * (S_inv - S_true_inv)‖ * ‖Jᴴ‖ :=
    Matrix.l2_opNorm_mul _ _
  have hmul2 : ‖J * (S_inv - S_true_inv)‖ ≤ ‖J‖ * ‖S_inv - S_true_inv‖ :=
    Matrix.l2_opNorm_mul _ _
  rw [Matrix.l2_opNorm_conjTranspose] at hmul1
  have hmul3 : ‖J * (S_inv - S_true_inv) * Jᴴ‖ ≤ ‖J‖ ^ 2 * ‖S_inv - S_true_inv‖ := by
    have h := hmul1.trans (mul_le_mul_of_nonneg_right hmul2 (norm_nonneg J))
    nlinarith
  have h5 : ‖J‖ ^ 2 * ‖S_inv - S_true_inv‖ ≤ 5 * ‖S_inv - S_true_inv‖ :=
    mul_le_mul_of_nonneg_right hJ_sq (norm_nonneg _)
  exact hmul3.trans h5

private theorem decoded_interval_int' (x : ℤ) (q : ℕ) (a b : ℤ)
    (hx : (a : ℝ) ≤ (x : ℝ) / (2 : ℝ) ^ q ∧ (x : ℝ) / (2 : ℝ) ^ q ≤ (b : ℝ)) :
    a * (2 : ℤ) ^ q ≤ x ∧ x ≤ b * (2 : ℤ) ^ q := by
  have hQ : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hlo := (le_div_iff₀ hQ).mp hx.1
  have hhi := (div_le_iff₀ hQ).mp hx.2
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1IntegerRitzLiftScan q1AnglePipelineInverseScan Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock q1RitzLiftBlock

theorem q1_angle_ritz_lift_and_correction (N : ℕ) [NeZero N] (j l : Fin N)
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
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let L := q1AngleRitzLiftScan N j l B
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((P.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    0 < L.denominator ∧
      (1 / (L.denominator : ℂ)) • (fun i k => (L.entries i k : ℂ)) = J ∧
      L.denominator.natAbs.size ≤ 2 * q + 3 ∧
      (∀ i k, (L.entries i k).natAbs.size ≤ 2 * q + 3) ∧
      L.charge ≤ 65536 * (q + 8) ^ 2 ∧
      ‖J‖ ^ 2 ≤ 5 ∧
      ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d ∧
      ‖J * S⁻¹ * Jᴴ‖ ≤ (5 / 3 : ℝ) ∧
      ‖J * S_inv * Jᴴ‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d := by
  let q := 2 * N.size + B + 7
  let Q := (2 : ℝ) ^ q
  let p₁ := q1AngleTNumerator N j q q q q
  let p₂ := q1AngleTNumerator N l q q q q
  let n₁ := q1AngleRNumerator N j q q q q q
  let n₂ := q1AngleRNumerator N l q q q q q
  let t₁ := (p₁ : ℝ) / Q
  let t₂ := (p₂ : ℝ) / Q
  let r₁ := (n₁ : ℝ) / Q
  let r₂ := (n₂ : ℝ) / Q
  let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
  let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
  let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
  let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
  let P := q1AnglePipelineInverseScan N j l B d
  let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i k => (((P.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
  have hQ : (0 : ℝ) < Q := by dsimp [Q]; positivity
  have ht₁_b := q1_angle_t_bounds N j q q q q
  have ht₂_b := q1_angle_t_bounds N l q q q q
  have hr₁_b := q1_angle_r_bounds N j q q q q q
  have hr₂_b := q1_angle_r_bounds N l q q q q q
  have hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 3 * (2 : ℤ) ^ q := by
    simpa only [zero_mul] using decoded_interval_int' p₁ q 0 3
      (by simpa only [Int.cast_zero, Int.cast_ofNat] using ht₁_b)
  have hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 3 * (2 : ℤ) ^ q := by
    simpa only [zero_mul] using decoded_interval_int' p₂ q 0 3
      (by simpa only [Int.cast_zero, Int.cast_ofNat] using ht₂_b)
  have hn₁ : |n₁| ≤ 2 * (2 : ℤ) ^ q := by
    rw [abs_le]
    simpa only [neg_mul] using decoded_interval_int' n₁ q (-2) 2
      (by simpa only [Int.cast_neg, Int.cast_ofNat] using hr₁_b)
  have hn₂ : |n₂| ≤ 2 * (2 : ℤ) ^ q := by
    rw [abs_le]
    simpa only [neg_mul] using decoded_interval_int' n₂ q (-2) 2
      (by simpa only [Int.cast_neg, Int.cast_ofNat] using hr₂_b)
  have hgap := (q1_angle_coarse_ratio_precision N j l hne B).1
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hT : 0 < t₁ + t₂ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / (N : ℝ) ^ 2) hgap
  have hsum_div : 0 < ((p₁ : ℝ) + (p₂ : ℝ)) / Q := by
    rw [add_div]; exact hT
  have hP_pos : 0 < p₁ + p₂ := by
    have h := mul_pos hsum_div hQ
    rw [div_mul_cancel₀ _ hQ.ne'] at h
    exact_mod_cast h
  have hRep := q1_integer_ritz_lift_representation p₁ p₂ n₁ n₂ q hP_pos
  have hWC := q1_integer_ritz_lift_words_and_charge p₁ p₂ n₁ n₂ q hp₁ hp₂ hn₁ hn₂
  have hr₁_abs : |r₁| ≤ 2 := abs_le.mpr hr₁_b
  have hr₂_abs : |r₂| ≤ 2 := abs_le.mpr hr₂_b
  obtain ⟨hJ_sq, hPert⟩ := q1_ritz_lift_block_norm_and_perturbation t₁ t₂ r₁ r₂ S_inv S⁻¹
    ht₁_b.1 ht₂_b.1 hT hr₁_abs hr₂_abs
  obtain ⟨_, _, _, _, _, _, hInv_err, _, _⟩ := q1_angle_pipeline_inverse_scan N j l hne B d
  obtain ⟨_, _, _, _, _, _, _, hS_norm⟩ := q1_angle_schur_matrix N j l hne B
  have hPert15 : ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ ≤ 15 / (2 : ℝ) ^ d := by
    calc
      ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ ≤ 5 * ‖S_inv - S⁻¹‖ := hPert
      _ ≤ 5 * (3 / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_left hInv_err (by norm_num)
      _ = 15 / (2 : ℝ) ^ d := by ring
  have hJSJ_norm : ‖J * S⁻¹ * Jᴴ‖ ≤ (5 / 3 : ℝ) := by
    have hm1 : ‖J * S⁻¹ * Jᴴ‖ ≤ ‖J * S⁻¹‖ * ‖Jᴴ‖ := Matrix.l2_opNorm_mul _ _
    have hm2 : ‖J * S⁻¹‖ ≤ ‖J‖ * ‖S⁻¹‖ := Matrix.l2_opNorm_mul _ _
    rw [Matrix.l2_opNorm_conjTranspose] at hm1
    have hm3 : ‖J * S⁻¹ * Jᴴ‖ ≤ ‖J‖ ^ 2 * ‖S⁻¹‖ := by
      have h := hm1.trans (mul_le_mul_of_nonneg_right hm2 (norm_nonneg J))
      nlinarith
    have hm4 : ‖J‖ ^ 2 * ‖S⁻¹‖ ≤ 5 * (1 / 3 : ℝ) :=
      mul_le_mul hJ_sq hS_norm (norm_nonneg _) (by norm_num)
    linarith
  have hJSinvJ_norm : ‖J * S_inv * Jᴴ‖ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d := by
    calc
      ‖J * S_inv * Jᴴ‖ ≤ ‖J * S⁻¹ * Jᴴ‖ + ‖J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ‖ := by
        simpa only [add_sub_cancel] using norm_add_le (J * S⁻¹ * Jᴴ) (J * S_inv * Jᴴ - J * S⁻¹ * Jᴴ)
      _ ≤ (5 / 3 : ℝ) + 15 / (2 : ℝ) ^ d := add_le_add hJSJ_norm hPert15
  dsimp only [q1AngleRitzLiftScan]
  exact ⟨hRep.1, hRep.2, hWC.1, hWC.2.1, hWC.2.2, hJ_sq, hPert15, hJSJ_norm, hJSinvJ_norm⟩

end

end QuantumAlgorithmResearch.RitzQuantumAccess
