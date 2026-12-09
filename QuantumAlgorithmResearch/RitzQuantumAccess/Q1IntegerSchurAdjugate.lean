import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurAdjugateData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Actual 3x3 integer determinant, adjugate, and non-zero determinant certificate

The fixed-degree binary scan computes all nine 2x2 cofactors and the first-row
determinant expansion of a 3x3 integer matrix `M`, charging every input and
output word copy. When `(1 / H) • M = S` is invertible, the integer determinant
is automatically non-zero (`|δ| ≥ 1`) and `(H / δ) • adj(M) = S⁻¹`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem q1_integer_adjugate_value (M : Matrix (Fin 3) (Fin 3) ℤ) :
    let A := q1IntegerAdjugateScan M
    let c₀₀ := M 1 1 * M 2 2 - M 1 2 * M 2 1
    let c₀₁ := M 1 2 * M 2 0 - M 1 0 * M 2 2
    let c₀₂ := M 1 0 * M 2 1 - M 1 1 * M 2 0
    let c₁₀ := M 0 2 * M 2 1 - M 0 1 * M 2 2
    let c₁₁ := M 0 0 * M 2 2 - M 0 2 * M 2 0
    let c₁₂ := M 0 1 * M 2 0 - M 0 0 * M 2 1
    let c₂₀ := M 0 1 * M 1 2 - M 0 2 * M 1 1
    let c₂₁ := M 0 2 * M 1 0 - M 0 0 * M 1 2
    let c₂₂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
    A.determinant = M 0 0 * c₀₀ + M 0 1 * c₀₁ + M 0 2 * c₀₂ ∧
      A.determinant = M.det ∧
      A.adjugate = !![c₀₀, c₁₀, c₂₀; c₀₁, c₁₁, c₂₁; c₀₂, c₁₂, c₂₂] ∧
      M * A.adjugate = A.determinant • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      A.adjugate * M = A.determinant • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  have hdet : (q1IntegerAdjugateScan M).determinant =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      M 0 1 * (M 1 2 * M 2 0 - M 1 0 * M 2 2) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    simp only [q1IntegerAdjugateScan, gaussianScanIntAdd, gaussianScanIntSub,
      gaussian_scan_int_mul_value]
  have hadj : (q1IntegerAdjugateScan M).adjugate =
      !![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 0 2 * M 2 1 - M 0 1 * M 2 2, M 0 1 * M 1 2 - M 0 2 * M 1 1;
         M 1 2 * M 2 0 - M 1 0 * M 2 2, M 0 0 * M 2 2 - M 0 2 * M 2 0, M 0 2 * M 1 0 - M 0 0 * M 1 2;
         M 1 0 * M 2 1 - M 1 1 * M 2 0, M 0 1 * M 2 0 - M 0 0 * M 2 1, M 0 0 * M 1 1 - M 0 1 * M 1 0] := by
    simp only [q1IntegerAdjugateScan, gaussianScanIntSub, gaussian_scan_int_mul_value]
  refine ⟨hdet, ?_, hadj, ?_, ?_⟩
  · rw [hdet, Matrix.det_fin_three]; ring
  · ext i j
    rw [hadj, hdet]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring
  · ext i j
    rw [hadj, hdet]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring

/-- Invertibility of the represented Schur matrix implies a non-zero integer determinant. -/
theorem q1_integer_adjugate_representation (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hH : 0 < H)
    (hRep : (1 / (H : ℂ)) • (fun i j => (M i j : ℂ)) = S)
    (hleft : S * S⁻¹ = 1) (hright : S⁻¹ * S = 1) :
    let A := q1IntegerAdjugateScan M
    A.determinant ≠ 0 ∧
      1 ≤ A.determinant.natAbs ∧
      ((H : ℂ) / (A.determinant : ℂ)) • (fun i j => (A.adjugate i j : ℂ)) = S⁻¹ := by
  let A := q1IntegerAdjugateScan M
  let MC : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (M i j : ℂ)
  let AC : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (A.adjugate i j : ℂ)
  change (1 / (H : ℂ)) • MC = S at hRep
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hMC_eq : MC = (H : ℂ) • S := by
    rw [← hRep, smul_smul, mul_one_div_cancel hHC, one_smul]
  obtain ⟨_, hdet_eq, _, hmul_int, _⟩ := q1_integer_adjugate_value M
  have hmul_C : MC * AC = (A.determinant : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    have hij := congr_arg (fun X : Matrix (Fin 3) (Fin 3) ℤ => (X i j : ℂ)) hmul_int
    fin_cases i <;> fin_cases j <;>
      simpa [MC, AC, Matrix.mul_apply, Fin.sum_univ_three] using hij
  have hdet_C : (A.determinant : ℂ) = MC.det := by
    have h1 := congr_arg (fun x : ℤ => (x : ℂ)) hdet_eq
    simpa [MC, Matrix.det_fin_three] using h1
  have hS_det : S.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hleft
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdet_ne_C : (A.determinant : ℂ) ≠ 0 := by
    rw [hdet_C, hMC_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 3 hHC) hS_det
  have hdet_ne : A.determinant ≠ 0 := by
    intro h0
    apply hdet_ne_C
    exact_mod_cast h0
  have hnatAbs : 1 ≤ A.determinant.natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr hdet_ne)
  have hAC : AC = ((A.determinant : ℂ) / (H : ℂ)) • S⁻¹ := by
    calc
      AC = 1 * AC := by rw [Matrix.one_mul]
      _ = (S⁻¹ * S) * AC := by rw [hright]
      _ = S⁻¹ * (S * AC) := by rw [Matrix.mul_assoc]
      _ = S⁻¹ * (((1 / (H : ℂ)) • MC) * AC) := by rw [← hRep]
      _ = (1 / (H : ℂ)) • (S⁻¹ * (MC * AC)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = (1 / (H : ℂ)) • (S⁻¹ * ((A.determinant : ℂ) • 1)) := by rw [hmul_C]
      _ = ((A.determinant : ℂ) / (H : ℂ)) • S⁻¹ := by
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, one_div_mul_eq_div]
  have hscalar : ((H : ℂ) / (A.determinant : ℂ)) * ((A.determinant : ℂ) / (H : ℂ)) = 1 := by
    field_simp [hHC, hdet_ne_C]
  have hInv : ((H : ℂ) / (A.determinant : ℂ)) • AC = S⁻¹ := by
    change ((H : ℂ) / (A.determinant : ℂ)) • AC = S⁻¹
    rw [hAC, smul_smul, hscalar, one_smul]
  exact ⟨hdet_ne, hnatAbs, hInv⟩

private theorem adjugate_sub_bits (x y : ℤ) (bx by_ : ℕ)
    (hx : x.natAbs.size ≤ bx) (hy : y.natAbs.size ≤ by_) :
    (x - y).natAbs.size ≤ max bx by_ + 1 := by
  rw [sub_eq_add_neg]
  exact gaussian_integer_add_bits x (-y) bx by_ hx (by simpa only [Int.natAbs_neg] using hy)

private theorem adjugate_cofactor_bits (a b c d : ℤ) (L : ℕ)
    (ha : a.natAbs.size ≤ L) (hb : b.natAbs.size ≤ L)
    (hc : c.natAbs.size ≤ L) (hd : d.natAbs.size ≤ L) :
    (a * b).natAbs.size ≤ 2 * L ∧
      (c * d).natAbs.size ≤ 2 * L ∧
      (a * b - c * d).natAbs.size ≤ 2 * L + 1 := by
  have hab : (a * b).natAbs.size ≤ 2 * L := by
    have h := gaussian_integer_mul_bits a b L L ha hb
    omega
  have hcd : (c * d).natAbs.size ≤ 2 * L := by
    have h := gaussian_integer_mul_bits c d L L hc hd
    omega
  have hsub : (a * b - c * d).natAbs.size ≤ 2 * L + 1 := by
    have h := adjugate_sub_bits (a * b) (c * d) (2 * L) (2 * L) hab hcd
    omega
  exact ⟨hab, hcd, hsub⟩

/-- Fixed-degree cofactors and determinant retain linear word lengths in `L`. -/
theorem q1_integer_adjugate_words (M : Matrix (Fin 3) (Fin 3) ℤ) (L : ℕ)
    (hwords : ∀ i j, (M i j).natAbs.size ≤ L) :
    let A := q1IntegerAdjugateScan M
    A.determinant.natAbs.size ≤ 3 * L + 3 ∧
      ∀ i j, (A.adjugate i j).natAbs.size ≤ 2 * L + 1 := by
  obtain ⟨hdet, _, hadj, _, _⟩ := q1_integer_adjugate_value M
  have hc00 := (adjugate_cofactor_bits (M 1 1) (M 2 2) (M 1 2) (M 2 1) L
    (hwords 1 1) (hwords 2 2) (hwords 1 2) (hwords 2 1)).2.2
  have hc01 := (adjugate_cofactor_bits (M 1 2) (M 2 0) (M 1 0) (M 2 2) L
    (hwords 1 2) (hwords 2 0) (hwords 1 0) (hwords 2 2)).2.2
  have hc02 := (adjugate_cofactor_bits (M 1 0) (M 2 1) (M 1 1) (M 2 0) L
    (hwords 1 0) (hwords 2 1) (hwords 1 1) (hwords 2 0)).2.2
  have hc10 := (adjugate_cofactor_bits (M 0 2) (M 2 1) (M 0 1) (M 2 2) L
    (hwords 0 2) (hwords 2 1) (hwords 0 1) (hwords 2 2)).2.2
  have hc11 := (adjugate_cofactor_bits (M 0 0) (M 2 2) (M 0 2) (M 2 0) L
    (hwords 0 0) (hwords 2 2) (hwords 0 2) (hwords 2 0)).2.2
  have hc12 := (adjugate_cofactor_bits (M 0 1) (M 2 0) (M 0 0) (M 2 1) L
    (hwords 0 1) (hwords 2 0) (hwords 0 0) (hwords 2 1)).2.2
  have hc20 := (adjugate_cofactor_bits (M 0 1) (M 1 2) (M 0 2) (M 1 1) L
    (hwords 0 1) (hwords 1 2) (hwords 0 2) (hwords 1 1)).2.2
  have hc21 := (adjugate_cofactor_bits (M 0 2) (M 1 0) (M 0 0) (M 1 2) L
    (hwords 0 2) (hwords 1 0) (hwords 0 0) (hwords 1 2)).2.2
  have hc22 := (adjugate_cofactor_bits (M 0 0) (M 1 1) (M 0 1) (M 1 0) L
    (hwords 0 0) (hwords 1 1) (hwords 0 1) (hwords 1 0)).2.2
  have hd0 : (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)).natAbs.size ≤ 3 * L + 1 := by
    have h := gaussian_integer_mul_bits (M 0 0) (M 1 1 * M 2 2 - M 1 2 * M 2 1) L (2 * L + 1)
      (hwords 0 0) hc00
    omega
  have hd1 : (M 0 1 * (M 1 2 * M 2 0 - M 1 0 * M 2 2)).natAbs.size ≤ 3 * L + 1 := by
    have h := gaussian_integer_mul_bits (M 0 1) (M 1 2 * M 2 0 - M 1 0 * M 2 2) L (2 * L + 1)
      (hwords 0 1) hc01
    omega
  have hd2 : (M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)).natAbs.size ≤ 3 * L + 1 := by
    have h := gaussian_integer_mul_bits (M 0 2) (M 1 0 * M 2 1 - M 1 1 * M 2 0) L (2 * L + 1)
      (hwords 0 2) hc02
    omega
  have hd01 : (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      M 0 1 * (M 1 2 * M 2 0 - M 1 0 * M 2 2)).natAbs.size ≤ 3 * L + 2 := by
    have h := gaussian_integer_add_bits _ _ (3 * L + 1) (3 * L + 1) hd0 hd1
    omega
  have hdet_w : (q1IntegerAdjugateScan M).determinant.natAbs.size ≤ 3 * L + 3 := by
    rw [hdet]
    have h := gaussian_integer_add_bits _ _ (3 * L + 2) (3 * L + 1) hd01 hd2
    omega
  refine ⟨hdet_w, ?_⟩
  intro i j
  rw [hadj]
  fin_cases i <;> fin_cases j
  · exact hc00
  · exact hc10
  · exact hc20
  · exact hc01
  · exact hc11
  · exact hc21
  · exact hc02
  · exact hc12
  · exact hc22

private theorem adjugate_scan_mul_fee (x y : ℤ) (W : ℕ) (hW : 2 ≤ W)
    (hx : x.natAbs.size ≤ 3 * W) (hy : y.natAbs.size ≤ 3 * W) :
    (gaussianScanIntMul x y).charge ≤ 6272 * W ^ 2 := by
  have hs : x.natAbs.size + y.natAbs.size + 2 ≤ 7 * W := by omega
  have h := (gaussian_scan_int_mul_charge x y).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
  convert h using 1; ring

private theorem adjugate_scan_add_fee (x y : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4 * W) (hy : y.natAbs.size ≤ 4 * W) :
    (gaussianScanIntAdd x y).charge ≤ 40 * W := by
  dsimp only [gaussianScanIntAdd]
  omega

private theorem adjugate_scan_sub_fee (x y : ℤ) (W : ℕ) (hW : 1 ≤ W)
    (hx : x.natAbs.size ≤ 4 * W) (hy : y.natAbs.size ≤ 4 * W) :
    (gaussianScanIntSub x y).charge ≤ 40 * W := by
  dsimp only [gaussianScanIntSub]
  omega

private theorem adjugate_cofactor_fee (a b c d : ℤ) (L : ℕ)
    (ha : a.natAbs.size ≤ L) (hb : b.natAbs.size ≤ L)
    (hc : c.natAbs.size ≤ L) (hd : d.natAbs.size ≤ L) :
    (gaussianScanIntMul a b).charge +
      (gaussianScanIntMul c d).charge +
      (gaussianScanIntSub (gaussianScanIntMul a b).value (gaussianScanIntMul c d).value).charge ≤
      2048 * (L + 4) ^ 2 := by
  let W := L + 4
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 2)
  obtain ⟨hab, hcd, _⟩ := adjugate_cofactor_bits a b c d L ha hb hc hd
  have h3 : (gaussianScanIntSub (gaussianScanIntMul a b).value (gaussianScanIntMul c d).value).charge ≤ 40 * W := by
    rw [gaussian_scan_int_mul_value, gaussian_scan_int_mul_value]
    exact adjugate_scan_sub_fee (a * b) (c * d) W hW1 (by dsimp [W]; omega) (by dsimp [W]; omega)
  dsimp only [W] at h3 hW2
  have hs1 : a.natAbs.size + b.natAbs.size + 2 ≤ 2 * (L + 4) := by omega
  have hs2 : c.natAbs.size + d.natAbs.size + 2 ≤ 2 * (L + 4) := by omega
  have hm1 := (gaussian_scan_int_mul_charge a b).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs1 2))
  have hm2 := (gaussian_scan_int_mul_charge c d).trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs2 2))
  nlinarith only [hm1, hm2, h3, hW2]

/-- Every cofactor product, determinant term, and input/output copy is charged. -/
theorem q1_integer_adjugate_charge (M : Matrix (Fin 3) (Fin 3) ℤ) (L : ℕ)
    (hwords : ∀ i j, (M i j).natAbs.size ≤ L) :
    (q1IntegerAdjugateScan M).charge ≤ 65536 * (L + 4) ^ 2 := by
  let W := L + 4
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW_two : 2 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hW1 (by decide : 1 ≤ 2)
  obtain ⟨hw_det, hw_adj⟩ := q1_integer_adjugate_words M L hwords
  have hinputs : (∑ i : Fin 3, ∑ j : Fin 3, ((M i j).natAbs.size + 1)) ≤ 9 * W := by
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (L + 1) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hwords i j) 1))
      _ = 9 * (L + 1) := by simp only [Fin.sum_univ_three]; ring
      _ ≤ 9 * W := by dsimp [W]; omega
  have hcopies : (q1IntegerAdjugateScan M).determinant.natAbs.size + 1 +
      (∑ i : Fin 3, ∑ j : Fin 3, (((q1IntegerAdjugateScan M).adjugate i j).natAbs.size + 1)) ≤ 24 * W := by
    have hadj_sum : (∑ i : Fin 3, ∑ j : Fin 3, (((q1IntegerAdjugateScan M).adjugate i j).natAbs.size + 1)) ≤
        9 * (2 * L + 2) := by
      calc
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (2 * L + 1 + 1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Nat.add_le_add_right (hw_adj i j) 1))
        _ = 9 * (2 * L + 2) := by simp only [Fin.sum_univ_three]; ring
    dsimp [W]
    omega
  have hc00 := adjugate_cofactor_fee (M 1 1) (M 2 2) (M 1 2) (M 2 1) L
    (hwords 1 1) (hwords 2 2) (hwords 1 2) (hwords 2 1)
  have hc01 := adjugate_cofactor_fee (M 1 2) (M 2 0) (M 1 0) (M 2 2) L
    (hwords 1 2) (hwords 2 0) (hwords 1 0) (hwords 2 2)
  have hc02 := adjugate_cofactor_fee (M 1 0) (M 2 1) (M 1 1) (M 2 0) L
    (hwords 1 0) (hwords 2 1) (hwords 1 1) (hwords 2 0)
  have hc10 := adjugate_cofactor_fee (M 0 2) (M 2 1) (M 0 1) (M 2 2) L
    (hwords 0 2) (hwords 2 1) (hwords 0 1) (hwords 2 2)
  have hc11 := adjugate_cofactor_fee (M 0 0) (M 2 2) (M 0 2) (M 2 0) L
    (hwords 0 0) (hwords 2 2) (hwords 0 2) (hwords 2 0)
  have hc12 := adjugate_cofactor_fee (M 0 1) (M 2 0) (M 0 0) (M 2 1) L
    (hwords 0 1) (hwords 2 0) (hwords 0 0) (hwords 2 1)
  have hc20 := adjugate_cofactor_fee (M 0 1) (M 1 2) (M 0 2) (M 1 1) L
    (hwords 0 1) (hwords 1 2) (hwords 0 2) (hwords 1 1)
  have hc21 := adjugate_cofactor_fee (M 0 2) (M 1 0) (M 0 0) (M 1 2) L
    (hwords 0 2) (hwords 1 0) (hwords 0 0) (hwords 1 2)
  have hc22 := adjugate_cofactor_fee (M 0 0) (M 1 1) (M 0 1) (M 1 0) L
    (hwords 0 0) (hwords 1 1) (hwords 0 1) (hwords 1 0)
  have hbw00 := (adjugate_cofactor_bits (M 1 1) (M 2 2) (M 1 2) (M 2 1) L
    (hwords 1 1) (hwords 2 2) (hwords 1 2) (hwords 2 1)).2.2
  have hbw01 := (adjugate_cofactor_bits (M 1 2) (M 2 0) (M 1 0) (M 2 2) L
    (hwords 1 2) (hwords 2 0) (hwords 1 0) (hwords 2 2)).2.2
  have hbw02 := (adjugate_cofactor_bits (M 1 0) (M 2 1) (M 1 1) (M 2 0) L
    (hwords 1 0) (hwords 2 1) (hwords 1 1) (hwords 2 0)).2.2
  let v_c00 := (gaussianScanIntSub (gaussianScanIntMul (M 1 1) (M 2 2)).value (gaussianScanIntMul (M 1 2) (M 2 1)).value).value
  let v_c01 := (gaussianScanIntSub (gaussianScanIntMul (M 1 2) (M 2 0)).value (gaussianScanIntMul (M 1 0) (M 2 2)).value).value
  let v_c02 := (gaussianScanIntSub (gaussianScanIntMul (M 1 0) (M 2 1)).value (gaussianScanIntMul (M 1 1) (M 2 0)).value).value
  have hvc00 : v_c00.natAbs.size ≤ 2 * L + 1 := by
    dsimp [v_c00]; rw [gaussianScanIntSub, gaussian_scan_int_mul_value, gaussian_scan_int_mul_value]; exact hbw00
  have hvc01 : v_c01.natAbs.size ≤ 2 * L + 1 := by
    dsimp [v_c01]; rw [gaussianScanIntSub, gaussian_scan_int_mul_value, gaussian_scan_int_mul_value]; exact hbw01
  have hvc02 : v_c02.natAbs.size ≤ 2 * L + 1 := by
    dsimp [v_c02]; rw [gaussianScanIntSub, gaussian_scan_int_mul_value, gaussian_scan_int_mul_value]; exact hbw02
  have hd0 := adjugate_scan_mul_fee (M 0 0) v_c00 W hW_two
    (by have := hwords 0 0; dsimp [W]; omega) (by dsimp [W]; omega)
  have hd1 := adjugate_scan_mul_fee (M 0 1) v_c01 W hW_two
    (by have := hwords 0 1; dsimp [W]; omega) (by dsimp [W]; omega)
  have hd2 := adjugate_scan_mul_fee (M 0 2) v_c02 W hW_two
    (by have := hwords 0 2; dsimp [W]; omega) (by dsimp [W]; omega)
  let v_d0 := (gaussianScanIntMul (M 0 0) v_c00).value
  let v_d1 := (gaussianScanIntMul (M 0 1) v_c01).value
  let v_d2 := (gaussianScanIntMul (M 0 2) v_c02).value
  have hvd0 : v_d0.natAbs.size ≤ 3 * L + 1 := by
    dsimp [v_d0]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits (M 0 0) v_c00 L (2 * L + 1) (hwords 0 0) hvc00
    omega
  have hvd1 : v_d1.natAbs.size ≤ 3 * L + 1 := by
    dsimp [v_d1]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits (M 0 1) v_c01 L (2 * L + 1) (hwords 0 1) hvc01
    omega
  have hvd2 : v_d2.natAbs.size ≤ 3 * L + 1 := by
    dsimp [v_d2]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits (M 0 2) v_c02 L (2 * L + 1) (hwords 0 2) hvc02
    omega
  have hd01 := adjugate_scan_add_fee v_d0 v_d1 W hW1 (by dsimp [W]; omega) (by dsimp [W]; omega)
  let v_d01 := (gaussianScanIntAdd v_d0 v_d1).value
  have hvd01 : v_d01.natAbs.size ≤ 3 * L + 2 := by
    dsimp [v_d01, gaussianScanIntAdd]
    have h := gaussian_integer_add_bits v_d0 v_d1 (3 * L + 1) (3 * L + 1) hvd0 hvd1
    omega
  have hdet_fee := adjugate_scan_add_fee v_d01 v_d2 W hW1 (by dsimp [W]; omega) (by dsimp [W]; omega)
  dsimp only [q1IntegerAdjugateScan] at hcopies ⊢
  dsimp only [W, v_c00, v_c01, v_c02, v_d0, v_d1, v_d2, v_d01] at hinputs hcopies hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22 hd0 hd1 hd2 hd01 hdet_fee hW2
  omega

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator

/-- Actual non-zero frequency pairs discharge all word bounds and invertibility assumptions. -/
theorem q1_angle_schur_adjugate (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let R := q1AngleSchurMatrixScan N j l B
    let A := q1AngleSchurAdjugateScan N j l B
    0 < R.denominator ∧
      A.determinant ≠ 0 ∧
      1 ≤ A.determinant.natAbs ∧
      ((R.denominator : ℂ) / (A.determinant : ℂ)) • (fun i k => (A.adjugate i k : ℂ)) = S⁻¹ ∧
      A.determinant.natAbs.size ≤ 12 * q + 30 ∧
      (∀ i k, (A.adjugate i k).natAbs.size ≤ 8 * q + 19) ∧
      A.charge ≤ 1048576 * (q + 8) ^ 2 ∧
      S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ ‖S⁻¹‖ ≤ (1 / 3 : ℝ) := by
  let q := 2 * N.size + B + 7
  obtain ⟨hH, hRep, hwH, hwM, hFeeM, hleft, hright, hnorm⟩ := q1_angle_schur_matrix N j l hne B
  have hAdjRep := q1_integer_adjugate_representation
    (q1AngleSchurMatrixScan N j l B).denominator
    (q1AngleSchurMatrixScan N j l B).entries _ hH hRep hleft hright
  have hWords := q1_integer_adjugate_words
    (q1AngleSchurMatrixScan N j l B).entries (4 * q + 9) hwM
  have hFeeA := q1_integer_adjugate_charge
    (q1AngleSchurMatrixScan N j l B).entries (4 * q + 9) hwM
  have hdet_w : (q1AngleSchurAdjugateScan N j l B).determinant.natAbs.size ≤ 12 * q + 30 := by
    have h := hWords.1
    change (q1AngleSchurAdjugateScan N j l B).determinant.natAbs.size ≤ 3 * (4 * q + 9) + 3 at h
    omega
  have hadj_w : ∀ i k, ((q1AngleSchurAdjugateScan N j l B).adjugate i k).natAbs.size ≤ 8 * q + 19 := by
    intro i k
    have h := hWords.2 i k
    change ((q1AngleSchurAdjugateScan N j l B).adjugate i k).natAbs.size ≤ 2 * (4 * q + 9) + 1 at h
    omega
  have hcharge : (q1AngleSchurAdjugateScan N j l B).charge ≤ 1048576 * (q + 8) ^ 2 := by
    change (q1IntegerAdjugateScan (q1AngleSchurMatrixScan N j l B).entries).charge ≤ _
    have hstep : 4 * q + 9 + 4 ≤ 4 * (q + 8) := by omega
    have hpow := Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hstep 2)
    have htotal := hFeeA.trans hpow
    convert htotal using 1
    ring
  exact ⟨hH, hAdjRep.1, hAdjRep.2.1, hAdjRep.2.2, hdet_w, hadj_w, hcharge, hleft, hright, hnorm⟩

end

end QuantumAlgorithmResearch.RitzQuantumAccess
