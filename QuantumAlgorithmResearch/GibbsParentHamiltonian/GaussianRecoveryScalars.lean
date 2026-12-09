module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedCommutatorLipschitz

@[expose] public section

/-!
# Scalar divided differences for incident Gaussian recovery

The comparison is between the positive inverse factor exp(beta² x²/2)
and the squared filter exp(-beta² x²). It is used on the actual finite
incident spectrum, with its original operator-norm bound K.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- A reciprocal is Lipschitz as a function of the square away from zero. -/
theorem abs_inv_sub_inv_le_square_difference
    (u v m : ℝ) (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |u⁻¹ - v⁻¹| ≤ (1 / (2 * m ^ 3)) * |u ^ 2 - v ^ 2| := by
  have hup : 0 < u := hm.trans_le hu
  have hvp : 0 < v := hm.trans_le hv
  have huv : 0 < u * v := mul_pos hup hvp
  have hden : 0 < 2 * m ^ 3 := by positivity
  have hprod : m * m ≤ u * v :=
    mul_le_mul hu hv (le_of_lt hm) (le_of_lt hup)
  have hsum : 2 * m ≤ u + v := by linarith
  have hlower : 2 * m ^ 3 ≤ (u + v) * (u * v) := by
    calc
      _ = (2 * m) * (m * m) := by ring
      _ ≤ (u + v) * (u * v) :=
        mul_le_mul hsum hprod (mul_self_nonneg m) (le_of_lt (add_pos hup hvp))
  have hcoef : 1 / (u * v) ≤ (u + v) / (2 * m ^ 3) := by
    apply (div_le_div_iff₀ huv hden).mpr
    simpa only [one_mul] using hlower
  have hinv : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp
  have hdiff : |u ^ 2 - v ^ 2| = |u - v| * (u + v) := by
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring,
      abs_mul, abs_of_pos (add_pos hup hvp)]
  calc
    |u⁻¹ - v⁻¹| = |u - v| * (1 / (u * v)) := by
      rw [hinv, abs_div, abs_of_pos huv, abs_sub_comm v u]
      ring
    _ ≤ |u - v| * ((u + v) / (2 * m ^ 3)) :=
      mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)
    _ = (1 / (2 * m ^ 3)) * |u ^ 2 - v ^ 2| := by
      rw [hdiff]
      ring

/-- Explicit finite-interval bound, including beta = 0 and repeated eigenvalues. -/
theorem incidentGaussian_inverse_square_scalar_bound
    (β K u v : ℝ) (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |Real.exp (β ^ 2 * u ^ 2 / 2) - Real.exp (β ^ 2 * v ^ 2 / 2)| ≤
      (1 / (2 * Real.exp (-(β ^ 2) * K ^ 2 / 2) ^ 3)) *
        |Real.exp (-(β ^ 2) * u ^ 2) - Real.exp (-(β ^ 2) * v ^ 2)| := by
  have hsquare (x : ℝ) (hx : |x| ≤ K) : x ^ 2 ≤ K ^ 2 := by
    have ha : 0 ≤ K - x := sub_nonneg.mpr (abs_le.mp hx).2
    have hb : 0 ≤ K + x := by linarith [(abs_le.mp hx).1]
    nlinarith [mul_nonneg ha hb]
  have hmin (x : ℝ) (hx : |x| ≤ K) :
      Real.exp (-(β ^ 2) * K ^ 2 / 2) ≤ Real.exp (-(β ^ 2) * x ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hsquare x hx) (sq_nonneg β)
    nlinarith
  have h := abs_inv_sub_inv_le_square_difference
    (Real.exp (-(β ^ 2) * u ^ 2 / 2)) (Real.exp (-(β ^ 2) * v ^ 2 / 2))
    (Real.exp (-(β ^ 2) * K ^ 2 / 2)) (Real.exp_pos _) (hmin u hu) (hmin v hv)
  have hinv (x : ℝ) : (Real.exp (-(β ^ 2) * x ^ 2 / 2))⁻¹ =
      Real.exp (β ^ 2 * x ^ 2 / 2) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hsq (x : ℝ) : Real.exp (-(β ^ 2) * x ^ 2 / 2) ^ 2 =
      Real.exp (-(β ^ 2) * x ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [hinv, hsq] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
