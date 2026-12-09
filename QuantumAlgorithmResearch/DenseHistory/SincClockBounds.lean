import QuantumAlgorithmResearch.DenseHistory.FilteredClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
/-! Scalar regularity of the actual sinc clock weight. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

/-- Integral representation including the removable singularity at zero. -/
theorem sinc_eq_integral_cos (u : ℝ) :
    Real.sinc u = ∫ v in (0 : ℝ)..1, Real.cos (v*u) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.sinc_of_ne_zero hu, intervalIntegral.integral_comp_mul_right _ hu]
    simp [integral_cos, div_eq_mul_inv, mul_comm]

/-- Dimensionless sinc has global Lipschitz constant `1/2`. -/
theorem sinc_lipschitz_bound (u v : ℝ) : |Real.sinc u-Real.sinc v| ≤ |u-v|/2 := by
  rw [sinc_eq_integral_cos, sinc_eq_integral_cos,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t : ℝ => Real.cos (t*u))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun t : ℝ => Real.cos (t*v))).intervalIntegrable 0 1)]
  have h : ‖∫ t in (0 : ℝ)..1, Real.cos (t*u)-Real.cos (t*v)‖ ≤
      ∫ t in (0 : ℝ)..1, t*|u-v| := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall (fun t ht => ?_))
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |t*u-t*v| := Real.abs_cos_sub_cos_le _ _
      _ = t*|u-v| := by rw [← mul_sub, abs_mul, abs_of_nonneg (le_of_lt ht.1)]
  rw [Real.norm_eq_abs] at h
  calc
    _ ≤ _ := h
    _ = |u-v|/2 := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- Powers on the closed unit interval do not amplify errors by more than the exponent. -/
theorem unit_pow_error (a b : ℝ) (n : ℕ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a^n-b^n| ≤ n*|a-b| := by
  calc
    _ ≤ |a-b| * n * (max |a| |b|)^(n-1) := abs_pow_sub_pow_le a b n
    _ ≤ |a-b| * n * 1 := by
      gcongr
      exact pow_le_one₀ (le_trans (abs_nonneg a) (le_max_left _ _)) (max_le ha hb)
    _ = _ := by ring

/-- The derivative-free form of the sinc-power bound used in clock quadrature. -/
theorem sinc_power_lipschitz_bound (m : ℕ) (u v : ℝ) :
    |(Real.sinc u)^(2*m)-(Real.sinc v)^(2*m)| ≤ m*|u-v| := by
  calc
    _ ≤ (2*m : ℕ)*|Real.sinc u-Real.sinc v| :=
      unit_pow_error _ _ _ (Real.abs_sinc_le_one u) (Real.abs_sinc_le_one v)
    _ ≤ (2*m : ℕ)*(|u-v|/2) := by
      gcongr
      exact sinc_lipschitz_bound u v
    _ = _ := by push_cast; ring

def sincPolynomial (d : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d+1), ((-1 : ℝ)^r / (Nat.factorial (2*r+1) : ℝ))*u^(2*r)

private def sincTerm (u : ℝ) (r : ℕ) : ℝ := u^(2*r)/(Nat.factorial (2*r+1) : ℝ)

private theorem sincTerm_nonneg (u : ℝ) (r : ℕ) : 0 ≤ sincTerm u r := by
  dsimp [sincTerm]
  exact div_nonneg (Even.pow_nonneg ⟨r, by omega⟩ u) (by positivity)

private theorem sincTerm_step (u : ℝ) (r : ℕ) :
    sincTerm u (r+1) = sincTerm u r * u^2 / ((2*r+2)*(2*r+3)) := by
  dsimp [sincTerm]
  rw [show 2*(r+1)+1 = (2*r+1)+1+1 by omega,
    show 2*(r+1) = 2*r+2 by omega,
    Nat.factorial_succ, Nat.factorial_succ, pow_add]
  push_cast
  field_simp
  ring

private theorem sincTerm_antitone (u : ℝ) (hu : |u| ≤ 2) : Antitone (sincTerm u) := by
  apply antitone_nat_of_succ_le
  intro r
  rw [sincTerm_step]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hden : (0 : ℝ) < (2*r+2)*(2*r+3) := by positivity
  apply (div_le_iff₀ hden).mpr
  have hu2 : u^2 ≤ 4 := by nlinarith [abs_le.mp hu, sq_abs u]
  have hfac : (4 : ℝ) ≤ (2*r+2)*(2*r+3) := by nlinarith
  exact mul_le_mul_of_nonneg_left (hu2.trans hfac) (sincTerm_nonneg u r)

private theorem sinc_hasSum (u : ℝ) :
    HasSum (fun r : ℕ => (-1 : ℝ)^r * sincTerm u r) (Real.sinc u) := by
  by_cases hu : u = 0
  · subst u
    have h : (fun r : ℕ => (-1 : ℝ)^r * sincTerm 0 r) =
        fun r => if r = 0 then (1 : ℝ) else 0 := by
      funext r
      by_cases hr : r = 0
      · simp [hr, sincTerm]
      · simp [hr, sincTerm, show 2*r ≠ 0 by omega]
    rw [h, Real.sinc_zero]
    exact hasSum_ite_eq 0 1
  · have h := (Real.hasSum_sin u).div_const u
    rw [Real.sinc_of_ne_zero hu]
    convert h using 1
    funext r
    dsimp [sincTerm]
    rw [pow_add, pow_one]
    field_simp

private theorem sincPolynomial_eq (d : ℕ) (u : ℝ) :
    sincPolynomial d u = ∑ r ∈ Finset.range (d+1), (-1 : ℝ)^r*sincTerm u r := by
  apply Finset.sum_congr rfl
  intro r _
  dsimp [sincTerm]
  ring

private theorem sinc_even_sums_monotone (u : ℝ) (hu : |u| ≤ 2) :
    Monotone (fun n : ℕ => ∑ r ∈ Finset.range (2*n), (-1 : ℝ)^r*sincTerm u r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [pow_add, even_two, Even.mul_right, Even.neg_pow, one_pow, pow_one,
    one_mul, one_mul, neg_one_mul]
  linarith [sincTerm_antitone u hu (show 2*n ≤ 2*n+1 by omega)]

/-- Every odd partial sum dominates the first one throughout the clock window. -/
theorem sincPolynomial_lower_quadratic (d : ℕ) (hd : Odd d) (u : ℝ) (hu : |u| ≤ 2) :
    1-u^2/6 ≤ sincPolynomial d u := by
  obtain ⟨r, rfl⟩ := hd.exists_bit1
  rw [sincPolynomial_eq, show 2*r+1+1 = 2*(r+1) by omega]
  have h := sinc_even_sums_monotone u hu (show 1 ≤ r+1 by omega)
  norm_num [Finset.sum_range_succ, sincTerm] at h
  dsimp only [sincTerm]
  linarith

/-- The producer's odd partial sum stays between `1/3` and sinc on the entire clock window. -/
theorem sincPolynomial_range (d : ℕ) (hd : Odd d) (u : ℝ) (hu : |u| ≤ 2) :
    1/3 ≤ sincPolynomial d u ∧ sincPolynomial d u ≤ Real.sinc u := by
  obtain ⟨r, rfl⟩ := hd.exists_bit1
  rw [sincPolynomial_eq, show 2*r+1+1 = 2*(r+1) by omega]
  constructor
  · have h := sinc_even_sums_monotone u hu (show 1 ≤ r+1 by omega)
    have hu2 : u^2 ≤ 4 := by nlinarith [abs_le.mp hu, sq_abs u]
    norm_num [Finset.sum_range_succ, sincTerm] at h
    dsimp [sincTerm]
    linarith
  · exact (sincTerm_antitone u hu).alternating_series_le_tendsto
      (sinc_hasSum u).tendsto_sum_nat (r+1)

/-- Exact first-omitted-term bound, with the same index and factorial as the producer. -/
theorem sincPolynomial_error (d : ℕ) (hd : Odd d) (u : ℝ) (hu : |u| ≤ 2) :
    |sincPolynomial d u-Real.sinc u| ≤ (2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ) := by
  have hl := (sincPolynomial_range d hd u hu).2
  obtain ⟨r, hr⟩ := hd.exists_bit1
  have hupp := (sincTerm_antitone u hu).tendsto_le_alternating_series
    (sinc_hasSum u).tendsto_sum_nat (r+1)
  have hindex : 2*(r+1)+1 = d+1+1 := by omega
  rw [hindex, Finset.sum_range_succ, ← sincPolynomial_eq] at hupp
  have heven : Even (d+1) := by rw [hr]; exact ⟨r+1, by omega⟩
  rw [heven.neg_one_pow, one_mul] at hupp
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  calc
    -(sincPolynomial d u-Real.sinc u) ≤ sincTerm u (d+1) := by linarith
    _ ≤ (2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ) := by
      dsimp [sincTerm]
      rw [show 2*(d+1)+1 = 2*d+3 by omega, show 2*(d+1) = 2*d+2 by omega]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        u^(2*d+2) = |u|^(2*d+2) := by
          rw [← abs_pow]
          exact (abs_of_nonneg (Even.pow_nonneg ⟨d+1, by omega⟩ u)).symm
        _ ≤ (2 : ℝ)^(2*d+2) := pow_le_pow_left₀ (abs_nonneg u) hu _

/-- The actual polynomial clock coefficient lies in the required signed-signal range. -/
theorem polynomialWeight_abs (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (j : Fin N) :
    |polynomialWeight N m d j| ≤ 1 := by
  have h := sincPolynomial_range d hd (symmetricMidpoint N j) (symmetricMidpoint_abs N hN j)
  change |(sincPolynomial d (symmetricMidpoint N j))^(2*m)| ≤ 1
  rw [abs_pow, abs_of_nonneg (by linarith [h.1] : 0 ≤ sincPolynomial d (symmetricMidpoint N j))]
  exact pow_le_one₀ (by linarith [h.1]) (h.2.trans (Real.sinc_le_one _))

/-- The literal producer weight, rather than an ideal sinc coefficient, has the stated error. -/
theorem polynomialWeight_error (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (j : Fin N) :
    |polynomialWeight N m d j-sincWeight N m j| ≤
      (2*m : ℕ)*((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ)) := by
  have h := sincPolynomial_range d hd (symmetricMidpoint N j) (symmetricMidpoint_abs N hN j)
  have hp : |sincPolynomial d (symmetricMidpoint N j)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [h.1])]
    exact h.2.trans (Real.sinc_le_one _)
  apply (unit_pow_error _ _ (2*m) hp (Real.abs_sinc_le_one _)).trans
  exact mul_le_mul_of_nonneg_left
    (sincPolynomial_error d hd _ (symmetricMidpoint_abs N hN j)) (by positivity)

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
