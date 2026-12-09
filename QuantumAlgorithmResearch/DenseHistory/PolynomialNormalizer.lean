import QuantumAlgorithmResearch.DenseHistory.SincKernel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.List.GetD
set_option backward.isDefEq.respectTransparency false
/-! A finite rational producer for the normalizer, using exact even polynomial moments.
The Fourier filter remains the original full-line sinc kernel. This producer
approximates its normalizer; it does not assert a Fourier cutoff for a polynomial window. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Polynomial
open scoped Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

/-- The polynomial in x=u²; coefficients are exactly the clock's rational Taylor coefficients. -/
noncomputable def rationalSincPolynomial (d : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (d+1), Polynomial.C ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*Polynomial.X^r

/-- Exact integral on [-2,2] after evaluating a rational polynomial at u². -/
def rationalEvenMoment (P : Polynomial ℚ) : ℚ :=
  ∑ k ∈ P.support, P.coeff k * ((2:ℚ)^(2*k+2)/(2*k+1:ℚ))

/-- Each stage reuses the previous finite vector; no symbolic polynomial arithmetic is executed. -/
def rationalSincPowerCoefficients (d : ℕ) : ℕ → List ℚ
  | 0 => [1]
  | p+1 =>
    let previous := rationalSincPowerCoefficients d p
    List.ofFn (fun k : Fin ((p+1)*d+1) => ∑ r ∈ Finset.range (d+1),
      if r ≤ k.val then ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*previous.getD (k.val-r) 0 else 0)

def rationalNormalizerMass (m d : ℕ) : ℚ :=
  let coefficients := rationalSincPowerCoefficients d (2*m)
  ∑ k ∈ Finset.range coefficients.length,
    coefficients.getD k 0 * ((2:ℚ)^(2*k+2)/(2*k+1:ℚ))

def rationalNormalizer (m d : ℕ) : ℚ := 4/rationalNormalizerMass m d

def rationalSincRemainder (d : ℕ) : ℚ := (2:ℚ)^(2*d+2)/(Nat.factorial (2*d+3):ℚ)

noncomputable section


theorem rationalSincPowerCoefficients_length (d p : ℕ) :
    (rationalSincPowerCoefficients d p).length = p*d+1 := by
  cases p <;> simp [rationalSincPowerCoefficients]

private theorem sinc_poly_power_coeff (d p k : ℕ) :
    (rationalSincPolynomial d^(p+1)).coeff k = ∑ r ∈ Finset.range (d+1),
      if r ≤ k then ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*
        (rationalSincPolynomial d^p).coeff (k-r) else 0 := by
  have he : rationalSincPolynomial d^(p+1) =
      (∑ r ∈ Finset.range (d+1), Polynomial.C ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*Polynomial.X^r)*
        rationalSincPolynomial d^p := by rw [pow_succ']; rfl
  rw [he, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

/-- The executable finite vectors represent exactly the required polynomial power. -/
theorem rationalSincPowerCoefficients_coeff (d p k : ℕ) :
    (rationalSincPowerCoefficients d p).getD k 0 = (rationalSincPolynomial d^p).coeff k := by
  induction p generalizing k with
  | zero => cases k <;> simp [rationalSincPowerCoefficients, Polynomial.coeff_one]
  | succ p ih =>
    have hpd : (p+1)*d = p*d+d := by ring
    rw [sinc_poly_power_coeff]
    by_cases hk : k < (p+1)*d+1
    · simp only [rationalSincPowerCoefficients, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dif_pos hk, Option.getD_some]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp only [← List.getD_eq_getElem?_getD, ih]
    · rw [List.getD_eq_default _ _ (by rw [rationalSincPowerCoefficients_length]; omega)]
      symm
      apply Finset.sum_eq_zero
      intro r hr
      have hrd : r ≤ d := by simpa using Finset.mem_range.mp hr
      split_ifs with hrk
      · rw [← ih, List.getD_eq_default _ _ (by rw [rationalSincPowerCoefficients_length]; omega), mul_zero]
      · rfl

private theorem rationalNormalizerMass_model (m d : ℕ) :
    rationalNormalizerMass m d = rationalEvenMoment (rationalSincPolynomial d^(2*m)) := by
  let P := rationalSincPolynomial d^(2*m)
  have hs : P.support ⊆ Finset.range (rationalSincPowerCoefficients d (2*m)).length := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra h
    have hz : P.coeff k = 0 := by
      rw [← rationalSincPowerCoefficients_coeff]
      exact List.getD_eq_default _ _ (by omega)
    exact (Polynomial.mem_support_iff.mp hk) hz
  unfold rationalNormalizerMass rationalEvenMoment
  simp only [rationalSincPowerCoefficients_coeff]
  symm
  apply Finset.sum_subset hs
  intro k _ hk
  rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

/-- Pointwise identity with the already-verified real clock polynomial. -/
theorem rationalSincPolynomial_eval (d : ℕ) (u : ℝ) :
    (rationalSincPolynomial d).eval₂ (Rat.castHom ℝ) (u^2) = sincPolynomial d u := by
  simp only [rationalSincPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, sincPolynomial]
  apply Finset.sum_congr rfl
  intro r _
  change (((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ):ℚ):ℝ)*(u^2)^r = _
  push_cast
  rw [← pow_mul]

theorem rationalEvenMoment_cast (P : Polynomial ℚ) :
    (rationalEvenMoment P : ℝ) = ∫ u in (-2:ℝ)..2, P.eval₂ (Rat.castHom ℝ) (u^2) := by
  simp only [rationalEvenMoment, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
    simp only [← pow_mul, integral_pow]
    push_cast
    congr 1
    simp only [pow_add, pow_mul]
    norm_num
    ring
  · intro k _
    exact (by fun_prop : Continuous (fun u : ℝ => (P.coeff k : ℝ)*(u^2)^k)).intervalIntegrable _ _

/-- The computed rational is the literal polynomial-window mass, with no integral oracle. -/
theorem rationalNormalizerMass_eq (m d : ℕ) :
    (rationalNormalizerMass m d : ℝ) = ∫ u in (-2:ℝ)..2, (sincPolynomial d u)^(2*m) := by
  rw [rationalNormalizerMass_model, rationalEvenMoment_cast]
  simp only [Polynomial.eval₂_pow, rationalSincPolynomial_eval]

private theorem polynomial_power_continuous (m d : ℕ) :
    Continuous (fun u : ℝ => (sincPolynomial d u)^(2*m)) := by
  unfold sincPolynomial
  fun_prop

private theorem polynomial_central_lower (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) (u : ℝ)
    (hu : (m:ℝ)*u^2 ≤ 1) : (2/3:ℝ) ≤ (sincPolynomial d u)^(2*m) := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu2 : u^2 ≤ 1 := by nlinarith [sq_nonneg u]
  have habs : |u| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u-1), sq_nonneg (u+1)]
  have hp := pow_le_pow_left₀ (by nlinarith : (0:ℝ) ≤ 1-u^2/6)
    (sincPolynomial_lower_quadratic d hd u habs) (2*m)
  have hb := one_add_mul_le_pow (by nlinarith : (-2:ℝ) ≤ -(u^2/6)) (2*m)
  push_cast at hb
  simp only [← sub_eq_add_neg] at hb
  apply le_trans _ hp
  nlinarith

/-- The finite rational mass has the same uniform central lower bound as the analytic mass. -/
theorem rationalNormalizerMass_lower (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    4/(3*Real.sqrt m) ≤ (rationalNormalizerMass m d : ℝ) := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hs : (Real.sqrt m)^2 = m := Real.sq_sqrt hmpos.le
  let r := (Real.sqrt m)⁻¹
  have hr : 0 < r := inv_pos.mpr hspos
  have hr1 : r ≤ 1 := (inv_le_one₀ hspos).mpr (Real.one_le_sqrt.mpr hmR)
  have hmr : (m:ℝ)*r^2 = 1 := by
    dsimp [r]
    rw [inv_pow, hs, mul_inv_cancel₀ (ne_of_gt hmpos)]
  have hcenter (u : ℝ) (hu : u ∈ Icc (-r) r) : (2/3:ℝ) ≤ (sincPolynomial d u)^(2*m) := by
    apply polynomial_central_lower m d hm hd u
    have hu2 : u^2 ≤ r^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+r by linarith [hu.1])]
    nlinarith [mul_le_mul_of_nonneg_left hu2 hmpos.le]
  have hi := intervalIntegral.integral_mono_on (by linarith : -r ≤ r)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2/3:ℝ)) volume (-r) r)
    ((polynomial_power_continuous m d).intervalIntegrable (-r) r) hcenter
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hw := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun u : ℝ => (sincPolynomial d u)^(2*m)) (a := -r) (b := r) (c := (-2:ℝ)) (d := 2)
    (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun u => Even.pow_nonneg ⟨m, by omega⟩ (sincPolynomial d u)))
    ((polynomial_power_continuous m d).intervalIntegrable (-2) 2)
  rw [rationalNormalizerMass_eq]
  calc
    _ = (r-(-r))*(2/3) := by dsimp [r]; ring
    _ ≤ _ := hi.trans hw

theorem rationalNormalizerMass_pos (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    (0:ℝ) < (rationalNormalizerMass m d : ℝ) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact (by positivity : (0:ℝ) < 4/(3*Real.sqrt m)).trans_le (rationalNormalizerMass_lower m d hm hd)

theorem rationalNormalizerMass_le (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    (rationalNormalizerMass m d : ℝ) ≤ sincMass m := by
  rw [rationalNormalizerMass_eq]
  calc
    _ ≤ ∫ u in (-2:ℝ)..2, sincPower m u := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((polynomial_power_continuous m d).intervalIntegrable _ _)
        ((sincPower_continuous m).intervalIntegrable _ _)
      intro u hu
      have h := sincPolynomial_range d hd u (abs_le.mpr hu)
      exact pow_le_pow_left₀ (by linarith [h.1]) h.2 _
    _ ≤ sincMass m := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
      exact setIntegral_le_integral (sincPower_integrable m hm)
        (Filter.Eventually.of_forall (sincPower_nonneg m))

private theorem polynomial_power_error (m d : ℕ) (hd : Odd d) (u : ℝ) (hu : |u| ≤ 2) :
    |sincPower m u-(sincPolynomial d u)^(2*m)| ≤
      (2*m:ℕ)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
  have h := sincPolynomial_range d hd u hu
  have hp : |sincPolynomial d u| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [h.1])]
    exact h.2.trans (Real.sinc_le_one _)
  rw [abs_sub_comm]
  apply (unit_pow_error _ _ (2*m) hp (Real.abs_sinc_le_one u)).trans
  exact mul_le_mul_of_nonneg_left (sincPolynomial_error d hd u hu) (by positivity)

/-- Window polynomial error plus both tails, before normalizing. -/
theorem rationalNormalizerMass_error (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    sincMass m-(rationalNormalizerMass m d:ℝ) ≤
      4/(((2*m:ℝ)-1)*(4:ℝ)^m)+8*m*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
  have hiS : IntervalIntegrable (sincPower m) volume (-2) 2 :=
    (sincPower_continuous m).intervalIntegrable (-2) 2
  have hiP : IntervalIntegrable (fun u => (sincPolynomial d u)^(2*m)) volume (-2) 2 :=
    (polynomial_power_continuous m d).intervalIntegrable (-2) 2
  have hp : (∫ u in (-2:ℝ)..2, sincPower m u-(sincPolynomial d u)^(2*m)) ≤
      8*m*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (-2:ℝ) ≤ 2)
      (hiS.sub hiP) (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => (2*m:ℕ)*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))) volume (-2) 2)
      (fun u hu => (le_abs_self _).trans (polynomial_power_error m d hd u (abs_le.mpr hu)))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    convert h using 1
    push_cast
    ring
  have he : sincMass m-(rationalNormalizerMass m d:ℝ) =
      (∫ u in (Ioc (-2:ℝ) 2)ᶜ, sincPower m u)+
        ∫ u in (-2:ℝ)..2, sincPower m u-(sincPolynomial d u)^(2*m) := by
    rw [setIntegral_compl measurableSet_Ioc (sincPower_integrable m hm),
      ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
      intervalIntegral.integral_sub hiS hiP, rationalNormalizerMass_eq]
    unfold sincMass
    ring
  rw [he]
  exact add_le_add (sincPower_tail m hm) hp

/-- The finite producer lies above the original full-line normalizer. -/
theorem rationalNormalizer_ge (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    sincNormalizer m ≤ (rationalNormalizer m d:ℝ) := by
  rw [rationalNormalizer, Rat.cast_div, Rat.cast_ofNat, sincNormalizer]
  apply (div_le_div_iff₀ (sincMass_pos m hm) (rationalNormalizerMass_pos m d hm hd)).mpr
  nlinarith [rationalNormalizerMass_le m d hm hd]

theorem rationalNormalizer_upper (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    (rationalNormalizer m d:ℝ) ≤ 3*Real.sqrt m := by
  rw [rationalNormalizer, Rat.cast_div, Rat.cast_ofNat]
  have hmpos : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  apply (div_le_iff₀ (rationalNormalizerMass_pos m d hm hd)).mpr
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < 3*Real.sqrt m)).mp
    (rationalNormalizerMass_lower m d hm hd)
  nlinarith

/-- Exact rational parameter error, with the original full-line Fourier filter unchanged. -/
theorem rationalNormalizer_error (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d) :
    (rationalNormalizer m d:ℝ)-sincNormalizer m ≤
      9/(4:ℝ)^m+18*(m:ℝ)^2*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
  let a : ℝ := rationalNormalizerMass m d
  let A : ℝ := sincMass m
  have ha : 0 < a := rationalNormalizerMass_pos m d hm hd
  have hA : 0 < A := sincMass_pos m hm
  have hΔ : 0 ≤ A-a := sub_nonneg.mpr (rationalNormalizerMass_le m d hm hd)
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hs : (Real.sqrt m)^2 = m := Real.sq_sqrt (by linarith)
  have hlowa : 4 ≤ a*(3*Real.sqrt m) := by
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 3*Real.sqrt m)).mp
      (rationalNormalizerMass_lower m d hm hd)
  have hlowA : 4 ≤ A*(3*Real.sqrt m) := by
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 3*Real.sqrt m)).mp (sincMass_lower m hm)
  have hprod : 16 ≤ 9*(m:ℝ)*(a*A) := by
    calc
      _ = (4:ℝ)*4 := by norm_num
      _ ≤ (a*(3*Real.sqrt m))*(A*(3*Real.sqrt m)) :=
        mul_le_mul hlowa hlowA (by norm_num) (by positivity)
      _ = 9*(Real.sqrt m)^2*(a*A) := by ring
      _ = _ := by rw [hs]
  have hrecip : 4/(a*A) ≤ 9*(m:ℝ)/4 := by
    apply (div_le_iff₀ (mul_pos ha hA)).mpr
    nlinarith [hprod]
  have he : (rationalNormalizer m d:ℝ)-sincNormalizer m = (4/(a*A))*(A-a) := by
    rw [rationalNormalizer, Rat.cast_div, Rat.cast_ofNat, sincNormalizer]
    change 4/a-4/A = _
    field_simp
  have hden : 0 < (2*m:ℝ)-1 := by linarith
  have hpow : (0:ℝ) < (4:ℝ)^m := by positivity
  rw [he]
  calc
    _ ≤ (9*(m:ℝ)/4)*(4/(((2*m:ℝ)-1)*(4:ℝ)^m)+
        8*m*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))) :=
      mul_le_mul hrecip (rationalNormalizerMass_error m d hm hd) hΔ (by positivity)
    _ = 9*(m:ℝ)/(((2*m:ℝ)-1)*(4:ℝ)^m)+
        18*(m:ℝ)^2*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by ring
    _ ≤ 9*((2*m:ℝ)-1)/(((2*m:ℝ)-1)*(4:ℝ)^m)+
        18*(m:ℝ)^2*((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ)) := by
      gcongr
      linarith
    _ = _ := by field_simp

end
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
