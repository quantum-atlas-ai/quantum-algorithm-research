import QuantumAlgorithmResearch.DenseHistory.FilteredQuadrature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
set_option backward.isDefEq.respectTransparency false
/-! Integrability, mass and tail control for the actual positive sinc-power kernel. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

theorem sincPower_nonneg (m : ℕ) (u : ℝ) : 0 ≤ sincPower m u :=
  Even.pow_nonneg ⟨m, by omega⟩ _

theorem sincPower_continuous (m : ℕ) : Continuous (sincPower m) :=
  Real.continuous_sinc.pow _

@[simp] theorem sincPower_neg (m : ℕ) (u : ℝ) : sincPower m (-u) = sincPower m u := by
  simp [sincPower]

theorem abs_sinc_le_inv_abs (u : ℝ) (hu : u ≠ 0) : |Real.sinc u| ≤ |u|⁻¹ := by
  rw [Real.sinc_of_ne_zero hu, abs_div]
  simpa only [one_div] using div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (abs_nonneg u)

theorem sincPower_le_rpow (m : ℕ) (u : ℝ) (hu : 0 < u) :
    sincPower m u ≤ u^(-(2*m : ℝ)) := by
  have h := pow_le_pow_left₀ (abs_nonneg (Real.sinc u)) (abs_sinc_le_inv_abs u (ne_of_gt hu)) (2*m)
  rw [abs_of_nonneg hu.le] at h
  rw [← abs_pow, abs_of_nonneg (show 0 ≤ (Real.sinc u)^(2*m) from sincPower_nonneg m u)] at h
  rw [show -(2*m : ℝ) = -((2*m : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_neg hu.le, Real.rpow_natCast]
  simpa only [sincPower, inv_pow] using h

theorem sincPower_integrableOn_Ioi (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (sincPower m) (Ioi R) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := integrableOn_Ioi_rpow_of_lt (by linarith : -(2*m : ℝ) < -1) hR
  apply h.mono' (sincPower_continuous m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sincPower_nonneg m u)]
  exact sincPower_le_rpow m u (hR.trans hu)

theorem sincPower_integrable (m : ℕ) (hm : 1 ≤ m) : Integrable (sincPower m) := by
  have hpos : IntegrableOn (sincPower m) (Ici (0 : ℝ)) := by
    have h := ((sincPower_continuous m).integrableOn_Icc (a := (0 : ℝ)) (b := 1)).union
      (sincPower_integrableOn_Ioi m hm 1 (by norm_num))
    have heq : Icc (0 : ℝ) 1 ∪ Ioi 1 = Ici 0 := by
      ext u
      simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
      constructor
      · rintro (⟨h0, _⟩ | h1); exact h0; linarith
      · intro h0
        by_cases h1 : u ≤ 1
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
    rwa [heq] at h
  have hneg : IntegrableOn (sincPower m) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simpa only [Function.comp_def, sincPower_neg, neg_preimage, neg_Iic, neg_zero] using hpos
  have h := hneg.union (hpos.mono_set Ioi_subset_Ici_self)
  simpa only [Iic_union_Ioi, integrableOn_univ] using h

/-- The exact analytic normalization; a finite numerical certificate is a separate consumer. -/
def sincMass (m : ℕ) : ℝ := ∫ u : ℝ, sincPower m u

theorem sinc_lower_quadratic (u : ℝ) (hu : |u| ≤ 2) : 1-u^2/6 ≤ Real.sinc u := by
  have h := (sincPolynomial_range 1 (by decide) u hu).2
  norm_num [sincPolynomial, Finset.sum_range_succ] at h
  linarith

/-- Uniform central mass without differentiating sinc at its removable singularity. -/
theorem sincPower_central_lower (m : ℕ) (hm : 1 ≤ m) (u : ℝ)
    (hu : (m : ℝ)*u^2 ≤ 1) : (2/3 : ℝ) ≤ sincPower m u := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu2 : u^2 ≤ 1 := by nlinarith [sq_nonneg u]
  have habs : |u| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u-1), sq_nonneg (u+1)]
  have hp := pow_le_pow_left₀ (by nlinarith : (0 : ℝ) ≤ 1-u^2/6)
    (sinc_lower_quadratic u habs) (2*m)
  have hb := one_add_mul_le_pow (by nlinarith : (-2 : ℝ) ≤ -(u^2/6)) (2*m)
  push_cast at hb
  simp only [← sub_eq_add_neg] at hb
  change (2/3 : ℝ) ≤ (Real.sinc u)^(2*m)
  apply le_trans _ hp
  nlinarith

/-- The central interval has enough mass for the stated dimension-free normalizer. -/
theorem sincMass_lower (m : ℕ) (hm : 1 ≤ m) :
    4/(3*Real.sqrt m) ≤ sincMass m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hs : (Real.sqrt m)^2 = m := Real.sq_sqrt hmpos.le
  let r := (Real.sqrt m)⁻¹
  have hr : 0 < r := inv_pos.mpr hspos
  have hmr : (m : ℝ)*r^2 = 1 := by
    dsimp [r]
    rw [inv_pow, hs, mul_inv_cancel₀ (ne_of_gt hmpos)]
  have hcenter (u : ℝ) (hu : u ∈ Icc (-r) r) : (2/3 : ℝ) ≤ sincPower m u := by
    apply sincPower_central_lower m hm u
    have hu2 : u^2 ≤ r^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+r by linarith [hu.1])]
    nlinarith [mul_le_mul_of_nonneg_left hu2 hmpos.le]
  have hi := intervalIntegral.integral_mono_on (by linarith : -r ≤ r)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2/3 : ℝ)) volume (-r) r)
    ((sincPower_continuous m).intervalIntegrable (-r) r) hcenter
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hglobal : (∫ u in -r..r, sincPower m u) ≤ sincMass m := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    exact setIntegral_le_integral (sincPower_integrable m hm)
      (Filter.Eventually.of_forall (sincPower_nonneg m))
  calc
    4/(3*Real.sqrt m) = (r-(-r))*(2/3) := by dsimp [r]; ring
    _ ≤ _ := hi.trans hglobal

theorem sincMass_pos (m : ℕ) (hm : 1 ≤ m) : 0 < sincMass m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact (by positivity : (0 : ℝ) < 4/(3*Real.sqrt m)).trans_le (sincMass_lower m hm)

theorem sincMass_normalizer_bound (m : ℕ) (hm : 1 ≤ m) :
    4/sincMass m ≤ 3*Real.sqrt m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  apply (div_le_iff₀ (sincMass_pos m hm)).mpr
  have h := (div_le_iff₀ (by positivity : 0 < 3*Real.sqrt m)).mp (sincMass_lower m hm)
  nlinarith

theorem sincPower_positive_tail (m : ℕ) (hm : 1 ≤ m) :
    (∫ u in Ioi (2 : ℝ), sincPower m u) ≤
      2/(((2*m : ℝ)-1)*(4 : ℝ)^m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : -(2*m : ℝ) < -1 := by linarith
  have h := setIntegral_mono_on (sincPower_integrableOn_Ioi m hm 2 (by norm_num))
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num : (0 : ℝ) < 2))
    measurableSet_Ioi (fun u hu => sincPower_le_rpow m u (lt_trans (by norm_num) hu))
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num : (0 : ℝ) < 2)] at h
  apply h.trans_eq
  have he : -(2*m : ℝ)+1 = -((2*m-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    push_cast
    ring
  rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hp : (2 : ℝ)^(2*m-1)*2 = (4 : ℝ)^m := by
    rw [← pow_succ, show 2*m-1+1 = 2*m by omega, pow_mul]
    norm_num
  have hden : (2*m : ℝ)-1 ≠ 0 := by linarith
  have hn : (↑(2*m-1) : ℝ) = (2*m : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]; push_cast; rfl
  rw [hn]
  field_simp
  nlinarith [hp]

/-- Both tails are present; the left endpoint of the `Ioc` complement has zero mass. -/
theorem sincPower_tail (m : ℕ) (hm : 1 ≤ m) :
    (∫ u in (Ioc (-2 : ℝ) 2)ᶜ, sincPower m u) ≤
      4/(((2*m : ℝ)-1)*(4 : ℝ)^m) := by
  rw [compl_Ioc, setIntegral_union (Iic_disjoint_Ioi (by norm_num)) measurableSet_Ioi
    (sincPower_integrable m hm).integrableOn (sincPower_integrable m hm).integrableOn]
  have hleft : (∫ u in Iic (-2 : ℝ), sincPower m u) = ∫ u in Ioi (2 : ℝ), sincPower m u := by
    simpa only [sincPower_neg, neg_neg] using integral_comp_neg_Iic (-2) (sincPower m)
  rw [hleft]
  calc
    _ ≤ 2/(((2*m : ℝ)-1)*(4 : ℝ)^m)+2/(((2*m : ℝ)-1)*(4 : ℝ)^m) :=
      add_le_add (sincPower_positive_tail m hm) (sincPower_positive_tail m hm)
    _ = _ := by ring

/-- The dimensionless normalization used by the continuous and finite clocks. -/
def sincNormalizer (m : ℕ) : ℝ := 4/sincMass m

theorem sincNormalizer_pos (m : ℕ) (hm : 1 ≤ m) : 0 < sincNormalizer m :=
  div_pos (by norm_num) (sincMass_pos m hm)

theorem scaledSincKernel_integrable (m : ℕ) (hm : 1 ≤ m) (g S : ℝ) (hS : S ≠ 0) :
    Integrable (scaledSincKernel m g S) := by
  have h := ((sincPower_integrable m hm).comp_mul_left'
    (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hS)).const_mul (g/(2*S))
  convert h using 1
  funext u
  dsimp [scaledSincKernel]
  congr 2
  ring

theorem scaledSincKernel_integral (m : ℕ) (g S : ℝ) (hS : 0 < S) :
    (∫ s, scaledSincKernel m g S s) = g/4*sincMass m := by
  have heq : scaledSincKernel m g S = fun s => g/(2*S)*sincPower m ((2/S)*s) := by
    funext s; dsimp [scaledSincKernel]; congr 2; ring
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (div_pos (by norm_num) hS)), smul_eq_mul]
  change g/(2*S)*((2/S)⁻¹*sincMass m) = g/4*sincMass m
  field_simp
  ring

theorem normalizedSincKernel_integral (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    (∫ s, scaledSincKernel m (sincNormalizer m) S s) = 1 := by
  rw [scaledSincKernel_integral m _ S hS, sincNormalizer]
  have hA : sincMass m ≠ 0 := ne_of_gt (sincMass_pos m hm)
  field_simp

/-- Finite-window mass is expressed in the same dimensionless coordinate as the tail proof. -/
theorem scaledSincKernel_windowMass (m : ℕ) (g S : ℝ) (hS : 0 < S) :
    Dynamics.windowMass (scaledSincKernel m g S) S =
      g/4*(∫ u in (-2 : ℝ)..2, sincPower m u) := by
  have heq : scaledSincKernel m g S = fun s => g/(2*S)*sincPower m ((2/S)*s) := by
    funext s; dsimp [scaledSincKernel]; congr 2; ring
  rw [Dynamics.windowMass, heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (div_ne_zero (by norm_num) (ne_of_gt hS)),
    smul_eq_mul]
  have hr : (2/S)*S = 2 := by field_simp
  have hl : (2/S)*(-S) = -2 := by rw [mul_neg, hr]
  rw [hr, hl]
  field_simp
  ring

theorem normalizedSincKernel_lost_mass (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    1-Dynamics.windowMass (scaledSincKernel m (sincNormalizer m) S) S =
      (∫ u in (Ioc (-2 : ℝ) 2)ᶜ, sincPower m u)/sincMass m := by
  rw [scaledSincKernel_windowMass m _ S hS, sincNormalizer,
    setIntegral_compl measurableSet_Ioc (sincPower_integrable m hm),
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  change 1-4/sincMass m/4*(∫ u in (-2 : ℝ)..2, sincPower m u) =
    (sincMass m-(∫ u in (-2 : ℝ)..2, sincPower m u))/sincMass m
  field_simp [ne_of_gt (sincMass_pos m hm)]

/-- The actual normalized lost mass has the exponentially small bound used by the producer. -/
theorem normalizedSincKernel_tail (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    1-Dynamics.windowMass (scaledSincKernel m (sincNormalizer m) S) S ≤ 3/(4 : ℝ)^m := by
  rw [normalizedSincKernel_lost_mass m hm S hS]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := sincMass_pos m hm
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hs : (Real.sqrt m)^2 = m := Real.sq_sqrt (by linarith)
  have hsle : Real.sqrt m ≤ (2*m : ℝ)-1 := by
    have hs0 := Real.sqrt_nonneg (m : ℝ)
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show (0 : ℝ) ≤ m by linarith)]
  have hlower := (div_le_iff₀ (by positivity : 0 < 3*Real.sqrt m)).mp (sincMass_lower m hm)
  have haden : 4 ≤ 3*sincMass m*((2*m : ℝ)-1) := by
    nlinarith [mul_le_mul_of_nonneg_left hsle hA.le]
  have hden : 0 < (2*m : ℝ)-1 := by linarith
  have hpow : (0 : ℝ) < (4 : ℝ)^m := by positivity
  have htail := (le_div_iff₀ (mul_pos hden hpow)).mp (sincPower_tail m hm)
  apply (div_le_div_iff₀ hA hpow).mpr
  apply (mul_le_mul_iff_right₀ hden).mp
  nlinarith [htail, haden]

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
