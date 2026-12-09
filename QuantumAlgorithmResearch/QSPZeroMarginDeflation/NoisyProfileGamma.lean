import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyQuotientBounds
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCayleyTransport
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-!
# Actual Gamma and positive profile for the original finite-Hermitian family

The true finite half-vector is only a theorem comparison object. Execution still
reads solely the original noisy words and scalar controls. Clearing and a whole
unit-circle polynomial identity derive the true contact quotient; exact roots,
zero remainders and a target profile-error certificate are not supplied.
The weaker arbitrary-function locator interface is not silently strengthened.
This does not claim a finite FFT/angle/gate or whole-bit/heap endpoint.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Qatlib Polynomial
open scoped BigOperators

/-- A finite true profile is only a theorem comparison object. This clearing
constructor is never supplied to the native noisy source/profile execution. -/
noncomputable def noisyClearedProfile {n : ℕ} (h : Fin (n + 1) → ℂ) : Polynomial ℂ :=
  laurentCoefficientPolynomial (fun j : Fin (2 * n + 1) =>
    complexLaurentCoefficient h ((j.val : ℤ) - (n : ℤ)))

private theorem noisy_cleared_profile_degree {n : ℕ} (h : Fin (n + 1) → ℂ) :
    (noisyClearedProfile h).natDegree ≤ 2 * n := by
  simpa only [noisyClearedProfile, Nat.add_sub_cancel] using
    laurentCoefficientPolynomial_degree (fun j : Fin (2 * n + 1) =>
      complexLaurentCoefficient h ((j.val : ℤ) - (n : ℤ)))

private theorem noisy_cleared_profile_coeff {n : ℕ} (h : Fin (n + 1) → ℂ) (j : ℕ)
    (hj : j ≤ 2 * n) :
    (noisyClearedProfile h).coeff j = complexLaurentCoefficient h ((j : ℤ) - (n : ℤ)) := by
  rw [noisyClearedProfile, laurentCoefficientPolynomial_coeff, dif_pos (by omega)]

/-- Literal clearing, valid off zero without a reality or positivity premise. -/
theorem noisy_cleared_profile_eval {n : ℕ} (h : Fin (n + 1) → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (noisyClearedProfile h).eval z = z ^ n * complexLaurentEval h z := by
  classical
  symm
  have hwin : Finset.Icc (-((n + 1 : ℕ) : ℤ) + 1) (((n + 1 : ℕ) : ℤ) - 1) =
      Finset.Icc (-(n : ℤ)) (n : ℤ) := by congr 1 <;> omega
  rw [complexLaurentEval, hwin, Finset.mul_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (noisy_cleared_profile_degree h)) z]
  apply Finset.sum_bij (fun j _ => ((n : ℤ) + j).toNat)
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_Icc] at hi hj
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨(k : ℤ) - (n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [noisy_cleared_profile_coeff h _ (by omega)]
    have hn : 0 ≤ (n : ℤ) + j := by omega
    have hc : (((n : ℤ) + j).toNat : ℤ) = (n : ℤ) + j := Int.toNat_of_nonneg hn
    have hi : ((((n : ℤ) + j).toNat : ℕ) : ℤ) - (n : ℤ) = j := by omega
    rw [hi]
    have hp : z ^ n * z ^ j = z ^ (((n : ℤ) + j).toNat) := by
      calc
        _ = z ^ (n : ℤ) * z ^ j := by simp only [zpow_natCast]
        _ = z ^ ((n : ℤ) + j) := (zpow_add₀ hz _ _).symm
        _ = z ^ ((((n : ℤ) + j).toNat : ℕ) : ℤ) := congrArg (fun e : ℤ => z ^ e) hc.symm
        _ = _ := by simp only [zpow_natCast]
    calc
      _ = complexLaurentCoefficient h j * (z ^ n * z ^ j) := by ring
      _ = _ := by rw [hp]

private theorem noisy_finite_profile_neg {n : ℕ} (h : Fin (n + 1) → ℂ)
    (h0 : (h 0).im = 0) (j : ℤ) :
    complexLaurentCoefficient h (-j) = star (complexLaurentCoefficient h j) := by
  by_cases hj : j.natAbs < n + 1
  · by_cases hj0 : j = 0
    · subst j
      apply Complex.ext
      · simp [complexLaurentCoefficient]
      · simp [complexLaurentCoefficient, h0]
    · by_cases hneg : j < 0
      · have hn : ¬ -j < 0 := by omega
        simp only [complexLaurentCoefficient, Int.natAbs_neg, dif_pos hj,
          if_pos hneg, if_neg hn, star_star]
      · have hn : -j < 0 := by omega
        simp only [complexLaurentCoefficient, Int.natAbs_neg, dif_pos hj,
          if_neg hneg, if_pos hn]
  · simp [complexLaurentCoefficient, Int.natAbs_neg, hj]

/-- The intended finite Hermitian profile is real on the circle, not on every
nonzero complex argument. The DC coordinate is counted only once. -/
theorem noisy_finite_profile_circle_real {n : ℕ} (h : Fin (n + 1) → ℂ)
    (h0 : (h 0).im = 0) (z : ℂ) (hz : ‖z‖ = 1) :
    (complexLaurentEval h z).im = 0 := by
  rw [complex_laurent_pair_eval, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst i
    simpa only [Fin.val_zero, ite_true] using h0
  · rw [if_neg hi]
    simp only [zpow_neg, zpow_natCast]
    have hp : ‖z ^ i.val‖ = 1 := by simp [norm_pow, hz]
    have hs : star (z ^ i.val) = (z ^ i.val)⁻¹ := by
      simpa only [Complex.star_def] using (Complex.inv_eq_conj hp).symm
    rw [← hs, ← star_mul, mul_comm (z ^ i.val) (h i)]
    change (h i * z ^ i.val + star (h i * z ^ i.val)).im = 0
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- Exact declared-cap conjugate symmetry of the cleared true profile. -/
theorem noisy_cleared_profile_reflect {n : ℕ} (h : Fin (n + 1) → ℂ) (h0 : (h 0).im = 0) :
    ((noisyClearedProfile h).map (starRingEnd ℂ)).reflect (2 * n) = noisyClearedProfile h := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_map]
  by_cases hj : j ≤ 2 * n
  · rw [Polynomial.revAt_le hj, noisy_cleared_profile_coeff h _ (by omega), noisy_cleared_profile_coeff h j hj]
    have hi : ((2 * n - j : ℕ) : ℤ) - (n : ℤ) = -((j : ℤ) - (n : ℤ)) := by omega
    rw [hi, noisy_finite_profile_neg h h0]
    simp
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    have hc : (noisyClearedProfile h).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((noisy_cleared_profile_degree h).trans_lt (by omega))
    simp [hc]

private theorem noisy_cleared_profile_half {n : ℕ} (h : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (noisyClearedProfile h).coeff (n + i.val) = h i := by
  rw [noisy_cleared_profile_coeff h _ (by have := i.isLt; omega)]
  have hi : ((n + i.val : ℕ) : ℤ) - (n : ℤ) = (i.val : ℤ) := by omega
  rw [hi]
  exact complexLaurentCoefficient_nat h i

private theorem noisy_mul_star_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem noisy_unit_contact_square (z τ : ℂ) (hz : ‖z‖ = 1) (hτ : ‖τ‖ = 1) :
    (z - τ) ^ 2 = (-τ) * z * ((‖z - τ‖ ^ 2 : ℝ) : ℂ) := by
  have hzz : z * star z = 1 := by rw [noisy_mul_star_norm_sq, hz]; norm_num
  have htt : τ * star τ = 1 := by rw [noisy_mul_star_norm_sq, hτ]; norm_num
  have hdiff : (-τ) * z * star (z - τ) = z - τ := by
    rw [star_sub]
    calc
      _ = -τ * (z * star z) + z * (τ * star τ) := by ring
      _ = _ := by rw [hzz, htt]; ring
  calc
    _ = (z - τ) * ((-τ) * z * star (z - τ)) := by rw [hdiff]; ring
    _ = (-τ) * z * ((z - τ) * star (z - τ)) := by ring
    _ = _ := by rw [noisy_mul_star_norm_sq]

private theorem noisy_unit_contact_power (z τ : ℂ) (hz : ‖z‖ = 1) (hτ : ‖τ‖ = 1) (m : ℕ) :
    (z - τ) ^ (2 * m) = (-τ) ^ m * z ^ m * ((‖z - τ‖ ^ (2 * m) : ℝ) : ℂ) := by
  rw [pow_mul, noisy_unit_contact_square z τ hz hτ, mul_pow, mul_pow]
  push_cast
  rw [pow_mul]

private theorem noisy_true_defect_circle (P : Polynomial ℂ) (d : ℕ) (hdegree : P.natDegree ≤ d)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d).eval z =
      z ^ d * (((1 - ‖P.eval z‖ ^ 2 : ℝ)) : ℂ) := by
  have href : ((P.map (starRingEnd ℂ)).reflect d).eval z = z ^ d * star (P.eval z) := by
    simpa only [conjRevN, starRingEnd_apply] using conjRevN_eval_circle d P hdegree z hz
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, href]
  calc
    _ = z ^ d * (1 - P.eval z * star (P.eval z)) := by ring
    _ = _ := by rw [noisy_mul_star_norm_sq]; push_cast; rfl

/-- Exact ideal quotient is DERIVED from the original finite-Hermitian family.
The true h is a theorem comparison vector, not runtime profile data. Even at the
contact, no zero-remainder or successful-factor-extraction premise is supplied. -/
theorem noisy_finite_profile_ideal_quotient
    (d m : ℕ) (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d - m + 1) → ℂ)
    (hmd : m ≤ d) (hdegree : P.natDegree ≤ d) (hτ : ‖τ‖ = 1) (h0 : (h 0).im = 0)
    (hdef : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 +
      ‖z - τ‖ ^ (2 * m) * (complexLaurentEval h z).re = 1) :
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    let η := (-τ) ^ m
    C η * F = (X - C τ) ^ (2 * m) * noisyClearedProfile h ∧
    C η * (F /ₘ ((X - C τ) ^ (2 * m))) = noisyClearedProfile h := by
  let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
  let η := (-τ) ^ m
  let n := d - m
  have hidentity : C η * F = (X - C τ) ^ (2 * m) * noisyClearedProfile h := by
    apply polynomial_eq_of_unit_circle_eval_eq
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hLreal := noisy_finite_profile_circle_real h h0 z hz
    have hL : (((complexLaurentEval h z).re : ℝ) : ℂ) = complexLaurentEval h z := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using hLreal.symm
    have hdelta : 1 - ‖P.eval z‖ ^ 2 = ‖z - τ‖ ^ (2 * m) * (complexLaurentEval h z).re := by
      linarith [hdef z hz]
    have hF : F.eval z = z ^ d * ((‖z - τ‖ ^ (2 * m) : ℝ) : ℂ) * complexLaurentEval h z := by
      rw [noisy_true_defect_circle P d hdegree z hz, hdelta]
      push_cast
      rw [hL]
      ring
    have hzd : z ^ d = z ^ m * z ^ n := by
      rw [← pow_add]
      congr 1
      dsimp [n]
      omega
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      noisy_cleared_profile_eval h z hz0, noisy_unit_contact_power z τ hz hτ m, hzd]
    dsimp [η, n]
    ring
  have hτ0 : τ ≠ 0 := by intro h; simp [h] at hτ
  have hη : η ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hτ0)
  have hF : F = (X - C τ) ^ (2 * m) * (C (η⁻¹) * noisyClearedProfile h) := by
    calc
      F = C (η⁻¹) * (C η * F) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hη, Polynomial.C_1, one_mul]
      _ = _ := by rw [hidentity]; ring
  have hQ : F /ₘ ((X - C τ) ^ (2 * m)) = C (η⁻¹) * noisyClearedProfile h := by
    rw [hF]
    exact Polynomial.mul_divByMonic_cancel_left _ ((monic_X_sub_C τ).pow (2 * m))
  refine ⟨hidentity, ?_⟩
  change C η * (F /ₘ ((X - C τ) ^ (2 * m))) = _
  rw [hQ, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hη, Polynomial.C_1, one_mul]

private theorem noisy_gamma_data_degree (as : List GaussianRat) (N : ℕ)
    (hlen : as.length = N + 1) : (Qatlib.Concepts.NativeNumerics.PhaseSynthesis.dataPolynomial as).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [Qatlib.Concepts.NativeNumerics.PhaseSynthesis.dataPolynomial_coeff,
    List.getD_eq_default as Qatlib.Concepts.NativeNumerics.PhaseSynthesis.gzero (by omega),
    Qatlib.Concepts.NativeNumerics.PhaseSynthesis.complex_gzero]

private theorem noisy_gamma_packet_degree (a : BoundaryReinsertionPacket) (N : ℕ)
    (hlen : a.coefficients.length = N + 1) : (boundaryReinsertionPolynomial a).natDegree ≤ N := by
  rw [← noisy_packet_data_decode a]
  apply noisy_gamma_data_degree
  simpa only [noisyPacketData, List.length_map] using hlen

private theorem noisy_gamma_defect_degree (d : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
    (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d).natDegree ≤ 2 * d := by
  have hr : ((P.map (starRingEnd ℂ)).reflect d).natDegree ≤ d :=
    Polynomial.natDegree_reflect_le.trans (max_le (le_refl d) (Polynomial.natDegree_map_le.trans hP))
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp only [Polynomial.natDegree_X_pow]
    omega
  · exact Polynomial.natDegree_mul_le.trans (by omega)

private theorem noisy_cleared_profile_symmetry {n : ℕ} (h : Fin (n + 1) → ℂ)
    (h0 : (h 0).im = 0) (k : ℕ) (hk : k ≤ 2 * n) :
    (noisyClearedProfile h).coeff (2 * n - k) = star ((noisyClearedProfile h).coeff k) := by
  rw [noisy_cleared_profile_coeff h _ (by omega), noisy_cleared_profile_coeff h k hk]
  have hi : ((2 * n - k : ℕ) : ℤ) - (n : ℤ) = -((k : ℤ) - (n : ℤ)) := by omega
  rw [hi, noisy_finite_profile_neg h h0]



/-- Full original finite-Hermitian input to the ACTUAL returned profile's Gamma
and circle bounds. The comparison vector h never enters execution. Positivity
requires its own explicit Gamma budget, not merely the locator noise budget. -/
theorem noisy_profile_gamma_correct
    (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d - m + 1) → ℂ)
    (hlen : xs.length = d + 1) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hκ : 0 < κ) (hκB : κ ≤ B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hdegree : P.natDegree ≤ d) (hτ : ‖τ‖ = 1) (h0 : (h 0).im = 0)
    (hdist : (∑ i : Fin (d + 1),
      ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ))
    (hdef : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 +
      ‖z - τ‖ ^ (2 * m) * (complexLaurentEval h z).re = 1)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ (complexLaurentEval h z).re ∧
      (complexLaurentEval h z).re ≤ (B : ℝ))
    (hbudget : (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4) :
    let U := noisyPacketMass d xs + δ
    let ν := (2 * U + δ) * δ
    let Γ : ℚ := ((2 * d).choose (2 * m) : ℚ) * (ν + (2 * d - m : ℕ) * (1 + U ^ 2) * ρ)
    let out := noisyContactProfile xs d m κ B ρ
    let s := fun i : Fin (d - m + 1) => gaussianRatComplex (out.half.getD i.val gzero)
    ‖gaussianRatComplex out.locator.selected‖ = 1 ∧
    ‖gaussianRatComplex out.locator.selected - τ‖ < (ρ : ℝ) ∧
    noisyCoefficientMass (boundaryReinsertionPolynomial out.profile - noisyClearedProfile h) ≤ (Γ : ℝ) ∧
    hermitianProfileMass (fun i => s i - h i) ≤ (Γ : ℝ) ∧
    (∀ z : ℂ, ‖z‖ = 1 → (complexLaurentEval s z).im = 0 ∧
      (κ : ℝ) - (Γ : ℝ) ≤ (complexLaurentEval s z).re ∧
      (complexLaurentEval s z).re ≤ (B : ℝ) + (Γ : ℝ)) ∧
    (Γ ≤ κ / 2 → ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) / 2 ≤ (complexLaurentEval s z).re) := by
  let out := noisyContactProfile xs d m κ B ρ
  let n := d - m
  let σ := gaussianRatComplex out.locator.selected
  let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
  let qτ := F /ₘ ((X - C τ) ^ (2 * m))
  let J := dataPolynomial out.phased
  let R := boundaryReinsertionPolynomial out.profile
  let Rh := noisyClearedProfile h
  let s := fun i : Fin (n + 1) => gaussianRatComplex (out.half.getD i.val gzero)
  let U := noisyPacketMass d xs + δ
  let ν := (2 * U + δ) * δ
  let Cb : ℝ := (2 * d).choose (2 * m)
  let M : ℝ := 1 + (U : ℝ) ^ 2
  let E : ℝ := Cb * ((ν : ℝ) + ((2 * d - 2 * m : ℕ) : ℝ) * M * (ρ : ℝ))
  let T : ℝ := Cb * M
  let Γ : ℚ := ((2 * d).choose (2 * m) : ℚ) * (ν + (2 * d - m : ℕ) * (1 + U ^ 2) * ρ)
  obtain ⟨hσ, hnear, hqerror⟩ := noisy_profile_quotient_source_error d m xs κ B ρ δ P τ
    (fun z => (complexLaurentEval h z).re) hlen hm hmd hκ hκB hρ hρ1 hδ hdegree hτ hdist hdef hH hbudget
  obtain ⟨hlocid, hrpos, hrval, hsrcpos, hsrclen, hsrcval, hqpos, hqlen, hqval,
    hjslen, hjsval, hprofpos, hproflen, hprofval, hhalflen, hhalf, hDC⟩ :=
      noisy_contact_profile_algebra d m xs κ B ρ hlen hmd
  have hideal : C ((-τ) ^ m) * qτ = Rh :=
    (noisy_finite_profile_ideal_quotient d m P τ h hmd hdegree hτ h0 hdef).2
  have hqτ : noisyCoefficientMass qτ ≤ T :=
    (noisy_power_quotient_mass F (2 * d) (2 * m) τ (noisy_gamma_defect_degree d P hdegree) hτ).trans
      (mul_le_mul_of_nonneg_left (noisy_original_defect_mass d xs δ P hlen hdegree hδ hdist) (Nat.cast_nonneg _))
  have hJval : J = C ((-σ) ^ m) * boundaryReinsertionPolynomial out.quotient := by
    change dataPolynomial out.phased = C ((-σ) ^ m) * boundaryReinsertionPolynomial out.quotient
    rw [hqval]
    exact hjsval
  have hphase := noisy_phase_mass_error (boundaryReinsertionPolynomial out.quotient) qτ σ τ m E T (ρ : ℝ)
    hσ hτ hqerror hqτ hnear.le
  have hidx : ((2 * d - 2 * m : ℕ) : ℝ) + (m : ℝ) = ((2 * d - m : ℕ) : ℝ) := by
    exact_mod_cast (show (2 * d - 2 * m) + m = 2 * d - m by omega)
  have hΓ : E + (m : ℝ) * (ρ : ℝ) * T = (Γ : ℝ) := by
    calc
      _ = Cb * ((ν : ℝ) + (((2 * d - 2 * m : ℕ) : ℝ) + (m : ℝ)) * M * (ρ : ℝ)) := by dsimp [E, T]; ring
      _ = _ := by rw [hidx]; dsimp [Γ, Cb, M]; push_cast; ring
  have hJerror : noisyCoefficientMass (J - Rh) ≤ (Γ : ℝ) := by
    rw [← hJval, hideal] at hphase
    exact hphase.trans_eq hΓ
  have hJcap : J.natDegree ≤ 2 * n := noisy_gamma_data_degree out.phased (2 * n) hjslen
  have hRcap : R.natDegree ≤ 2 * n := noisy_gamma_packet_degree out.profile (2 * n) hproflen
  have hRhcap : Rh.natDegree ≤ 2 * n := noisy_cleared_profile_degree h
  have hRproj : R = noisyProfileProjection n J := by
    change boundaryReinsertionPolynomial out.profile = _
    rw [← hjsval] at hprofval
    exact hprofval
  have hRhproj : noisyProfileProjection n Rh = Rh := by
    dsimp [noisyProfileProjection, Rh]
    rw [noisy_cleared_profile_reflect h h0, mul_add, ← add_mul, ← Polynomial.C_add]
    norm_num
  have hfull : noisyCoefficientMass (R - Rh) ≤ (Γ : ℝ) := by
    have hp := noisy_projection_mass_difference n J Rh hJcap hRhcap
    rw [← hRproj, hRhproj] at hp
    exact hp.trans hJerror
  let Fdiff := R - Rh
  have hdiffcap : Fdiff.natDegree ≤ 2 * n := (Polynomial.natDegree_sub_le R Rh).trans (max_le hRcap hRhcap)
  have hRsym (k : ℕ) (hk : k ≤ 2 * n) : R.coeff (2 * n - k) = star (R.coeff k) := by
    rw [hRproj]
    exact noisy_projection_coefficient_symmetry n J k hk
  have hdiffsym (k : ℕ) (hk : k ≤ 2 * n) : Fdiff.coeff (2 * n - k) = star (Fdiff.coeff k) := by
    change (R - Rh).coeff (2 * n - k) = star ((R - Rh).coeff k)
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hRsym k hk, noisy_cleared_profile_symmetry h h0 k hk, star_sub]
  have hvec : (fun i : Fin (n + 1) => s i - h i) = (fun i => Fdiff.coeff (n + i.val)) := by
    funext i
    change s i - h i = (R - Rh).coeff (n + i.val)
    rw [Polynomial.coeff_sub, ← hhalf i, noisy_cleared_profile_half h i]
  have hmass : hermitianProfileMass (fun i => s i - h i) ≤ (Γ : ℝ) := by
    rw [hvec, noisy_centered_profile_mass Fdiff n hdiffcap hdiffsym]
    exact hfull
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) : (complexLaurentEval s z).im = 0 ∧
      (κ : ℝ) - (Γ : ℝ) ≤ (complexLaurentEval s z).re ∧
      (complexLaurentEval s z).re ≤ (B : ℝ) + (Γ : ℝ) := by
    have heval := (noisy_profile_centered_evaluation d m xs κ B ρ hlen hmd).2 z hz
    have hreal : (complexLaurentEval s z).im = 0 := by rw [heval]; rfl
    have he : ‖complexLaurentEval s z - complexLaurentEval h z‖ ≤ (Γ : ℝ) := by
      rw [← complex_laurent_sub]
      exact (hermitian_profile_circle_norm (fun i => s i - h i) z hz).trans hmass
    have hre : |(complexLaurentEval s z).re - (complexLaurentEval h z).re| ≤ (Γ : ℝ) := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (complexLaurentEval s z - complexLaurentEval h z)).trans he
    have ha := abs_le.mp hre
    have hb := hH z hz
    exact ⟨hreal, by linarith, by linarith⟩
  refine ⟨hσ, hnear, hfull, hmass, hcircle, ?_⟩
  intro hsmall z hz
  have hsmallR : (Γ : ℝ) ≤ (κ : ℝ) / 2 := by exact_mod_cast hsmall
  have hlo := (hcircle z hz).2.1
  linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
