import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteLogModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwise
set_option backward.isDefEq.respectTransparency false
/-! The actual zero-floor integer has a strict gap from the original input
margin; the same live logarithm receives it, without a positivity oracle. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G493: actual binary squares, with no positive floor hidden in the DC word. -/
theorem strict_finite_defect_value (a : ℕ) (x : GaussianDyadicScalar) :
    (gaussianBinaryDefectCore 1 ((2 : ℤ) ^ (2 * a)) x).value = strictFiniteDefect a x ∧
    (strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) = 1 - ‖gaussianScalarDecode a x‖ ^ 2 := by
  constructor
  · simp only [gaussianBinaryDefectCore, strictFiniteDefect, (gaussian_signed_mul_certificate _ _).1, one_mul]
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [strictFiniteDefect, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, gaussianScalarDecode]
    rw [show 2 * a = a * 2 by omega, pow_mul]
    field_simp

/-- Margin survives squaring before rounding is considered. -/
theorem strict_finite_true_gap (u : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) :
    1 / (2 : ℝ) ^ u ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 := by
  let η : ℝ := 1 / (2 : ℝ) ^ u
  have hp : 0 < η := by dsimp only [η]; positivity
  have h1 : η ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hsq : ‖z‖ ^ 2 ≤ (1-η)^2 := by nlinarith [norm_nonneg z]
  have hηsq : η^2 ≤ η := by nlinarith
  constructor <;> nlinarith only [hsq,hηsq,sq_nonneg ‖z‖]

/-- G497: log amplitude is controlled by margin, independently of degree. -/
theorem strict_finite_log_bound (u : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) :
    1 / (2 : ℝ) ^ u ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 ∧
    |Real.log (1 - ‖z‖ ^ 2)| ≤ (u : ℝ) + 1 := by
  have hg := strict_finite_true_gap u z hz
  have hη : 0 < 1/(2:ℝ)^u := by positivity
  have hF := hη.trans_le hg.1
  have hlo := Real.log_le_log hη hg.1
  have hhi := Real.log_le_log hF hg.2
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  rw [one_div, Real.log_inv, Real.log_pow] at hlo
  rw [Real.log_one] at hhi
  have hm := mul_le_mul_of_nonneg_left hl2 (show (0:ℝ) ≤ u by positivity)
  refine ⟨hg.1,hg.2,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [show (0:ℝ) ≤ u by positivity]

/-- G494: the first-sample error leaves a positive actual zero-floor numerator. -/
theorem strict_finite_defect_positive (a u b : ℕ) (x : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u)
    (he : ‖gaussianScalarDecode a x - z‖ ≤ 1 / (2 : ℝ) ^ (u + b + 6)) :
    0 < strictFiniteDefect a x ∧
    (1 / (2 : ℝ) ^ u) / 2 ≤ (strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) ∧
    |(strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) - (1 - ‖z‖ ^ 2)| ≤
      3 / (2 : ℝ) ^ (u + b + 6) := by
  let η : ℝ := 1 / (2:ℝ)^u
  let E : ℝ := 1 / (2:ℝ)^(u+b+6)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hE1 : E ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hz1 : ‖z‖ ≤ 1 := hz.trans (sub_le_self _ hη.le)
  have hs := squared_norm_error_of_norm_error z (gaussianScalarDecode a x) 1 E hE hz1
    (by rwa [norm_sub_rev])
  have hdiff : |(strictFiniteDefect a x : ℝ)/(2:ℝ)^(2*a)-(1-‖z‖^2)| ≤ 3*E := by
    rw [(strict_finite_defect_value a x).2]
    rw [show 1-‖gaussianScalarDecode a x‖^2-(1-‖z‖^2)=‖z‖^2-‖gaussianScalarDecode a x‖^2 by ring,abs_sub_comm]
    exact hs.trans (by nlinarith only [hE,hE1])
  have hsmall : 3*E ≤ η/2 := by
    have hpow : (2:ℝ)^u*64 ≤ (2:ℝ)^(u+b+6) := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show u+6 ≤ u+b+6 by omega)
      simpa only [pow_add,show (2:ℝ)^6=64 by norm_num] using h
    have hh : E ≤ η/64 := by
      have h := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^u*64) hpow
      simpa only [E,η,one_div,div_eq_mul_inv,mul_inv,mul_assoc] using h
    nlinarith only [hh,hη]
  have hgap : η/2 ≤ (strictFiniteDefect a x : ℝ)/(2:ℝ)^(2*a) := by
    have hg := (strict_finite_true_gap u z hz).1
    have hh := (abs_le.mp hdiff).1
    change η ≤ 1-‖z‖^2 at hg
    linarith
  have hpos : (0:ℝ) < (strictFiniteDefect a x : ℝ) := by
    have hden : 0 < (2:ℝ)^(2*a) := by positivity
    have hh := (le_div_iff₀ hden).mp hgap
    exact (mul_pos (by positivity : 0 < η/2) hden).trans_le hh
  exact ⟨by exact_mod_cast hpos,hgap,by simpa only [E,mul_one_div] using hdiff⟩

/-- Full live log value erasure, retaining the original counted record. -/
theorem strict_finite_live_log_value (e v b : ℕ) :
    (gaussianIntegerLogLive e v b).previous.value.value = gaussianDyadicLog e v b := by
  rw [gaussian_integer_log_live_previous,gaussian_scan_integer_log_value,gaussian_counted_integer_log_value]

private theorem zero_log_of_sample (a s b : ℕ) (u : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ s)
    (he : ‖gaussianScalarDecode a u - z‖ ≤ 1 / (2 : ℝ) ^ (s + b + 6)) :
    0 < strictFiniteDefect a u ∧
    ‖gaussianScalarDecode b (gaussianDyadicLog (2 * a)
        (strictFiniteDefect a u).toNat b) -
      ((Real.log (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := by
  let η : ℝ := 1 / (2 : ℝ) ^ s
  let T : ℝ := 1 / (2 : ℝ) ^ b
  let δ : ℝ := 1 / (2 : ℝ) ^ (s + b + 6)
  let v := strictFiniteDefect a u
  let q : ℝ := (v.toNat : ℝ) / (2 : ℝ) ^ (2 * a)
  let F : ℝ := 1 - ‖z‖ ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hδeq : δ = η * T / 64 := by
    dsimp [δ, η, T]
    rw [pow_add, pow_add]
    norm_num
    ring
  have hpos := strict_finite_defect_positive a s b u z hz he
  have hv : (v.toNat : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos.1.le
  have hq : q = 1 - ‖gaussianScalarDecode a u‖ ^ 2 := by
    dsimp [q]
    rw [hv, (strict_finite_defect_value a u).2]
  have hgap : η / 2 ≤ q := by dsimp [q]; rw [hv]; exact hpos.2.1
  have hF : η / 2 ≤ F := by
    dsimp [F]
    have hg := (strict_finite_true_gap s z hz).1
    change η ≤ 1 - ‖z‖ ^ 2 at hg
    linarith
  have hs := squared_norm_error_of_norm_error z (gaussianScalarDecode a u) 1 δ hδ (hz.trans (sub_le_self _ hη.le))
    (by rwa [norm_sub_rev])
  have hdiff : |q - F| ≤ 3 * δ := by
    rw [hq]
    dsimp only [F]
    rw [show 1 - ‖gaussianScalarDecode a u‖ ^ 2 - (1 - ‖z‖ ^ 2) =
      ‖z‖ ^ 2 - ‖gaussianScalarDecode a u‖ ^ 2 by ring, abs_sub_comm]
    exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ])
  have hlog : |Real.log q - Real.log F| ≤ T / 4 := by
    apply (gaussian_log_lipschitz q F (η / 2) (by positivity) hgap hF).trans
    calc
      _ ≤ (3 * δ) / (η / 2) := div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ T / 4 := by rw [hδeq]; field_simp; nlinarith
  have hvI : 0 < v := hpos.1
  have happrox := gaussian_dyadic_log_error_split (2 * a) v.toNat b (by omega)
  have hqtr : 1 / (2 : ℝ) ^ (b + 2) = T / 4 := by
    dsimp [T]
    rw [pow_add]
    norm_num
    ring
  refine ⟨hpos.1, ?_⟩
  calc
    _ = ‖(gaussianScalarDecode b (gaussianDyadicLog (2 * a) v.toNat b) - (Real.log q : ℂ)) +
        ((Real.log q : ℂ) - (Real.log F : ℂ))‖ := by congr 1; ring
    _ ≤ ‖gaussianScalarDecode b (gaussianDyadicLog (2 * a) v.toNat b) - (Real.log q : ℂ)‖ +
        ‖(Real.log q : ℂ) - (Real.log F : ℂ)‖ := norm_add_le _ _
    _ ≤ (T + 1 / (2 : ℝ) ^ (b + 2)) + T / 4 := add_le_add happrox (by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hlog)
    _ ≤ _ := by
      rw [hqtr, show 2 / (2 : ℝ) ^ b = 2 * T by dsimp [T]; ring]
      linarith

/-- G495: the same positive integer drives the full live-log return record. -/
theorem strict_finite_live_log_error (a u b : ℕ) (x : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u)
    (he : ‖gaussianScalarDecode a x - z‖ ≤ 1 / (2 : ℝ) ^ (u + b + 6)) :
    let v := (strictFiniteDefect a x).toNat
    let r := gaussianIntegerLogLive (2 * a) v b
    0 < v ∧ r.previous = gaussianScanIntegerLog (2 * a) v b ∧
    ‖gaussianScalarDecode b r.previous.value.value -
      ((Real.log (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := by
  have h := zero_log_of_sample a u b x z hz he
  refine ⟨by omega,gaussian_integer_log_live_previous _ _ _,?_⟩
  rw [strict_finite_live_log_value]
  exact h.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
