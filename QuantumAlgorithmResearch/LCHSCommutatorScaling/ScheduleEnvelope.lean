import QuantumAlgorithmResearch.LCHSCommutatorScaling.ScheduleEnvelopeModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedCoefficients
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TightRadius
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Explicit logarithmic bounds for the actual parameter schedules.
The envelope controls numerical magnitudes and the gap; it does not replace
input numerator/denominator bit lengths in a total-time statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

private theorem envelope_add (E : ℚ) (hE : 2 ≤ E) (x y : ℚ) (i j : ℕ)
    (hx : x ≤ E^i) (hy : y ≤ E^j) : x+y ≤ E^(max i j+1) := by
  have hE1 : 1 ≤ E := by linarith
  have hi := pow_le_pow_right₀ hE1 (le_max_left i j)
  have hj := pow_le_pow_right₀ hE1 (le_max_right i j)
  calc
    x+y ≤ 2*E^(max i j) := by linarith
    _ ≤ E*E^(max i j) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = E^(max i j+1) := by rw [pow_succ]; ring

private theorem envelope_mul (E : ℚ) (hE : 0 ≤ E) (x y : ℚ) (i j : ℕ)
    (hx : x ≤ E^i) (hy : y ≤ E^j) (hy0 : 0 ≤ y) : x*y ≤ E^(i+j) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy0 (pow_nonneg hE i)

private theorem envelope_bits (E x : ℚ) (hE : 0 ≤ E) (i : ℕ)
    (hx : x ≤ E^i) : rationalPrecisionBits x ≤ i * rationalPrecisionBits E := by
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  have h := hx.trans (pow_le_pow_left₀ hE (rational_precision_bits_bound E) i)
  push_cast
  rw [Nat.mul_comm i (rationalPrecisionBits E), pow_mul]
  exact h

/-- G52: the actual schedules are logarithmic in the explicit envelope. -/
theorem rational_parameter_schedule_envelope :
    ∀ (a ω t ε ζ : ℚ), 0 < a → a < ω → 0 < ε → ε ≤ 1 → 0 < ζ → ζ < 1 →
      let E := rationalParameterEnvelope a ω t ε ζ
      let b := rationalPrecisionBits E
      2 ≤ E ∧
      rationalCoefficientFrequencyBits a ω t ε ≤ 19 * b ∧
      rationalCoefficientPhaseScale a ω t ε ≤ 3 * b ∧
      rationalCoefficientPhasePrecision a ω t ε ≤ 21 * b + 2 ∧
      rationalGeneratedPrepareBits a ω ε ≤ 22 * b ∧
      rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ≤ 14 * b ∧
      rationalRetryFuel ζ ≤ 8 * b := by
  intro a ω t ε ζ ha haω hε hε1 hζ hζ1
  let E := rationalParameterEnvelope a ω t ε ζ
  let b := rationalPrecisionBits E
  let L := rationalFrequencyLower a ω
  let R := rationalFamilyRadius a ω
  let F := rationalFrequencySensitivity a ω t
  have hω : 0 < ω := ha.trans haω
  have hgap : 0 < ω^2-a^2 := by nlinarith
  have hεi : 0 < 1/ε := one_div_pos.mpr hε
  have hgi : 0 < 1/(ω^2-a^2) := one_div_pos.mpr hgap
  have hζi : 0 < 1/ζ := one_div_pos.mpr hζ
  have hE : 2 ≤ E := by
    dsimp [E, rationalParameterEnvelope]
    linarith [abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hE0 : 0 ≤ E := by linarith
  have hE1 : 1 ≤ E := by linarith
  have haE : a ≤ E^1 := by
    simp only [pow_one]
    dsimp [E, rationalParameterEnvelope]
    linarith [le_abs_self a, abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hωE : ω ≤ E^1 := by
    simp only [pow_one]
    dsimp [E, rationalParameterEnvelope]
    linarith [le_abs_self ω, abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have htE : |t| ≤ E^1 := by
    simp only [pow_one]
    dsimp [E, rationalParameterEnvelope]
    linarith [abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hεE : 1/ε ≤ E^1 := by
    simp only [pow_one]
    dsimp [E, rationalParameterEnvelope]
    linarith [abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hgE : 1/(ω^2-a^2) ≤ E^1 := by
    simp only [pow_one]
    dsimp [E, rationalParameterEnvelope]
    linarith [abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hζE : 1/ζ ≤ E := by
    dsimp [E, rationalParameterEnvelope]
    linarith [abs_nonneg a, abs_nonneg ω, abs_nonneg t]
  have hL : 0 < L := div_pos hgap hω
  have hLi : 1/L ≤ E^2 := by
    have he : 1/L = ω*(1/(ω^2-a^2)) := by dsimp [L, rationalFrequencyLower]; field_simp
    rw [he]
    exact envelope_mul E hE0 _ _ 1 1 hωE hgE hgi.le
  have hsum : |ω|+|a| ≤ E^2 := by
    have hh := envelope_add E hE ω a 1 1 hωE haE
    simpa [abs_of_pos hω, abs_of_pos ha] using hh
  have hsum0 : 0 ≤ |ω|+|a| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : R ≤ E^5 := by
    have hz := envelope_mul E hE0 (|ω|+|a|) (1/L) 2 2 hsum hLi (by positivity)
    have hh := envelope_add E hE 1 ((|ω|+|a|)*(1/L)) 0 4 (by simp) hz
    simpa [R, L, rationalFrequencyLower, rationalFamilyRadius, div_eq_mul_inv, one_mul] using hh
  have hR0 : 0 ≤ R := by dsimp [R, rationalFamilyRadius]; positivity
  have htL : |t|/L ≤ E^3 := by
    simpa only [div_eq_mul_inv, one_mul] using
      envelope_mul E hE0 |t| (1/L) 1 2 htE hLi (by positivity)
  have hLsq : 1/L^2 ≤ E^4 := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 1/L) hLi 2
    simpa only [div_pow, one_pow, ← pow_mul] using hh
  have hF : F ≤ E^8 := by
    have hz := envelope_add E hE (|t|/L) (1/L^2) 3 4 htL hLsq
    have hm := envelope_mul E hE0 (|ω|+|a|) (|t|/L+1/L^2) 2 5 hsum hz (by positivity)
    have hh := envelope_add E hE |t| ((|ω|+|a|)*(|t|/L+1/L^2)) 1 7 htE hm
    exact hh
  have hF0 : 0 ≤ F := by dsimp [F, rationalFrequencySensitivity]; positivity
  have h16 : (16:ℚ) ≤ E^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) hE 4
    norm_num at hh ⊢
    exact hh
  have h1024 : (1024:ℚ) ≤ E^10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) hE 10
    norm_num at hh ⊢
    exact hh
  have hkarg : 16*ω*R*F/ε ≤ E^19 := by
    have h1 := envelope_mul E hE0 16 ω 4 1 h16 hωE hω.le
    have h2 := envelope_mul E hE0 (16*ω) R 5 5 h1 hR hR0
    have h3 := envelope_mul E hE0 (16*ω*R) F 10 8 h2 hF hF0
    simpa only [div_eq_mul_inv, one_mul] using
      envelope_mul E hE0 (16*ω*R*F) (1/ε) 18 1 h3 hεE hεi.le
  have hk : rationalCoefficientFrequencyBits a ω t ε ≤ 19*b :=
    envelope_bits E _ hE0 19 hkarg
  obtain ⟨_, _, _, _, _, _, hupper, _⟩ :=
    rational_frequency_actual_bounds_and_precision a ω ha haω
  have hu : rationalCoefficientFrequency a ω t ε ≤ ω := (hupper _).2.1
  have hu0 : 0 ≤ rationalCoefficientFrequency a ω t ε := by
    dsimp [rationalCoefficientFrequency, rationalFrequencyUpper]
    have hh := rational_sqrt_bracket_actual_interval_and_comparisons
      (rationalFrequencyRatio a ω) (rationalCoefficientFrequencyBits a ω t ε)
      (rational_frequency_actual_bounds_and_precision a ω ha haω).1.le
      (rational_frequency_actual_bounds_and_precision a ω ha haω).2.1.le
    exact mul_nonneg hω.le (hh.1.trans hh.2.1)
  have hθ : |rationalCoefficientFrequency a ω t ε*t| ≤ E^2 := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact envelope_mul E hE0 _ _ 1 1 (hu.trans hωE) htE (abs_nonneg t)
  have hsarg : 2*|rationalCoefficientFrequency a ω t ε*t| ≤ E^3 := by
    exact envelope_mul E hE0 _ _ 1 2 (by simpa using hE) hθ (abs_nonneg _)
  have hs : rationalCoefficientPhaseScale a ω t ε ≤ 3*b := envelope_bits E _ hE0 3 hsarg
  have hparg : 16*R^2/ε ≤ E^15 := by
    have hsq := pow_le_pow_left₀ hR0 hR 2
    have hsq' : R^2 ≤ E^10 := by simpa only [← pow_mul] using hsq
    have h1 := envelope_mul E hE0 16 (R^2) 4 10 h16 hsq' (sq_nonneg R)
    simpa only [div_eq_mul_inv, one_mul] using
      envelope_mul E hE0 (16*R^2) (1/ε) 14 1 h1 hεE hεi.le
  have hp : rationalCoefficientPhasePrecision a ω t ε ≤ 21*b+2 := by
    have hh := envelope_bits E _ hE0 15 hparg
    dsimp only [R] at hh
    dsimp [rationalCoefficientPhasePrecision]
    omega
  have hRadd : R+1 ≤ E^6 := by
    simpa using envelope_add E hE R 1 5 0 hR (by simp)
  have hprepArg : 1024*R*(R+1)/ε ≤ E^22 := by
    have h1 := envelope_mul E hE0 1024 R 10 5 h1024 hR hR0
    have h2 := envelope_mul E hE0 (1024*R) (R+1) 15 6 h1 hRadd (by positivity)
    simpa only [div_eq_mul_inv, one_mul] using
      envelope_mul E hE0 (1024*R*(R+1)) (1/ε) 21 1 h2 hεE hεi.le
  have hprep : rationalGeneratedPrepareBits a ω ε ≤ 22*b :=
    envelope_bits E _ hE0 22 hprepArg
  have hR1 : rationalTightFamilyRadius a ω t ε ≤ 2*R := by
    have h1 := (rational_tight_radius_bounds a ω t ε ha haω hε hε1).2.2.2.2
    have h2 := (rational_generated_coefficient_error a ω t ε ha haω hε hε1).2.1
    have hh := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast hh
  have hR1zero : 0 ≤ rationalTightFamilyRadius a ω t ε := by
    have hL1 := (rational_tight_radius_bounds a ω t ε ha haω hε hε1).1
    dsimp [rationalTightFamilyRadius]
    positivity
  have hR1E : rationalTightFamilyRadius a ω t ε ≤ E^6 :=
    hR1.trans (envelope_mul E hE0 2 R 1 5 (by simpa using hE) hR hR0)
  have hwindowArg : 4*(rationalTightFamilyRadius a ω t ε)^2 ≤ E^14 := by
    have h4 : (4:ℚ) ≤ E^2 := by nlinarith
    have hs := pow_le_pow_left₀ hR1zero hR1E 2
    have hs' : (rationalTightFamilyRadius a ω t ε)^2 ≤ E^12 := by
      simpa only [← pow_mul] using hs
    exact envelope_mul E hE0 _ _ 2 12 h4 hs' (sq_nonneg _)
  have hwindow : rationalAmplificationBits (rationalTightFamilyRadius a ω t ε) ≤ 14*b :=
    envelope_bits E _ hE0 14 hwindowArg
  have hretry : rationalRetryFuel ζ ≤ 8*b := by
    have hh := envelope_bits E (1/ζ) hE0 1 (by simpa using hζE)
    dsimp [rationalRetryFuel]
    omega
  exact ⟨hE, hk, hs, hp, hprep, hwindow, hretry⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
