import QuantumAlgorithmResearch.DenseHistory.CertifiedPhase
import QuantumAlgorithmResearch.DenseHistory.DigitalParameters
import QuantumAlgorithmResearch.DenseHistory.CertifiedPauliReadout
import QuantumAlgorithmResearch.DenseHistory.PreparedPauliReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath

/-! Integral coefficients are computed from exact rational inputs. The phase
generator scales according to input bit length and rounds after every squaring;
the returned coefficients share a dyadic denominator. Error statements use
the physical integral, including its separate zero-frequency branch. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def automaticPhase (θ : ℚ) (r : ℕ) : GaussianRat :=
  rationalPhaseApprox θ (phaseScale θ) (phasePrecision θ r)

def digitalIsingCoeff (b T : ℚ) (r q : ℕ) : GaussianRat :=
  if b = 0 then (dyadicFloor q T, 0)
  else
    let z := automaticPhase (2*b*T) r
    (dyadicFloor q (z.2/(2*b)), dyadicFloor q ((1-z.1)/(2*b)))

/-- Input-derived work parameters discharge the scale and stability checks. -/
theorem automatic_phase_error (θ : ℚ) (r : ℕ) :
    ‖gaussianRatComplex (automaticPhase θ r) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      1 / (2 : ℝ)^r := by
  have hbudget : (4:ℚ)^(phaseScale θ+1)/(2:ℚ)^(phasePrecision θ r) ≤ 1 := by
    rw [phase_precision_budget]
    apply div_le_one_of_le₀
    · exact one_le_pow₀ (by norm_num)
    · positivity
  have h := rational_phase_approx_error θ (phaseScale θ) (phasePrecision θ r)
    (phase_precision_positive θ r) (phase_scale_valid θ) hbudget
  have hid : (4:ℝ)^(phaseScale θ+1)/(2:ℝ)^(phasePrecision θ r) = 1/(2:ℝ)^r := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) (phase_precision_budget θ r)
    push_cast at hh
    exact hh
  rw [hid] at h
  exact h

private theorem gaussian_re (z : GaussianRat) : (gaussianRatComplex z).re = (z.1:ℝ) := by
  simp only [gaussianRatComplex, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem gaussian_im (z : GaussianRat) : (gaussianRatComplex z).im = (z.2:ℝ) := by
  simp only [gaussianRatComplex, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, zero_add, add_zero]

private theorem rational_integral_value (z : GaussianRat) (b : ℚ) (hb : b ≠ 0) :
    gaussianRatComplex (z.2/(2*b), (1-z.1)/(2*b)) =
      (gaussianRatComplex z - 1)/(Complex.I*(2*(b:ℂ))) := by
  have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  apply (eq_div_iff (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hbc))).mpr
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, gaussian_re, gaussian_im,
      Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    push_cast <;> field_simp [hbr] <;> ring

private theorem rational_integral_phase_error (b T : ℚ) (r : ℕ) (hb : b ≠ 0) :
    ‖gaussianRatComplex
        ((automaticPhase (2*b*T) r).2/(2*b), (1-(automaticPhase (2*b*T) r).1)/(2*b)) -
      phaseIntegral (2*(b:ℝ)) (T:ℝ)‖ ≤ (1/(2:ℝ)^r)/|2*(b:ℝ)| := by
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hfreq : 2*(b:ℝ) ≠ 0 := mul_ne_zero (by norm_num) hbr
  rw [rational_integral_value _ b hb, phaseIntegral, if_neg hfreq]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ratCast]
  rw [← sub_div]
  have hθ : Complex.I * ((2*b*T:ℚ):ℂ) =
      Complex.I * (2*(b:ℂ)) * (T:ℂ) := by push_cast; ring
  rw [show (gaussianRatComplex (automaticPhase (2*b*T) r) - 1) -
      (Complex.exp (Complex.I * (2*(b:ℂ)) * (T:ℂ)) - 1) =
      gaussianRatComplex (automaticPhase (2*b*T) r) -
        Complex.exp (Complex.I * (2*(b:ℂ)) * (T:ℂ)) by ring]
  rw [norm_div, norm_mul, Complex.norm_I, one_mul]
  have he := automatic_phase_error (2*b*T) r
  rw [hθ] at he
  rw [norm_mul, Complex.norm_two, Complex.norm_ratCast]
  simpa only [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)] using
    div_le_div_of_nonneg_right he (abs_nonneg (2*(b:ℝ)))

/-- Actual dyadic quadratures, with phase error and final rounding separated. -/
theorem digital_ising_coefficient_error (b T : ℚ) (r q : ℕ) (hb : b ≠ 0) :
    |((digitalIsingCoeff b T r q).1 : ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).re| ≤
        1/(2:ℝ)^q + (1/(2:ℝ)^r)/|2*(b:ℝ)| ∧
    |((digitalIsingCoeff b T r q).2 : ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).im| ≤
        1/(2:ℝ)^q + (1/(2:ℝ)^r)/|2*(b:ℝ)| := by
  let z := automaticPhase (2*b*T) r
  have he := rational_integral_phase_error b T r hb
  have hre : |((z.2/(2*b):ℚ):ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).re| ≤
      (1/(2:ℝ)^r)/|2*(b:ℝ)| := by
    have hh := (Complex.abs_re_le_norm
      (gaussianRatComplex (z.2/(2*b),(1-z.1)/(2*b)) -
        phaseIntegral (2*(b:ℝ)) (T:ℝ))).trans he
    simpa only [Complex.sub_re, gaussian_re] using hh
  have him : |(((1-z.1)/(2*b):ℚ):ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).im| ≤
      (1/(2:ℝ)^r)/|2*(b:ℝ)| := by
    have hh := (Complex.abs_im_le_norm
      (gaussianRatComplex (z.2/(2*b),(1-z.1)/(2*b)) -
        phaseIntegral (2*(b:ℝ)) (T:ℝ))).trans he
    simpa only [Complex.sub_im, gaussian_im] using hh
  constructor
  · simp only [digitalIsingCoeff, if_neg hb]
    have ht := abs_sub_le ((dyadicFloor q (z.2/(2*b)):ℚ):ℝ)
      ((z.2/(2*b):ℚ):ℝ) (phaseIntegral (2*(b:ℝ)) (T:ℝ)).re
    exact ht.trans (add_le_add (dyadicFloor_error q _) hre)
  · simp only [digitalIsingCoeff, if_neg hb]
    have ht := abs_sub_le ((dyadicFloor q ((1-z.1)/(2*b)):ℚ):ℝ)
      (((1-z.1)/(2*b):ℚ):ℝ) (phaseIntegral (2*(b:ℝ)) (T:ℝ)).im
    exact ht.trans (add_le_add (dyadicFloor_error q _) him)

theorem digital_ising_zero_error (T : ℚ) (r q : ℕ) :
    |((digitalIsingCoeff 0 T r q).1 : ℝ) - (T:ℝ)| ≤ 1/(2:ℝ)^q ∧
      (digitalIsingCoeff 0 T r q).2 = 0 := by
  simp only [digitalIsingCoeff, if_pos rfl, Prod.fst, Prod.snd]
  exact ⟨dyadicFloor_error q T, rfl⟩

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

/-- An explicit gap turns the generated phase precision into uniform
quadrature certificates. The denominator is the frequency gap 2Δ. -/
theorem digital_ising_field_error (field : S → ℚ) (T : ℚ) (r q : ℕ) (Δ τ : ℝ)
    (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |(field s:ℝ)|)
    (hprecision : 1/(2:ℝ)^q + (1/(2:ℝ)^r)/(2*Δ) ≤ τ) (s : S) :
    |((digitalIsingCoeff (field s) T r q).1:ℝ) -
      isingCosCoeff (fun s => (field s:ℝ)) (T:ℝ) s| ≤ τ ∧
    |((digitalIsingCoeff (field s) T r q).2:ℝ) -
      isingSinCoeff (fun s => (field s:ℝ)) (T:ℝ) s| ≤ τ := by
  have hb : field s ≠ 0 := by
    intro he
    have := hgap s
    rw [he] at this
    norm_num at this
    linarith
  have hden : 2*Δ ≤ |2*(field s:ℝ)| := by
    rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [hgap s]
  have hphase : (1/(2:ℝ)^r)/|2*(field s:ℝ)| ≤ (1/(2:ℝ)^r)/(2*Δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hbound : 1/(2:ℝ)^q + (1/(2:ℝ)^r)/|2*(field s:ℝ)| ≤ τ :=
    (add_le_add (le_refl _) hphase).trans hprecision
  have he := digital_ising_coefficient_error (field s) T r q hb
  exact ⟨he.1.trans hbound, he.2.trans hbound⟩

/-- The estimator uses the computed rational table; no coefficient-accuracy
certificate is supplied by the caller. -/
theorem digital_ising_integral_median_error (base : S × E → ℝ) (field : S → ℚ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T : ℚ)
    (Δ ε τ : ℝ) (r q L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |(field s:ℝ)|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hprecision : 1/(2:ℝ)^q + (1/(2:ℝ)^r)/(2*Δ) ≤ τ)
    (hsamples : 8*(min |(T:ℝ)| (1/Δ)+2*τ)^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ < |(localPauliLaw ψ hψ).medianOfMeans
          (pauliScore (fun s => ((digitalIsingCoeff (field s) T r q).1:ℝ))
            (fun s => ((digitalIsingCoeff (field s) T r q).2:ℝ))) ω -
          isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw ψ hψ).probOf (ω i)) ≤ 3^(M/2)/2^M := by
  exact local_pauli_certified_integral_median_error base (fun s => (field s:ℝ)) ψ hψ
    (fun s => ((digitalIsingCoeff (field s) T r q).1:ℝ))
    (fun s => ((digitalIsingCoeff (field s) T r q).2:ℝ))
    (T:ℝ) Δ ε τ L M hΔ hgap hL hM hε hτ
    (fun s => (digital_ising_field_error field T r q Δ τ hΔ hgap hprecision s).1)
    (fun s => (digital_ising_field_error field T r q Δ τ hΔ hgap hprecision s).2) hsamples

/-- Digital table, actual prepared state, and the original target integral
share one explicit probability guarantee. -/
theorem digital_ising_prepared_integral_median_error (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (T : ℚ)
    (Δ ε τ δ : ℝ) (r q L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |(field s:ℝ)|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ)
    (hprecision : 1/(2:ℝ)^q + (1/(2:ℝ)^r)/(2*Δ) ≤ τ)
    (hsamples : 8*(min |(T:ℝ)| (1/Δ)+2*τ)^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ+4*(min |(T:ℝ)| (1/Δ)+2*τ)*δ < |(localPauliLaw φ hφ).medianOfMeans
          (pauliScore (fun s => ((digitalIsingCoeff (field s) T r q).1:ℝ))
            (fun s => ((digitalIsingCoeff (field s) T r q).2:ℝ))) ω -
          isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ 3^(M/2)/2^M := by
  exact local_pauli_prepared_certified_integral_median_error base (fun s => (field s:ℝ))
    ψ φ hψ hφ (fun s => ((digitalIsingCoeff (field s) T r q).1:ℝ))
    (fun s => ((digitalIsingCoeff (field s) T r q).2:ℝ))
    (T:ℝ) Δ ε τ δ L M hΔ hgap hL hM hε hτ hδ hfidelity
    (fun s => (digital_ising_field_error field T r q Δ τ hΔ hgap hprecision s).1)
    (fun s => (digital_ising_field_error field T r q Δ τ hΔ hgap hprecision s).2) hsamples

def automaticIsingCoeff (b T Δ τ : ℚ) : GaussianRat :=
  digitalIsingCoeff b T (coefficientPhaseBits Δ τ) (coefficientOutputBits τ)

/-- Both phase and coefficient precisions are selected from positive rational
input budgets. No scale, bit-choice, or coefficient certificate is required. -/
theorem automatic_ising_prepared_integral_median_error (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (T Δ τ : ℚ) (ε δ : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hτ : 0 < τ)
    (hgap : ∀ s, Δ ≤ |field s|) (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ)
    (hsamples : 8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |(localPauliLaw φ hφ).medianOfMeans
            (pauliScore (fun s => ((automaticIsingCoeff (field s) T Δ τ).1:ℝ))
              (fun s => ((automaticIsingCoeff (field s) T Δ τ).2:ℝ))) ω -
            isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ 3^(M/2)/2^M := by
  have hΔr : 0 < (Δ:ℝ) := by exact_mod_cast hΔ
  have hτr : 0 ≤ (τ:ℝ) := by exact_mod_cast hτ.le
  have hg (s : S) : (Δ:ℝ) ≤ |(field s:ℝ)| := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr (hgap s)
    simpa only [Rat.cast_abs] using hh
  have hp : 1/(2:ℝ)^(coefficientOutputBits τ) +
      (1/(2:ℝ)^(coefficientPhaseBits Δ τ))/(2*(Δ:ℝ)) ≤ (τ:ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr (coefficient_precision_valid Δ τ hΔ hτ)
    push_cast at hh
    exact hh
  exact digital_ising_prepared_integral_median_error base field ψ φ hψ hφ T
    (Δ:ℝ) ε (τ:ℝ) δ (coefficientPhaseBits Δ τ) (coefficientOutputBits τ)
    L M hΔr hg hL hM hε hτr hδ hfidelity hp hsamples

end QuantumAlgorithmResearch.DenseHistory
