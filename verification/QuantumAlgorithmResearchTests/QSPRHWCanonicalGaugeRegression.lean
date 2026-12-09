import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWCanonicalGaugeLaurent
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWCanonicalGaugeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped ComplexConjugate BigOperators

/-- Literal complete original G571 at69ef4767. -/
theorem full571 : ∀ (d : ℕ) (p : Fin (d+1) → ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  (∀ z : ℂ, (generalFloorInput p).eval (conj z)= -conj ((generalFloorInput p).eval z)) ∧
  (∀ (η : ℝ) (z : ℂ), ‖z‖=1 →
    complexLaurentEval (generalFloorProfile p η) z⁻¹=complexLaurentEval (generalFloorProfile p η) z) ∧
  (∀ n : ℕ, (hermitianLogCoefficient (generalFloorProfile p 0) n).im=0) :=
  rhw_original_profile_reflection_certificate
#print axioms rhw_original_profile_reflection_certificate

/-- Literal complete original G572 at69ef4767. -/
theorem full572 : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  strictRatioOuterSpec p R →
  R.map (starRingEnd ℂ)=R ∧ (∀ n : ℕ, (R.coeff n).im=0) ∧
  (∀ z : ℂ, ‖z‖≤1 → R.eval (conj z)=conj (R.eval z)) :=
  rhw_same_canonical_gauge_certificate
#print axioms rhw_same_canonical_gauge_certificate

/-- Literal complete original G573 at69ef4767. -/
theorem full573 : ∀ (d : ℕ) (p : Fin (d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (d+1), (p i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖<1) →
  strictRatioOuterSpec p R →
  (∀ z : ℂ, ‖z‖=1 → strictRatioFFTFunction p R z⁻¹= -conj (strictRatioFFTFunction p R z)) ∧
  (∀ n : ℕ, (strictRatioFFTFourier p R (n:ℤ)).re=0) :=
  rhw_true_ratio_fourier_reality_certificate
#print axioms rhw_true_ratio_fourier_reality_certificate

/-- Literal complete original G574 at69ef4767. -/
theorem full574 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let c := rhwCanonicalGaugeCoefficients d β R
  (∀ j : Fin (d+1), (strictRatioLaurentFourier d β R (j.val:ℤ)).re=0 ∧
    strictRatioLaurentFourier d β R (j.val:ℤ)=Complex.I*(c j:ℂ)) ∧
  (∀ k : ℕ, k≤d →
    rhwHankelSystem d k c (rhwHankelSolution d k c)=rhwHankelUnit d k ∧
    0<rhwHankelA d k c ∧ 1/(rhwHankelCondition d c)^2≤rhwHankelA d k c ∧
    rhwHankelA d k c≤1 ∧ |rhwHankelB d k c|≤1) :=
  rhw_true_laurent_reference_certificate
#print axioms rhw_true_laurent_reference_certificate

/-- Signed original words give P=-i(1-z)²/8 and b=-i(z⁻¹-2+z)/8. -/
def imaginaryInput : GaussianDyadicArray 2 := ⟨3,#v[((0:ℤ),-1),(0,2),(0,-1)]⟩
noncomputable def originalBeta : Fin 3 → ℂ := gaussianDyadicDecode (gaussianArrayInput imaginaryInput)

private theorem original_beta_imaginary (i : Fin 3) : (originalBeta i).re=0 := by
  fin_cases i <;> norm_num [originalBeta,gaussianDyadicDecode,gaussianArrayInput,imaginaryInput]

private theorem original_eval (z : ℂ) : (generalFloorInput originalBeta).eval z= -Complex.I*(1-z)^2/8 := by
  apply Complex.ext <;> simp [generalFloorInput,laurentCoefficientPolynomial_eval,originalBeta,
    gaussianDyadicDecode,gaussianArrayInput,imaginaryInput,Fin.sum_univ_succ,pow_two,
    Complex.mul_re,Complex.mul_im]
  all_goals ring

private theorem original_promise (z : ℂ) (hz : ‖z‖=1) :
    ‖(generalFloorInput originalBeta).eval z‖≤1-1/(2:ℝ)^1 := by
  rw [original_eval,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow]
  have hn := norm_sub_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  have hn0 := norm_nonneg ((1:ℂ)-z)
  norm_num
  nlinarith

private theorem original_strict (z : ℂ) (hz : ‖z‖=1) : ‖(generalFloorInput originalBeta).eval z‖<1 :=
  (original_promise z hz).trans_lt (by norm_num)

private theorem original_laurent_strict (z : ℂ) (hz : ‖z‖=1) : ‖strictRatioLaurentInput 1 originalBeta z‖<1 := by
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using original_strict z hz

/-- One R from the actual paid original producer works at every precision,
with its actual same-array error/fee and the derived real Hankel reference. -/
theorem nonconstant_actual_original_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec originalBeta R ∧ (∀ n : ℕ, (R.coeff n).im=0) ∧
    ∀ t : ℕ,
    let r := paidFiniteRatioRun 2 1 t imaginaryInput
    let c := rhwCanonicalGaugeCoefficients 1 originalBeta R
    r.entries.length=19 ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload imaginaryInput)^2+
      2^(strictFiniteRatioGrid 2 1 t)*(paidFiniteRatioA 2 1 t)^7) ∧
    (∀ j : Fin 2,
      ‖gaussianScalarDecode r.output.precision (r.output.coefficients[j.val+1]'(by omega))-
        strictRatioLaurentFourier 1 originalBeta R (j.val:ℤ)‖≤1/(2:ℝ)^t ∧
      strictRatioLaurentFourier 1 originalBeta R (j.val:ℤ)=Complex.I*(c j:ℂ)) ∧
    (∀ k : ℕ, k≤1 → rhwHankelSystem 1 k c (rhwHankelSolution 1 k c)=rhwHankelUnit 1 k ∧ 0<rhwHankelA 1 k c) := by
  obtain ⟨R,hR,hall⟩ := paid_finite_ratio_common_factor 2 1 imaginaryInput (by decide) original_promise
  have hg := rhw_true_laurent_reference_certificate 1 originalBeta R original_beta_imaginary original_laurent_strict hR
  refine ⟨R,hR,(rhw_same_canonical_gauge_certificate 2 originalBeta R original_beta_imaginary original_strict hR).2.1,?_⟩
  intro t
  have hfee := paid_finite_ratio_scan_bound 2 1 t imaginaryInput (by decide) original_promise
  refine ⟨hfee.1,hfee.2.2,?_,fun k hk => ⟨(hg.2 k hk).1,(hg.2 k hk).2.1⟩⟩
  intro j
  refine ⟨?_,(hg.1 j).2⟩
  let l : Fin 3 := ⟨j.val+1,by have := j.isLt; omega⟩
  have he := (hall t).2.2.2.2 l
  rw [rhw_gauge_laurent_fourier_shift]
  simpa only [originalBeta,l,Nat.cast_add,Nat.cast_one] using he

/-- Zero bandwidth is not excluded by the original reflection/log theorem. -/
example : ∀ n : ℕ, (hermitianLogCoefficient (generalFloorProfile (fun _ : Fin 1 => Complex.I/2) 0) n).im=0 := by
  have hp : ∀ i : Fin 1, ((fun _ : Fin 1 => Complex.I/2) i).re=0 := by intro i; norm_num
  have hs : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (fun _ : Fin 1 => Complex.I/2)).eval z‖<1 := by
    intro z _hz
    norm_num [generalFloorInput,laurentCoefficientPolynomial_eval,Fin.sum_univ_succ,norm_div]
  exact (rhw_original_profile_reflection_certificate 0 _ hp hs).2.2

/-- A genuine zero-bandwidth reference exists and feeds the actual Hankel
consumer; the complete spec is not a vacuous arbitrary-factor premise. -/
theorem zero_bandwidth_actual_reference : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (fun _ : Fin 1 => (0:ℂ)) R ∧
    let c := rhwCanonicalGaugeCoefficients 0 (fun _ => 0) R
    rhwHankelSystem 0 0 c (rhwHankelSolution 0 0 c)=rhwHankelUnit 0 0 ∧
    0<rhwHankelA 0 0 c := by
  let p : Fin 1 → ℂ := fun _ => 0
  have hc : generalFloorProfile p 0=fun _ => (1/2:ℂ) := by
    funext i
    fin_cases i
    simp [generalFloorProfile,Qatlib.Concepts.OrderedOracle.TiSdpBridge.genTrace_zero,
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.gramOuter_trace,generalFloorScale,p]
  have hmass : hermitianProfileMass (generalFloorProfile p 0)≤1 := by
    rw [hc]
    norm_num [hermitianProfileMass,Fin.sum_univ_succ]
  have hcircle : ∀ z : ℂ, ‖z‖=1 → (1/4:ℝ)≤(complexLaurentEval (generalFloorProfile p 0) z).re := by
    intro z hz
    rw [general_floor_profile_circle p 0 z hz]
    norm_num [p,generalFloorInput,laurentCoefficientPolynomial_eval,generalFloorScale]
  obtain ⟨R,hdegree,hre,him,hzero,hfactor,hexp⟩ := hermitian_profile_log_series_exp
    0 (generalFloorProfile p 0) (1/4) 2 (general_floor_profile_dc_real p 0)
    (by norm_num) (by norm_num) (by norm_num) hmass hcircle (by norm_num)
  have hR : strictRatioOuterSpec p R := ⟨hdegree,hre,him,hzero,hfactor,hexp⟩
  have hp : ∀ i : Fin 1, (p i).re=0 := by intro i; rfl
  have hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput 0 p z‖<1 := by
    intro z _hz
    simp [strictRatioLaurentInput,p,generalFloorInput,laurentCoefficientPolynomial]
  have hg := rhw_true_laurent_reference_certificate 0 p R hp hs hR
  exact ⟨R,hR,(hg.2 0 (by decide)).1,(hg.2 0 (by decide)).2.1⟩

end Qatlib.Tests.QSPRHWCanonicalGaugeRegression
