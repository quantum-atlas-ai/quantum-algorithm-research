import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioEndpoint
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWActualReferenceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped ComplexConjugate BigOperators

/-- Full literal original G581 at03e9c73e. -/
theorem full581 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  let Q := rhwSuffixReferenceFactor β R
  (∀ z : ℂ, ‖z‖≤1 → Q.eval z≠0) ∧
  (∀ (U : Polynomial ℂ) (m : ℕ),
    Real.circleAverage (fun z => z^m*U.eval z/Q.eval z) 0 1=
      if m=0 then U.eval 0/Q.eval 0 else 0) :=
  rhw_actual_reference_cauchy_certificate
#print axioms rhw_actual_reference_cauchy_certificate

/-- Full literal original G582 at03e9c73e. -/
theorem full582 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R →
  (∀ n : ℤ, strictRatioLaurentFourier d β R n=
    Real.circleAverage (fun z => z^(-n)*strictRatioLaurentFunction d β R z) 0 1) ∧
  (∀ n : ℤ, conj (strictRatioLaurentFourier d β R n)=
    Real.circleAverage (fun z => z^n*conj (strictRatioLaurentFunction d β R z)) 0 1) ∧
  (∀ n : ℤ, CircleIntegrable (fun z => z^n*strictRatioLaurentFunction d β R z) 0 1) :=
  rhw_actual_reference_fourier_certificate
#print axioms rhw_actual_reference_fourier_certificate

/-- Full literal original G583 at03e9c73e. -/
theorem full583 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ n : ℕ, d<n → strictRatioLaurentFourier d β R (n:ℤ)=0 :=
  rhw_actual_reference_support_certificate
#print axioms rhw_actual_reference_support_certificate

/-- Full literal original G584 at03e9c73e. -/
theorem full584 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d → ∀ z : ℂ, ‖z‖=1 →
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let Q := rhwSuffixReferenceFactor β R
  Q.eval z=L.1.eval z*S.1.eval z-z^(d+k)*conj (L.2.eval z)*S.2.eval z ∧
  (generalFloorInput β).eval z=z^(d+k)*conj (L.1.eval z)*S.2.eval z+L.2.eval z*S.1.eval z ∧
  rhwActualSuffixAFunction d k β R z+conj (strictRatioLaurentFunction d β R z)*rhwActualSuffixBFunction d k β R z=
    (α:ℂ)*L.1.eval z/Q.eval z ∧
  strictRatioLaurentFunction d β R z*rhwActualSuffixAFunction d k β R z-rhwActualSuffixBFunction d k β R z=
    (α:ℂ)*z^(-(d:ℤ))*L.2.eval z/conj (Q.eval z) :=
  rhw_actual_suffix_rational_certificate
#print axioms rhw_actual_suffix_rational_certificate

/-- Full literal original G585 at03e9c73e. -/
theorem full585 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  (∀ m : ℕ, Real.circleAverage (fun z => z^m*(rhwActualSuffixAFunction d k β R z+
    conj (strictRatioLaurentFunction d β R z)*rhwActualSuffixBFunction d k β R z)) 0 1=
      if m=0 then (1:ℂ) else 0) ∧
  (∀ m : ℕ, k ≤ m → Real.circleAverage (fun z => z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*
    rhwActualSuffixAFunction d k β R z-rhwActualSuffixBFunction d k β R z)) 0 1=0) :=
  rhw_actual_suffix_projection_certificate
#print axioms rhw_actual_suffix_projection_certificate

/-- Full literal original G586 at03e9c73e. -/
theorem full586 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ (A : Polynomial ℂ) (N : ℕ), A.natDegree≤N →
  (∀ n : ℤ, Real.circleAverage (fun z => z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z)) 0 1=
    ∑ j∈Finset.range (N+1), conj (A.coeff j)*strictRatioLaurentFourier d β R (n+(j:ℤ))) ∧
  (∀ n : ℤ, Real.circleAverage (fun z => z^n*conj (strictRatioLaurentFunction d β R z)*A.eval z) 0 1=
    ∑ j∈Finset.range (N+1), A.coeff j*conj (strictRatioLaurentFourier d β R (n+(j:ℤ)))) ∧
  (∀ m : ℕ, m≤N → Real.circleAverage (fun z => z^(-(m:ℤ))*A.eval z) 0 1=A.coeff m) ∧
  (∀ n : ℤ, Real.circleAverage (fun z : ℂ => z^n) 0 1=if n=0 then (1:ℂ) else 0) :=
  rhw_actual_reference_convolution_certificate
#print axioms rhw_actual_reference_convolution_certificate

/-- Full literal original G587 at03e9c73e. -/
theorem full587 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let c := rhwCanonicalGaugeCoefficients d β R
  let v := rhwActualReferenceVector d k β R
  rhwHankelSystem d k c v=rhwHankelUnit d k ∧
  v=rhwHankelSolution d k c ∧
  rhwHankelA d k c=rhwSuffixReferenceA d k β R 0 ∧
  rhwHankelB d k c=rhwSuffixReferenceB d k β R 0 ∧
  rhwHankelA d k c=(rhwSuffixReferenceScale d k β R)^2 ∧ 0<rhwHankelA d k c :=
  rhw_actual_reference_hankel_certificate
#print axioms rhw_actual_reference_hankel_certificate

/-- Full literal original G588 at03e9c73e. -/
theorem full588 : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let c := rhwCanonicalGaugeCoefficients d β R
  (∀ k : ℕ, k≤d → rhwHankelAngle d k c=Real.arctan (rhwSuffixReferenceGamma d k β R).im) ∧
  (∀ (u s : ℕ) (input : GaussianDyadicArray d),
    (∀ j : Fin (d+1), |c j|≤(2:ℝ)^u) →
    (∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget d u s)) →
    let p := rhwHankelProjection d input
    let c' := rhwHankelDecoded p.output
    p.output.precision=input.precision ∧
    (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
      (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
    p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
    ∀ k : ℕ, k≤d →
      rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
      0<rhwHankelA d k c' ∧
      |rhwHankelAngle d k c'-Real.arctan (rhwSuffixReferenceGamma d k β R).im|≤1/(2:ℝ)^s) :=
  rhw_actual_reference_finite_data_certificate
#print axioms rhw_actual_reference_finite_data_certificate
/-- Signed original words give P=-i(1-z)²/8 and b=-i(z⁻¹-2+z)/8. -/
def signedInput : GaussianDyadicArray 2 := ⟨3,#v[((0:ℤ),-1),(0,2),(0,-1)]⟩
noncomputable def signedBeta : Fin 3 → ℂ := gaussianDyadicDecode (gaussianArrayInput signedInput)

private theorem signed_beta_imaginary (i : Fin 3) : (signedBeta i).re=0 := by
  fin_cases i <;> norm_num [signedBeta,gaussianDyadicDecode,gaussianArrayInput,signedInput]

private theorem signed_eval (z : ℂ) : (generalFloorInput signedBeta).eval z= -Complex.I*(1-z)^2/8 := by
  apply Complex.ext <;> simp [generalFloorInput,laurentCoefficientPolynomial_eval,signedBeta,
    gaussianDyadicDecode,gaussianArrayInput,signedInput,Fin.sum_univ_succ,pow_two,
    Complex.mul_re,Complex.mul_im]
  all_goals ring

private theorem signed_promise (z : ℂ) (hz : ‖z‖=1) :
    ‖(generalFloorInput signedBeta).eval z‖≤1-1/(2:ℝ)^1 := by
  rw [signed_eval,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow]
  have hn := norm_sub_le (1:ℂ) z
  simp only [norm_one,hz] at hn
  have hn0 := norm_nonneg ((1:ℂ)-z)
  norm_num
  nlinarith

private theorem signed_strict (z : ℂ) (hz : ‖z‖=1) : ‖(generalFloorInput signedBeta).eval z‖<1 :=
  (signed_promise z hz).trans_lt (by norm_num)

private theorem signed_laurent_strict (z : ℂ) (hz : ‖z‖=1) : ‖strictRatioLaurentInput 1 signedBeta z‖<1 := by
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using signed_strict z hz



/-- Only a two-word observer of the same actual original output. The full
copy/selection pipeline is not claimed charged by the projection's own fee. -/
noncomputable def signedSelectedInput (t : ℕ) : GaussianDyadicArray 1 :=
  let r := paidFiniteRatioRun 2 1 t signedInput
  ⟨r.output.precision,#v[r.output.coefficients[1],r.output.coefficients[2]]⟩

private theorem signed_selected_decode (t : ℕ) (j : Fin 2) :
    gaussianScalarDecode (signedSelectedInput t).precision (signedSelectedInput t).coefficients[j.val]=
      gaussianScalarDecode (paidFiniteRatioRun 2 1 t signedInput).output.precision
        ((paidFiniteRatioRun 2 1 t signedInput).output.coefficients[j.val+1]'(by omega)) := by
  fin_cases j <;> rfl

private theorem nat_le_power_two (n : ℕ) : (n:ℝ)≤(2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hp : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith

/-- Parameter abstraction prevents kernel evaluation of the actual integer
plan when the precision is a compound target expression. No limits are raised. -/
private theorem signed_original_at_precision (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec signedBeta R)
    (hall : ∀ (t : ℕ) (j : Fin 3),
      ‖gaussianScalarDecode (paidFiniteRatioRun 2 1 t signedInput).output.precision
        (paidFiniteRatioRun 2 1 t signedInput).output.coefficients[j.val]-
        strictRatioFFTFourier signedBeta R (j.val:ℤ)‖≤1/(2:ℝ)^t)
    (u s t : ℕ)
    (hc : ∀ j : Fin 2, |rhwCanonicalGaugeCoefficients 1 signedBeta R j|≤(2:ℝ)^u)
    (ht : t=rhwHankelTarget 1 u s) :
    let r := paidFiniteRatioRun 2 1 t signedInput
    let input := signedSelectedInput t
    let p := rhwHankelProjection 1 input
    let c := rhwCanonicalGaugeCoefficients 1 signedBeta R
    let c' := rhwHankelDecoded p.output
    r.entries.length=19 ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload signedInput)^2+
      2^(strictFiniteRatioGrid 2 1 t)*(paidFiniteRatioA 2 1 t)^7) ∧
    p.output.precision=r.output.precision ∧
    p.charge≤512*(gaussianArrayPayload input+2*(3:ℕ).size+input.precision.size+32) ∧
    (∀ k : ℕ, k≤1 →
      rhwHankelSystem 1 k c (rhwActualReferenceVector 1 k signedBeta R)=rhwHankelUnit 1 k ∧
      rhwActualReferenceVector 1 k signedBeta R=rhwHankelSolution 1 k c ∧
      rhwHankelA 1 k c=(rhwSuffixReferenceScale 1 k signedBeta R)^2 ∧
      0<rhwHankelA 1 k c ∧
      rhwHankelAngle 1 k c=Real.arctan (rhwSuffixReferenceGamma 1 k signedBeta R).im ∧
      rhwHankelSystem 1 k c' (rhwHankelSolution 1 k c')=rhwHankelUnit 1 k ∧
      0<rhwHankelA 1 k c' ∧
      |rhwHankelAngle 1 k c'-Real.arctan (rhwSuffixReferenceGamma 1 k signedBeta R).im|≤1/(2:ℝ)^s) := by
  let c := rhwCanonicalGaugeCoefficients 1 signedBeta R
  let input := signedSelectedInput t
  have htrue := (rhw_true_laurent_reference_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR).1
  have herr : ∀ j : Fin 2, ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^t := by
    intro j
    have hshift : strictRatioFFTFourier signedBeta R ((j.val+1:ℕ):ℤ)=
        strictRatioLaurentFourier 1 signedBeta R (j.val:ℤ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (rhw_gauge_laurent_fourier_shift 1 signedBeta R (j.val:ℤ)).symm
    have href : strictRatioFFTFourier signedBeta R ((j.val+1:ℕ):ℤ)=Complex.I*(c j:ℂ) :=
      hshift.trans (htrue j).2
    have he := hall t (⟨j.val+1,by have := j.isLt; omega⟩:Fin 3)
    calc
      _ = ‖gaussianScalarDecode (paidFiniteRatioRun 2 1 t signedInput).output.precision
          ((paidFiniteRatioRun 2 1 t signedInput).output.coefficients[j.val+1]'(by omega))-
          strictRatioFFTFourier signedBeta R ((j.val+1:ℕ):ℤ)‖ :=
        congrArg₂ (fun x y : ℂ => ‖x-y‖) (signed_selected_decode t j) href.symm
      _ ≤ _ := he
  have herrTarget : ∀ j : Fin 2, ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget 1 u s) := by
    intro j
    exact (herr j).trans (by rw [←ht])
  have he := (rhw_actual_reference_finite_data_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR).2 u s input hc herrTarget
  have hf := paid_finite_ratio_scan_bound 2 1 t signedInput (by decide) signed_promise
  refine ⟨hf.1,hf.2.2,he.1,he.2.2.1,?_⟩
  intro k hk
  have hh := rhw_actual_reference_hankel_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR k hk
  have ha := (rhw_actual_reference_finite_data_certificate 1 signedBeta R signed_beta_imaginary signed_laurent_strict hR).1 k hk
  have ht := he.2.2.2 k hk
  exact ⟨hh.1,hh.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,ha,ht.1,ht.2.1,ht.2.2⟩

/-- One actual R/u before all s; both original fee records retained. -/
theorem signed_actual_original_producer_finite_data_consumer : ∃ (R : Polynomial ℂ) (u : ℕ),
    strictRatioOuterSpec signedBeta R ∧
    (∀ j : Fin 2, |rhwCanonicalGaugeCoefficients 1 signedBeta R j|≤(2:ℝ)^u) ∧
    ∀ s : ℕ,
    let t := rhwHankelTarget 1 u s
    let r := paidFiniteRatioRun 2 1 t signedInput
    let input := signedSelectedInput t
    let p := rhwHankelProjection 1 input
    let c := rhwCanonicalGaugeCoefficients 1 signedBeta R
    let c' := rhwHankelDecoded p.output
    r.entries.length=19 ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload signedInput)^2+
      2^(strictFiniteRatioGrid 2 1 t)*(paidFiniteRatioA 2 1 t)^7) ∧
    p.output.precision=r.output.precision ∧
    p.charge≤512*(gaussianArrayPayload input+2*(3:ℕ).size+input.precision.size+32) ∧
    (∀ k : ℕ, k≤1 →
      rhwHankelSystem 1 k c (rhwActualReferenceVector 1 k signedBeta R)=rhwHankelUnit 1 k ∧
      rhwActualReferenceVector 1 k signedBeta R=rhwHankelSolution 1 k c ∧
      rhwHankelA 1 k c=(rhwSuffixReferenceScale 1 k signedBeta R)^2 ∧
      0<rhwHankelA 1 k c ∧
      rhwHankelAngle 1 k c=Real.arctan (rhwSuffixReferenceGamma 1 k signedBeta R).im ∧
      rhwHankelSystem 1 k c' (rhwHankelSolution 1 k c')=rhwHankelUnit 1 k ∧
      0<rhwHankelA 1 k c' ∧
      |rhwHankelAngle 1 k c'-Real.arctan (rhwSuffixReferenceGamma 1 k signedBeta R).im|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := paid_finite_ratio_common_factor 2 1 signedInput (by decide) signed_promise
  let c := rhwCanonicalGaugeCoefficients 1 signedBeta R
  obtain ⟨u,hu⟩ := exists_nat_gt (max |c 0| |c 1|)
  have hc : ∀ j : Fin 2, |c j|≤(2:ℝ)^u := by
    intro j
    fin_cases j
    · exact (le_max_left _ _).trans (hu.le.trans (nat_le_power_two u))
    · exact (le_max_right _ _).trans (hu.le.trans (nat_le_power_two u))
  refine ⟨R,u,hR,hc,?_⟩
  intro s
  exact signed_original_at_precision R hR (fun t j => (hall t).2.2.2.2 j)
    u s (rhwHankelTarget 1 u s) hc rfl

/-- A nonzero real word at precisely the existing requested input accuracy. -/
def zeroNoisyInput (s : ℕ) : GaussianDyadicArray 0 :=
  ⟨rhwHankelTarget 0 0 s,#v[((1:ℤ),0)]⟩

/-- Genuine d=0 reference, actual zero Gamma, and nonzero finite real noise
which the actual charged projection removes before every target precision. -/
theorem zero_bandwidth_actual_finite_noisy_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (fun _ : Fin 1 => (0:ℂ)) R ∧
    rhwSuffixReferenceGammas 0 (fun _ => 0) R=[0] ∧
    rhwActualReferenceVector 0 0 (fun _ => 0) R=
      rhwHankelSolution 0 0 (rhwCanonicalGaugeCoefficients 0 (fun _ => 0) R) ∧
    rhwHankelAngle 0 0 (rhwCanonicalGaugeCoefficients 0 (fun _ => 0) R)=0 ∧
    ∀ s : ℕ,
    let input := zeroNoisyInput s
    let p := rhwHankelProjection 0 input
    let c' := rhwHankelDecoded p.output
    input.coefficients[0]=(1,0) ∧ p.output.coefficients[0]=(0,0) ∧
    p.output.precision=input.precision ∧
    p.charge≤512*(gaussianArrayPayload input+(2:ℕ).size+input.precision.size+32) ∧
    0<rhwHankelA 0 0 c' ∧ |rhwHankelAngle 0 0 c'|≤1/(2:ℝ)^s := by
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
  have hP : generalFloorInput p=0 := by simp [generalFloorInput,laurentCoefficientPolynomial,p]
  have hg : rhwSuffixReferenceGammas 0 p R=[0] := by
    change [(generalFloorInput p).coeff 0/(rhwSuffixReferenceFactor p R).coeff 0]=[0]
    rw [hP]
    simp
  have hGamma : (rhwSuffixReferenceGamma 0 0 p R).im=0 := by
    simp [rhwSuffixReferenceGamma,hg]
  have hC : rhwCanonicalGaugeCoefficients 0 p R=fun _ => 0 := by
    funext j
    simp [rhwCanonicalGaugeCoefficients,strictRatioLaurentFourier,strictRatioLaurentFunction,
      strictRatioFFTFunction,hP,fourierCoeff]
  have ha : rhwHankelAngle 0 0 (rhwCanonicalGaugeCoefficients 0 p R)=0 := by
    simpa only [hGamma,Real.arctan_zero] using
      (rhw_actual_reference_finite_data_certificate 0 p R hp hs hR).1 0 (by decide)
  refine ⟨R,hR,hg,(rhw_actual_reference_hankel_certificate 0 p R hp hs hR 0 (by decide)).2.1,ha,?_⟩
  intro s
  let input := zeroNoisyInput s
  have hbound : ∀ j : Fin 1, |rhwCanonicalGaugeCoefficients 0 p R j|≤(2:ℝ)^0 := by
    intro j
    rw [hC]
    norm_num
  have herr : ∀ j : Fin 1, ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(rhwCanonicalGaugeCoefficients 0 p R j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget 0 0 s) := by
    intro j
    fin_cases j
    have hv : gaussianScalarDecode input.precision input.coefficients[0]=
        ((1/(2:ℝ)^(rhwHankelTarget 0 0 s):ℝ):ℂ) := by
      have hw : input.coefficients[0]=(1,0) := rfl
      rw [hw]
      change gaussianScalarDecode (rhwHankelTarget 0 0 s) (1,0)=_
      apply Complex.ext
      · simp only [gaussianScalarDecode,Int.cast_one,Complex.ofReal_re]
      · simp only [gaussianScalarDecode,Int.cast_zero,zero_div,Complex.ofReal_im]
    rw [hv,hC]
    simp only [Complex.ofReal_zero,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have he := (rhw_actual_reference_finite_data_certificate 0 p R hp hs hR).2 0 s input hbound herr
  have ht := he.2.2.2 0 (by decide)
  have hout : (rhwHankelProjection 0 input).output.coefficients[0]=(0,0) :=
    (rhw_hankel_projection_value 0 input 0).2
  refine ⟨rfl,hout,he.1,?_,ht.2.1,?_⟩
  · simpa using he.2.2.1
  · simpa only [hGamma,Real.arctan_zero,sub_zero] using ht.2.2

/-- The fixed length remains three when the original polynomial loses both
endpoint coefficients: P=i*z/4, b=i/4. This is not a nonzero-endpoint fixture. -/
def loweredInput : GaussianDyadicArray 2 := ⟨2,#v[((0:ℤ),0),(0,1),(0,0)]⟩
noncomputable def loweredBeta : Fin 3 → ℂ := gaussianDyadicDecode (gaussianArrayInput loweredInput)

private theorem lowered_imaginary (i : Fin 3) : (loweredBeta i).re=0 := by
  fin_cases i <;> norm_num [loweredBeta,gaussianDyadicDecode,gaussianArrayInput,loweredInput]

private theorem lowered_eval (z : ℂ) : (generalFloorInput loweredBeta).eval z=Complex.I*z/4 := by
  apply Complex.ext <;> simp [generalFloorInput,laurentCoefficientPolynomial_eval,loweredBeta,
    gaussianDyadicDecode,gaussianArrayInput,loweredInput,Fin.sum_univ_succ]
  all_goals ring

private theorem lowered_promise (z : ℂ) (hz : ‖z‖=1) :
    ‖(generalFloorInput loweredBeta).eval z‖≤1-1/(2:ℝ)^1 := by
  rw [lowered_eval,norm_div,norm_mul,Complex.norm_I,one_mul,hz]
  norm_num

private theorem lowered_laurent_strict (z : ℂ) (hz : ‖z‖=1) : ‖strictRatioLaurentInput 1 loweredBeta z‖<1 := by
  have hs := (lowered_promise z hz).trans_lt (by norm_num : (1:ℝ)-1/2^1<1)
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hs


theorem lowered_degree_zero_endpoints_same_H_consumer : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec loweredBeta R ∧
    (generalFloorInput loweredBeta).natDegree≤1 ∧
    (generalFloorInput loweredBeta).coeff 0=0 ∧ (generalFloorInput loweredBeta).coeff 2=0 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).length=3 ∧
    (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 ∧
    (∀ k : ℕ, k≤1 →
      rhwActualReferenceVector 1 k loweredBeta R=
        rhwHankelSolution 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R) ∧
      rhwHankelA 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R)=
        (rhwSuffixReferenceScale 1 k loweredBeta R)^2 ∧
      0<rhwHankelA 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R) ∧
      rhwHankelAngle 1 k (rhwCanonicalGaugeCoefficients 1 loweredBeta R)=
        Real.arctan (rhwSuffixReferenceGamma 1 k loweredBeta R).im) := by
  obtain ⟨R,hR,_hall⟩ := paid_finite_ratio_common_factor 2 1 loweredInput (by decide) lowered_promise
  have hd : (generalFloorInput loweredBeta).natDegree≤1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [generalFloorInput,laurentCoefficientPolynomial_coeff]
    split_ifs with hi
    · have hn2 : n=2 := by omega
      subst n
      apply Complex.ext <;> norm_num [loweredBeta,gaussianDyadicDecode,gaussianArrayInput,loweredInput]
    · rfl
  have h0 : (generalFloorInput loweredBeta).coeff 0=0 := by
    apply Complex.ext <;> norm_num [generalFloorInput,laurentCoefficientPolynomial_coeff,loweredBeta,
      gaussianDyadicDecode,gaussianArrayInput,loweredInput]
  have h2 : (generalFloorInput loweredBeta).coeff 2=0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by decide : 1<2))
  have hhead : (rhwSuffixReferenceGammas 1 loweredBeta R).headD 0=0 := by
    change (generalFloorInput loweredBeta).coeff 0/(rhwSuffixReferenceFactor loweredBeta R).coeff 0=0
    rw [h0]
    exact zero_div _
  refine ⟨R,hR,hd,h0,h2,rhw_suffix_gamma_length _ _ _,hhead,?_⟩
  intro k hk
  have hh := rhw_actual_reference_hankel_certificate 1 loweredBeta R lowered_imaginary lowered_laurent_strict hR k hk
  have ha := (rhw_actual_reference_finite_data_certificate 1 loweredBeta R lowered_imaginary lowered_laurent_strict hR).1 k hk
  exact ⟨hh.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,ha⟩

end Qatlib.Tests.QSPRHWActualReferenceRegression
