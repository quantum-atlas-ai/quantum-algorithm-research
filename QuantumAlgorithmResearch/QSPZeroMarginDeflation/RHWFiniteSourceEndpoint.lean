import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceProducer
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem rhw_finite_source_hankel_data_word (d b u t : ℕ) (w : Vector ℤ (d+1)) (j : Fin (d+1)) :
    (rhwFiniteChebyshevHankelData d b u t w).coefficients[j.val]=
      (paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)).output.coefficients[d+j.val]'(by have := j.isLt; omega) := by
  simp only [rhwFiniteChebyshevHankelData,Vector.getElem_ofFn]

/-- Keep t symbolic so elaboration never evaluates the real integer planner
at a compound target expression. No new error/phase certificate is a caller input. -/
private theorem rhw_finite_source_endpoint_at_precision (d b u : ℕ) (w : Vector ℤ (d+1)) (hd : 0<d)
    (R : Polynomial ℂ)
    (hB : ∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u)
    (hR : strictRatioOuterSpec (rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)) R)
    (hall : ∀ (t : ℕ) (j : Fin (2*d+1)),
      ‖gaussianScalarDecode (paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)).output.precision
        (paidFiniteRatioRun (2*d) u t (rhwFiniteChebyshevInput d b w)).output.coefficients[j.val]-
        strictRatioFFTFourier (rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)) R (j.val:ℤ)‖≤1/(2:ℝ)^t)
    (s t : ℕ) (ht : t=rhwHankelTarget d u s) :
  let original := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  let r := paidFiniteRatioRun (2*d) u t original
  let input := rhwFiniteChebyshevHankelData d b u t w
  let p := rhwHankelProjection d input
  let c' := rhwHankelDecoded p.output
  r.entries.length=19 ∧
  r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
    2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
  input.precision=r.output.precision ∧
  (∀ j : Fin (d+1), input.coefficients[j.val]=r.output.coefficients[d+j.val]'(by have := j.isLt; omega)) ∧
  p.output.precision=input.precision ∧
  (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
    (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
  p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
  (∀ k : ℕ, k≤d →
    rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
    0<rhwHankelA d k c' ∧
    |rhwHankelAngle d k c'-(rhwActualNLFTAngles d β R).getD (d+k) 0|≤1/(2:ℝ)^s) := by
  let original := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  let input := rhwFiniteChebyshevHankelData d b u t w
  let c := rhwCanonicalGaugeCoefficients d β R
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput original))).eval z‖≤1-1/(2:ℝ)^u :=
    rhw_finite_source_finite_original_promise d b u w hB
  have heq : gaussianDyadicDecode (gaussianArrayInput original)=β := rhw_finite_source_finite_array_decode d b w
  have hpβ : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput β).eval z‖≤1-1/(2:ℝ)^u := by
    intro z hz
    rw [←heq]
    exact hp z hz
  have him : ∀ i : Fin (2*d+1), (β i).re=0 :=
    rhw_finite_source_original_beta_pure_imaginary d (rhwFiniteChebyshevCoefficients d b w)
  have hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1 := by
    intro z hz
    have hb := rhw_finite_source_original_circle_bound d (rhwFiniteChebyshevCoefficients d b w) (1-1/(2:ℝ)^u) hB z hz
    have hu : (0:ℝ)<1/(2:ℝ)^u := by positivity
    linarith
  have hc : ∀ j : Fin (d+1), |c j|≤(2:ℝ)^u :=
    (rhw_original_margin_coefficient_certificate d u β R hR hpβ).2.2
  have htrue := (rhw_true_laurent_reference_certificate d β R him hs hR).1
  have herr : ∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^t := by
    intro j
    have hshift : strictRatioFFTFourier β R ((d+j.val:ℕ):ℤ)=strictRatioLaurentFourier d β R (j.val:ℤ) := by
      have hi : ((d+j.val:ℕ):ℤ)=(j.val:ℤ)+(d:ℤ) := by push_cast; ring
      rw [hi]
      exact (rhw_gauge_laurent_fourier_shift d β R j.val).symm
    have href : strictRatioFFTFourier β R ((d+j.val:ℕ):ℤ)=Complex.I*(c j:ℂ) :=
      hshift.trans (htrue j).2
    have hv : gaussianScalarDecode input.precision input.coefficients[j.val]=
        gaussianScalarDecode (paidFiniteRatioRun (2*d) u t original).output.precision
          ((paidFiniteRatioRun (2*d) u t original).output.coefficients[d+j.val]'(by have := j.isLt; omega)) :=
      congrArg₂ gaussianScalarDecode rfl (rhw_finite_source_hankel_data_word d b u t w j)
    calc
      _ = ‖gaussianScalarDecode (paidFiniteRatioRun (2*d) u t original).output.precision
          ((paidFiniteRatioRun (2*d) u t original).output.coefficients[d+j.val]'(by have := j.isLt; omega))-
          strictRatioFFTFourier β R ((d+j.val:ℕ):ℤ)‖ :=
        congrArg₂ (fun x y : ℂ => ‖x-y‖) hv href.symm
      _ ≤ _ := hall t ⟨d+j.val,by have := j.isLt; omega⟩
  have herrTarget : ∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
      Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget d u s) := by
    intro j
    exact (herr j).trans (by rw [←ht])
  have he := rhw_hankel_finite_data_endpoint d u s c input hc herrTarget
  have hangles := (rhw_actual_nlft_atan_parameter_certificate d β R him hs hR).2.2.2.2.1
  have hf := paid_finite_ratio_scan_bound (2*d) u t original (by omega) hp
  refine ⟨hf.1,hf.2.2,rfl,rhw_finite_source_hankel_data_word d b u t w,he.1,he.2.1,he.2.2.1,?_⟩
  intro k hk
  have hh := he.2.2.2 k hk
  refine ⟨hh.1,hh.2.1,?_⟩
  calc
    _ = |rhwHankelAngle d k (rhwHankelDecoded (rhwHankelProjection d input).output)-rhwHankelAngle d k c| :=
      congrArg (fun x : ℝ => |rhwHankelAngle d k (rhwHankelDecoded (rhwHankelProjection d input).output)-x|) (hangles k hk)
    _ ≤ _ := hh.2.2

/-- Complete G596: ORIGINAL known-u budget and actual same returned data. -/
theorem rhw_original_chebyshev_finite_data_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let original := rhwFiniteChebyshevInput d b w
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ j : Fin (d+1), |rhwCanonicalGaugeCoefficients d β R j|≤(2:ℝ)^u) ∧
    (rhwSuffixReferenceGammas d β R).reverse=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 ((rhwActualNLFTAngles d β R).map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
    (∀ s : ℕ,
      let t := rhwHankelTarget d u s
      let r := paidFiniteRatioRun (2*d) u t original
      let input := rhwFiniteChebyshevHankelData d b u t w
      let p := rhwHankelProjection d input
      let c' := rhwHankelDecoded p.output
      r.entries.length=19 ∧
      r.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
        2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
      input.precision=r.output.precision ∧
      (∀ j : Fin (d+1), input.coefficients[j.val]=r.output.coefficients[d+j.val]'(by have := j.isLt; omega)) ∧
      p.output.precision=input.precision ∧
      (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
        (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
      p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
      (∀ k : ℕ, k≤d →
        rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
        0<rhwHankelA d k c' ∧
        |rhwHankelAngle d k c'-(rhwActualNLFTAngles d β R).getD (d+k) 0|≤1/(2:ℝ)^s)) := by
  intro d b u w hd hB
  obtain ⟨R,hR,hc,hgs,hpair,hall,_hactual⟩ := rhw_original_chebyshev_reference_certificate d b u w hd hB
  refine ⟨R,hR,hc,hgs,hpair,?_⟩
  intro s
  exact rhw_finite_source_endpoint_at_precision d b u w hd R hB hR
    (fun t j => (hall t).2.2 j) s (rhwHankelTarget d u s) rfl

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
