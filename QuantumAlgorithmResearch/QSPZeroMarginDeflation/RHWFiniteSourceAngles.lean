import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceSymmetry
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate

theorem rhw_finite_source_imaginary_atan_factor (g : ℂ) (hg : g.re=0) :
    Complex.I*(Real.tan (Real.arctan g.im):ℂ)=g := by
  rw [Real.tan_arctan]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hg]

/-- Complete original G594. Actual NLFT parameters, not an assumed QSP dictionary. -/
theorem rhw_actual_nlft_atan_parameter_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  let gs := rhwSuffixReferenceGammas d β R
  let ps := rhwActualNLFTAngles d β R
  ps.length=2*d+1 ∧
  (∀ ψ∈ps, -(Real.pi/2)<ψ ∧ ψ<Real.pi/2) ∧
  ps.map (fun ψ => Complex.I*(Real.tan ψ:ℂ))=gs ∧
  nlftSU2 (ps.map (fun ψ => Complex.I*(Real.tan ψ:ℂ)))=
    (rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
  (∀ k : ℕ, k≤d → ps.getD (d+k) 0=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
  ((∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) → ps.reverse=ps) := by
  intro d β R hp hs hR
  let gs := rhwSuffixReferenceGammas d β R
  let ps := rhwActualNLFTAngles d β R
  have hpur := (rhw_original_reference_purity_certificate d β R hp hs hR).1
  have hm : ps.map (fun ψ => Complex.I*(Real.tan ψ:ℂ))=gs := by
    change (gs.map (fun g => Real.arctan g.im)).map (fun ψ => Complex.I*(Real.tan ψ:ℂ))=gs
    rw [List.map_map]
    calc
      _ = gs.map id := by
        apply List.map_congr_left
        intro g hg
        exact rhw_finite_source_imaginary_atan_factor g (hpur g hg)
      _ = gs := by simp
  have hget (k : ℕ) : ps.getD (d+k) 0=Real.arctan (rhwSuffixReferenceGamma d k β R).im := by
    have he := List.getD_map gs (0:ℂ) (n:=d+k) (fun g => Real.arctan g.im)
    simpa only [ps,rhwActualNLFTAngles,gs,rhwSuffixReferenceGamma,
      Complex.zero_im,Real.arctan_zero] using he
  refine ⟨?_,?_,hm,?_,?_,?_⟩
  · simp only [rhwActualNLFTAngles,List.length_map,rhw_suffix_gamma_length]
  · intro ψ hψ
    change ψ∈gs.map (fun g => Real.arctan g.im) at hψ
    obtain ⟨g,_hg,rfl⟩ := List.mem_map.mp hψ
    exact ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  · rw [hm]
    exact (rhw_original_reference_run_certificate d β R hR).2.1
  · intro k hk
    exact (hget k).trans (rhw_actual_same_reference_angle d β R hp hs hR k hk).symm
  · intro hpal
    change (gs.map (fun g => Real.arctan g.im)).reverse=gs.map (fun g => Real.arctan g.im)
    rw [←List.map_reverse,(rhw_actual_palindromic_reference_certificate d β R hp hs hR hpal).1]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
