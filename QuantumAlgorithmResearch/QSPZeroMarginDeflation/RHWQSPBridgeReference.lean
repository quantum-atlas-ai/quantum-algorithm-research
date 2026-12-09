import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPOperator
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost

/-! Actual finite source QSP/NLFT matrix identities. All gates and the NLFT
pair are independently defined. This is mathematical operator semantics,
not an implementation or cost claim for finite-bit inverse/atan or circuits. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

theorem rhw_qsp_bridge_actual_phases_dictionary (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ i, (β i).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R)
    (hpal : ∀ i : Fin (2*d+1), β ⟨2*d-i.val,by omega⟩=β i) :
    (∀ k≤d,rhwQSPBridgeActualPhases d β R k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) ∧
    rhwQSPBridgeGammas (rhwQSPBridgeActualPhases d β R) d=rhwSuffixReferenceGammas d β R ∧
    nlftSU2 (rhwQSPBridgeGammas (rhwQSPBridgeActualPhases d β R) d)=
      (rhwSuffixReferenceFactor β R,generalFloorInput β) := by
  have h := rhw_actual_nlft_atan_parameter_certificate d β R hp hs hR
  have hg := rhw_actual_palindromic_reference_certificate d β R hp hs hR hpal
  have hpsi (k : ℕ) (hk : k≤d) : rhwQSPBridgeActualPhases d β R k=
      rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R) := h.2.2.2.2.1 k hk
  have hgs : rhwSuffixReferenceGammas d β R=rhwQSPBridgeGammas (rhwQSPBridgeActualPhases d β R) d := by
    apply rhw_qsp_bridge_sym_eq_of_centers _ _ _ (rhw_suffix_gamma_length d β R)
    intro k hk
    rw [hpsi k hk]
    have hleft := (hg.2 k hk).1
    have hright := (hg.2 k hk).2
    exact ⟨hleft.trans hright,hright⟩
  refine ⟨?_,hgs.symm,?_⟩
  · intro k hk
    apply h.2.1
    change (rhwActualNLFTAngles d β R).getD (d+k) 0∈rhwActualNLFTAngles d β R
    have hi : d+k<(rhwActualNLFTAngles d β R).length := by rw [h.1]; omega
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · rw [←hgs]
    exact (rhw_original_reference_run_certificate d β R hR).2.1

theorem rhw_qsp_bridge_original_response (d : ℕ) (a : Fin (d+1) → ℝ) (R : Polynomial ℂ)
    (hs : ∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|<1)
    (hR : strictRatioOuterSpec (rhwEvenChebyshevBeta d a) R) :
    ∀ x : ℝ, 0≤x → x≤1 →
    (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d (rhwEvenChebyshevBeta d a) R) x d false false).im=
      rhwEvenChebyshevFunction d a x := by
  let β := rhwEvenChebyshevBeta d a
  have hp := rhw_finite_source_original_beta_pure_imaginary d a
  have hstrict := rhw_finite_source_original_strict_input d a hs
  have hpal := rhw_finite_source_original_beta_palindrome d a
  have hh := rhw_qsp_bridge_actual_phases_dictionary d β R hp hstrict hR hpal
  intro x hx hx1
  let θ := Real.arccos x
  have hθ : θ∈Set.Icc (0:ℝ) (Real.pi/2) :=
    ⟨Real.arccos_nonneg x,Real.arccos_le_pi_div_two.mpr hx⟩
  have hcos : Real.cos θ=x := Real.cos_arccos (by linarith) hx1
  have he := rhw_qsp_bridge_eq28 (rhwQSPBridgeActualPhases d β R) d θ hθ hh.1
  have hw : Complex.exp ((θ:ℂ)*Complex.I)^2=Complex.exp (((2*θ:ℝ):ℂ)*Complex.I) := by
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  dsimp only at he
  rw [hcos,hh.2.2,hw] at he
  have horig := rhw_finite_source_actual_original_Chebyshev_input d a θ
  rw [hcos] at horig
  have hh' : ((Complex.exp (((2*θ:ℝ):ℂ)*Complex.I)^d)⁻¹)*
      (generalFloorInput β).eval (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))=
        Complex.I*(rhwEvenChebyshevFunction d a x:ℂ) := by
    simpa only [strictRatioLaurentInput,_root_.zpow_neg,zpow_natCast] using horig
  rw [hh'] at he
  have him := congrArg Complex.im he
  simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,one_mul,zero_add] using him

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
