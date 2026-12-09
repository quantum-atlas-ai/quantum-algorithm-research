import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWQSPBridgeReference
import Qatlib.Papers.InfiniteQSP26.MainResults
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPGates
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LaurentPolys.FiniteBitCost

/-! Same-canonical-reference and original-function consumers of the source dictionary.
The source-only G605–G609 live in Papers; full G610/G611 stay problem-specific. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Qatlib Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- G610: the complete original operator contract. -/
theorem rhw_qsp_bridge_actual_reference_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i,(β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R →
  (∀ i : Fin (2*d+1),β ⟨2*d-i.val,by omega⟩=β i) →
  let ψ := rhwQSPBridgeActualPhases d β R
  (∀ k≤d,ψ k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
    ψ k=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
  rhwQSPBridgeGammas ψ d=rhwSuffixReferenceGammas d β R ∧
  nlftSU2 (rhwQSPBridgeGammas ψ d)=(rhwSuffixReferenceFactor β R,generalFloorInput β) ∧
  (∀ θ : ℝ, θ∈Set.Icc (0:ℝ) (Real.pi/2) →
    let w := Complex.exp ((θ:ℂ)*Complex.I)
    rhwQSPBridgeOperator ψ (Real.cos θ) d=Hadamard*(rhwQSPBridgeDiagonal w)^d*
      rhwQSPBridgeCentered d (rhwSuffixReferenceGammas d β R) (w^2)*
      (rhwQSPBridgeDiagonal w)^d*Hadamard ∧
    Complex.I*((rhwQSPBridgeOperator ψ (Real.cos θ) d) false false).im=
      strictRatioLaurentInput d β (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))) := by
  intro d β R hp hs hR hpal
  let ψ := rhwQSPBridgeActualPhases d β R
  have h := rhw_qsp_bridge_actual_phases_dictionary d β R hp hs hR hpal
  have hparams := rhw_actual_nlft_atan_parameter_certificate d β R hp hs hR
  refine ⟨fun k hk => ⟨h.1 k hk,hparams.2.2.2.2.1 k hk⟩,h.2.1,h.2.2,?_⟩
  intro θ hθ
  have ho := rhw_qsp_bridge_eq27 ψ d θ hθ h.1
  dsimp only at ho ⊢
  rw [h.2.1] at ho
  refine ⟨ho,?_⟩
  have he := rhw_qsp_bridge_eq28 ψ d θ hθ h.1
  dsimp only at he
  rw [h.2.2,rhw_qsp_bridge_exp_square] at he
  simpa only [strictRatioLaurentInput,_root_.zpow_neg,zpow_natCast] using he

/-- G611: the complete original operator contract. -/
theorem rhw_qsp_bridge_original_function_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    (∀ k≤d,rhwQSPBridgeActualPhases d β R k∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
      rhwQSPBridgeActualPhases d β R k=rhwHankelAngle d k (rhwCanonicalGaugeCoefficients d β R)) ∧
    rhwQSPBridgeGammas (rhwQSPBridgeActualPhases d β R) d=rhwSuffixReferenceGammas d β R ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d∈Matrix.unitaryGroup Bool ℂ ∧
      (rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d false false).im=rhwEvenChebyshevFunction d a x) := by
  intro d b u w hd hgap
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  obtain ⟨R,hR,_⟩ := rhw_original_chebyshev_reference_certificate d b u w hd hgap
  have hs : ∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|<1 := by
    intro x hx hx1
    exact (hgap x hx hx1).trans_lt (sub_lt_self _ (by positivity))
  have h := rhw_qsp_bridge_actual_reference_certificate d β R
    (rhw_finite_source_original_beta_pure_imaginary d a)
    (rhw_finite_source_original_strict_input d a hs) hR
    (rhw_finite_source_original_beta_palindrome d a)
  exact ⟨R,hR,h.1,h.2.1,fun x hx hx1 =>
    ⟨rhw_qsp_bridge_qsp_unitary _ x d hx hx1,
      rhw_qsp_bridge_original_response d a R hs hR x hx hx1⟩⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
