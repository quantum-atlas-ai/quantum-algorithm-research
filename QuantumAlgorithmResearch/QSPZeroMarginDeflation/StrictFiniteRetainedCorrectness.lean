import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedErasure
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The actual paid array approximates one canonical factor before all t.
Output numerator bits follow from its own residual, not a supplied word bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G507: same finite output and one common comparison factor for every precision. -/
theorem strict_finite_retained_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤
    1-1/(2:ℝ)^u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧ 0<(Q.eval 0).re ∧ (Q.eval 0).im=0 ∧
    (∀ z : ℂ, ‖z‖≤1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖^2+
      ‖Q.eval z‖^2=1) ∧
    (∀ t : ℕ,
      let a := (strictFiniteRetainedRun d u t input).output
      let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
      q.natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖=1 → ‖q.eval z-Q.eval z‖ ≤ 1/(2:ℝ)^(t+2)) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size ≤ a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size ≤ a.precision+2)) := by
  intro d u input hd hP
  obtain ⟨Q,hQd,hQre,hQim,hQclosed,hQcircle,hall⟩ :=
    strict_finite_common_factor d u (gaussianArrayInput input) hd hP
  refine ⟨Q,hQd,hQre,hQim,hQclosed,hQcircle,?_⟩
  intro t
  have hc := hall t
  rw [← strict_finite_retained_array_erasure d u t input] at hc
  refine ⟨hc.1,hc.2,?_⟩
  intro i
  let a := (strictFiniteRetainedRun d u t input).output
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  have hr := strict_finite_residual d u t (gaussianArrayInput input) hd hP
  rw [← strict_finite_retained_array_erasure d u t input] at hr
  have he : 1/(2:ℝ)^t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hres : ∀ z : ℂ, ‖z‖=1 →
      circleResidual p (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))) z ≤ 1 := by
    intro z hz
    exact ((hr.2.2.2 z hz).1).trans he
  have hn := gaussian_output_numerators_of_residual d (gaussianArrayInput a) p hres i
  exact hn.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
