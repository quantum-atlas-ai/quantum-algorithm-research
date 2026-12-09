import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitIntegration
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPSplitIntegrationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Complete G204: the actual optimized inputs, not supplied word certificates.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  ∀ j : Fin (2 ^ k),
    GaussianSplitAllWorkBounded P.half third.values[j.val] (s + 2) P.last
      (65536 * (128 * (k + s + v + 16)) ^ 3) := gaussian_optimized_full_split_work
#print axioms gaussian_optimized_full_split_work

private def saturated : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode saturated)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, saturated, Complex.mul_re, Complex.mul_im] <;> ring
private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]
  norm_num

-- Original saturated finite input consumes both collaborators' results.
-- The real sufficient grid is chosen internally, not substituted by a tiny probe grid.
example (t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (1 + 1 : ℕ).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let third := generalFloorOptimizedHalfRun 1 k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode saturated P.first)
    let output := generalFloorOptimizedFiniteOutput 1 t saturated
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (generalFloorInput (gaussianDyadicDecode saturated))
      (generalFloorInput (gaussianDyadicDecode output)) z ≤ 1 / (2 : ℝ)^t) ∧
    (∀ j : Fin (2^k), GaussianSplitAllWorkBounded P.half third.values[j.val] (s + 2) P.last
      (65536 * (128 * (k + s + v + 16))^3)) := by
  dsimp only
  constructor
  · intro z hz
    exact ((general_floor_optimized_finite_residual 1 t saturated (by decide) saturated_circle).2.1 z hz).1
  · apply gaussian_optimized_full_split_work
    · have h := (gaussian_sqrt_grid_sufficient 1 (t + 5) (by decide) (by omega)).2.1
      omega
    · exact saturated_circle

end Qatlib.Tests.QSPSplitIntegrationRegression
