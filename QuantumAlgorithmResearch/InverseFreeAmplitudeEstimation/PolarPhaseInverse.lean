import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseRatio
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath

/-! # Uniform stable inversion of the three actual polar phases

The estimate holds on the entire closed Euclidean ball. The proof controls
finite differences of the ideal arctan map and of the actual amplitude ratios.
The root matrices may be noncommuting. No inverse or derivative certificate
is supplied by the caller.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The actual map differs from twice the identity by a uniformly small Lipschitz map. -/
theorem polar_phase_residual_lipschitz (S : Operator 2) (hs : ‖S-1‖ ≤ 1/64)
    (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖(polarPhaseMap S x-polarPhaseMap S y)-(2 : ℝ) • (x-y)‖ ≤ (1/2)*‖x-y‖ := by
  have hi := polar_ideal_phase_remainder_lipschitz x y hx hy
  have hc := polar_phase_correction_lipschitz S x y hx hy hs
  have he : (polarPhaseMap S x-polarPhaseMap S y)-(2 : ℝ) • (x-y) =
      ((polarIdealPhase x-polarIdealPhase y)-(2 : ℝ) • (x-y))+
        (polarPhaseCorrection S x-polarPhaseCorrection S y) := by
    rw [polar_phase_correction_identity S x hx hs,polar_phase_correction_identity S y hy hs]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith [norm_nonneg (x-y)])

/-- The full uniform lower and upper bounds, including the closed-ball boundary. -/
theorem polar_phase_local_bilipschitz (S : Operator 2) (_hS : S.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    (3/2)*‖x-y‖ ≤ ‖polarPhaseMap S x-polarPhaseMap S y‖ ∧
    ‖polarPhaseMap S x-polarPhaseMap S y‖ ≤ (5/2)*‖x-y‖ := by
  let A := polarPhaseMap S x-polarPhaseMap S y
  let h := x-y
  have he : ‖A-(2 : ℝ) • h‖ ≤ (1/2)*‖h‖ := polar_phase_residual_lipschitz S hs x y hx hy
  have hlo := norm_sub_le A (A-(2 : ℝ) • h)
  rw [sub_sub_cancel,norm_smul] at hlo
  have hhi := norm_add_le (A-(2 : ℝ) • h) ((2 : ℝ) • h)
  rw [sub_add_cancel,norm_smul] at hhi
  norm_num at hlo hhi
  constructor <;> linarith

/-- Actual matrix recovery transports both phase error and the full positive-root error. -/
theorem polar_phase_matrix_inverse (S T : Operator 2)
    (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖polarCoordinateUnitary x*S-polarCoordinateUnitary y*T‖ ≤
      ‖polarPhaseMap S x-polarPhaseMap T y‖+5*‖S-T‖ := by
  have hlow := (polar_phase_local_bilipschitz S hS hs x y hx hy).1
  have hroot := polar_phase_root_perturbation S T hS hT hs ht y hy
  have htri : ‖polarPhaseMap S x-polarPhaseMap S y‖ ≤
      ‖polarPhaseMap S x-polarPhaseMap T y‖+‖polarPhaseMap T y-polarPhaseMap S y‖ := by
    simpa only [dist_eq_norm] using dist_triangle (polarPhaseMap S x) (polarPhaseMap T y) (polarPhaseMap S y)
  rw [norm_sub_rev (polarPhaseMap T y)] at htri
  have hSn : ‖S‖ ≤ 65/64 := by
    have h := norm_add_le (S-1) (1 : Operator 2)
    rw [sub_add_cancel,norm_one] at h
    linarith
  have hVy := l2_norm_unitary_le_one (polar_coordinate_unitary y hy)
  have hVxy := polar_coordinate_unitary_lipschitz x y hx hy
  have he : polarCoordinateUnitary x*S-polarCoordinateUnitary y*T =
      (polarCoordinateUnitary x-polarCoordinateUnitary y)*S+polarCoordinateUnitary y*(S-T) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  have hnorm : ‖(polarCoordinateUnitary x-polarCoordinateUnitary y)*S+polarCoordinateUnitary y*(S-T)‖ ≤
      ‖polarCoordinateUnitary x-polarCoordinateUnitary y‖*‖S‖+‖polarCoordinateUnitary y‖*‖S-T‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hfirst : ‖polarCoordinateUnitary x-polarCoordinateUnitary y‖*‖S‖ ≤
      ((8/7)*‖x-y‖)*(65/64) := mul_le_mul hVxy hSn (norm_nonneg _) (by positivity)
  have hlast : ‖polarCoordinateUnitary y‖*‖S-T‖ ≤ ‖S-T‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hVy
  exact hnorm.trans (by nlinarith [norm_nonneg (S-T),norm_nonneg (polarPhaseMap S x-polarPhaseMap T y)])

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
