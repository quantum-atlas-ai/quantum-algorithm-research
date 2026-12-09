import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseAxes
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Finite differences of the actual-to-ideal amplitude ratios -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def polarAxisRatio (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (i : Fin 2) : ℂ :=
  polarAxisEntry (polarCoordinateUnitary x*S) j i / polarAxisEntry (polarCoordinateUnitary x) j i

noncomputable def polarPhaseCorrection (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => (polarAxisRatio S x j 0).arg-(polarAxisRatio S x j 1).arg)

theorem polar_axis_coordinate_real (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (i : Fin 2) :
    (polarAxisEntry (polarCoordinateUnitary x) j i).re=Real.sqrt (1-‖x‖^2) := by
  have h := polar_axis_coordinate_entries x j
  fin_cases i
  · simpa using congrArg Complex.re h.1
  · simpa using congrArg Complex.re h.2

theorem polar_axis_coordinate_norm_lower (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (j : Fin 3) (i : Fin 2) :
    7/8 ≤ ‖polarAxisEntry (polarCoordinateUnitary x) j i‖ := by
  exact (polar_coordinate_sqrt_bounds x hx).1.trans
    (by rw [← polar_axis_coordinate_real x j i]; exact Complex.re_le_norm _)

private theorem polar_axis_coordinate_ne_zero (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (j : Fin 3) (i : Fin 2) :
    polarAxisEntry (polarCoordinateUnitary x) j i ≠ 0 := by
  apply norm_pos_iff.mp
  have h := polar_axis_coordinate_norm_lower x hx j i
  linarith

theorem polar_ideal_phase_eq (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    polarPhaseMap 1 x=polarIdealPhase x := by
  ext j
  rw [polar_phase_map_entry_formula 1 x hx (by simp),Matrix.mul_one]
  have hc := polar_axis_coordinate_entries x j
  have ha : 0 < Real.sqrt (1-‖x‖^2) := by linarith [(polar_coordinate_sqrt_bounds x hx).1]
  rw [hc.1,hc.2,polar_arg_eq_arctan _ (by simpa using ha),polar_arg_eq_arctan _ (by simpa using ha)]
  simp [polarIdealPhase,polarNormalizedCoordinates,div_eq_mul_inv,mul_comm]
  ring

theorem polar_axis_error_lipschitz (S : Operator 2) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) (j : Fin 3) (i : Fin 2) :
    ‖(polarAxisEntry (polarCoordinateUnitary x*S) j i-polarAxisEntry (polarCoordinateUnitary x) j i)-
      (polarAxisEntry (polarCoordinateUnitary y*S) j i-polarAxisEntry (polarCoordinateUnitary y) j i)‖
      ≤ (1/56)*‖x-y‖ := by
  have he (t : EuclideanSpace ℝ (Fin 3)) :
      polarAxisEntry (polarCoordinateUnitary t*S) j i-polarAxisEntry (polarCoordinateUnitary t) j i =
      polarAxisEntry (polarCoordinateUnitary t*(S-1)) j i := by
    rw [Matrix.mul_sub,Matrix.mul_one,polar_axis_entry_sub]
  rw [he x,he y,← polar_axis_entry_sub,← Matrix.sub_mul]
  apply (polar_axis_entry_norm _ _ _).trans
  apply (norm_mul_le _ _).trans
  have h := mul_le_mul (polar_coordinate_unitary_lipschitz x y hx hy) hs
    (norm_nonneg _) (by positivity : 0 ≤ (8/7)*‖x-y‖)
  convert h using 1
  ring

theorem polar_axis_ratio_sub_one (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (j : Fin 3) (i : Fin 2) :
    polarAxisRatio S x j i-1 =
      (polarAxisEntry (polarCoordinateUnitary x*S) j i-polarAxisEntry (polarCoordinateUnitary x) j i)/
        polarAxisEntry (polarCoordinateUnitary x) j i := by
  unfold polarAxisRatio
  field_simp [polar_axis_coordinate_ne_zero x hx j i]

theorem polar_axis_ratio_near_one (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) (j : Fin 3) (i : Fin 2) :
    ‖polarAxisRatio S x j i-1‖ ≤ 1/56 := by
  rw [polar_axis_ratio_sub_one S x hx,norm_div]
  have h := div_le_div₀ (by norm_num : (0:ℝ)≤1/64)
    ((polar_axis_entry_root_error S x hx j i).trans hs) (by norm_num : (0:ℝ)<7/8)
    (polar_axis_coordinate_norm_lower x hx j i)
  norm_num at h
  exact h

private theorem polar_small_quotient_difference (e f c d : ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hc : 7/8 ≤ ‖c‖) (hd : 7/8 ≤ ‖d‖) (hf : ‖f‖ ≤ 1/64)
    (he : ‖e-f‖ ≤ (1/56)*D) (hcd : ‖c-d‖ ≤ (8/7)*D) :
    ‖e/c-f/d‖ ≤ (15/343)*D := by
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : e/c-f/d=(e-f)/c+f*(d-c)/(c*d) := by field_simp; ring
  have hfirst : ‖(e-f)/c‖ ≤ ((1/56)*D)/(7/8) := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) he (by norm_num) hc
  have hprod : 49/64 ≤ ‖c‖*‖d‖ := by
    have h := mul_le_mul hc hd (by norm_num : (0:ℝ)≤7/8) (by positivity)
    norm_num at h
    exact h
  have hlast : ‖f*(d-c)/(c*d)‖ ≤ ((1/64)*((8/7)*D))/(49/64) := by
    rw [norm_div,norm_mul,norm_mul,norm_sub_rev d c]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hf hcd (norm_nonneg _) (by norm_num)) (by norm_num) hprod
  rw [hid]
  exact (norm_add_le _ _).trans (by linarith)

theorem polar_axis_ratio_lipschitz (S : Operator 2) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) (j : Fin 3) (i : Fin 2) :
    ‖polarAxisRatio S x j i-polarAxisRatio S y j i‖ ≤ (15/343)*‖x-y‖ := by
  have h := polar_small_quotient_difference _ _ _ _ ‖x-y‖ (norm_nonneg _)
    (polar_axis_coordinate_norm_lower x hx j i) (polar_axis_coordinate_norm_lower y hy j i)
    ((polar_axis_entry_root_error S y hy j i).trans hs)
    (polar_axis_error_lipschitz S x y hx hy hs j i)
    (by rw [← polar_axis_entry_sub]
        exact (polar_axis_entry_norm _ _ _).trans (polar_coordinate_unitary_lipschitz x y hx hy))
  rw [← polar_axis_ratio_sub_one S x hx,← polar_axis_ratio_sub_one S y hy] at h
  simpa only [sub_sub_sub_cancel_right] using h

theorem polar_phase_correction_identity (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) :
    polarPhaseCorrection S x=polarPhaseMap S x-polarIdealPhase x := by
  rw [← polar_ideal_phase_eq x hx]
  ext j
  change (polarAxisRatio S x j 0).arg-(polarAxisRatio S x j 1).arg =
    polarPhaseMap S x j-polarPhaseMap 1 x j
  have hp (i : Fin 2) : 0 < (polarAxisEntry (polarCoordinateUnitary x*S) j i).re := by
    linarith [(polar_axis_amplitude_bounds S x hx hs j i).1]
  have hc (i : Fin 2) : 0 < (polarAxisEntry (polarCoordinateUnitary x) j i).re := by
    rw [polar_axis_coordinate_real]
    linarith [(polar_coordinate_sqrt_bounds x hx).1]
  rw [polar_phase_map_entry_formula S x hx hs,polar_phase_map_entry_formula 1 x hx (by simp),
    Matrix.mul_one]
  simp only [polarAxisRatio,polar_arg_div_right_half _ _ (hp _) (hc _)]
  ring

theorem polar_phase_correction_lipschitz (S : Operator 2) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) :
    ‖polarPhaseCorrection S x-polarPhaseCorrection S y‖ ≤ (768/4235)*‖x-y‖ := by
  have he (j : Fin 3) (i : Fin 2) : |(polarAxisRatio S x j i).arg-(polarAxisRatio S y j i).arg| ≤
      (3136/3025)*((15/343)*‖x-y‖) :=
    (polar_arg_lipschitz_near_one _ _ (polar_axis_ratio_near_one S x hx hs j i)
      (polar_axis_ratio_near_one S y hy hs j i)).trans
      (mul_le_mul_of_nonneg_left (polar_axis_ratio_lipschitz S x y hx hy hs j i) (by norm_num))
  have hv := polar_euclidean_uniform_bound (polarPhaseCorrection S x-polarPhaseCorrection S y)
    (2*(3136/3025)*((15/343)*‖x-y‖)) (by positivity) (fun j => by
      change |((polarAxisRatio S x j 0).arg-(polarAxisRatio S x j 1).arg)-
        ((polarAxisRatio S y j 0).arg-(polarAxisRatio S y j 1).arg)| ≤ _
      have hid (a b c d : ℝ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring
      rw [hid]
      have h := abs_sub_le ((polarAxisRatio S x j 0).arg-(polarAxisRatio S y j 0).arg) 0
        ((polarAxisRatio S x j 1).arg-(polarAxisRatio S y j 1).arg)
      simp only [sub_zero,zero_sub,abs_neg] at h
      exact h.trans (by linarith [he j 0,he j 1]))
  exact hv.trans (by nlinarith [norm_nonneg (x-y)])

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
