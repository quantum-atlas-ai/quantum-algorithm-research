import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseIdeal
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Actual axis amplitudes and stable dependence on the observed root -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def polarAxisEntry (B : Operator 2) (j : Fin 3) (i : Fin 2) : ℂ :=
  (pauliBasisMatrix j*B*(pauliBasisMatrix j).conjTranspose) i i

theorem polar_axis_entry_sub (A B : Operator 2) (j : Fin 3) (i : Fin 2) :
    polarAxisEntry (A-B) j i=polarAxisEntry A j i-polarAxisEntry B j i := by
  simp [polarAxisEntry,Matrix.mul_sub,Matrix.sub_mul]

theorem polar_axis_entry_norm (B : Operator 2) (j : Fin 3) (i : Fin 2) :
    ‖polarAxisEntry B j i‖ ≤ ‖B‖ :=
  (polar_entry_norm _ _ _).trans (l2_norm_sandwich_le _ _ _
    (l2_norm_unitary_le_one (pauliBasisMatrix_unitary j))
    (l2_norm_unitary_le_one (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary (pauliBasisMatrix_unitary j))))

theorem polar_axis_coordinate_entries (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    polarAxisEntry (polarCoordinateUnitary x) j 0 = (Real.sqrt (1-‖x‖^2) : ℂ)+Complex.I*x j ∧
    polarAxisEntry (polarCoordinateUnitary x) j 1 = (Real.sqrt (1-‖x‖^2) : ℂ)-Complex.I*x j := by
  have h := polar_axis_diagonals (Real.sqrt (1-‖x‖^2)) 1 (fun j => x j) 0 j
  fin_cases j <;>
    simpa [polarCoordinateUnitary,polarAxisEntry,polarHermitian,pauliObservable,polarMix,dotProduct,
      cross_apply,sub_eq_add_neg] using h

theorem polar_axis_entry_root_error (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (j : Fin 3) (i : Fin 2) :
    ‖polarAxisEntry (polarCoordinateUnitary x*S) j i-polarAxisEntry (polarCoordinateUnitary x) j i‖
      ≤ ‖S-1‖ := by
  rw [← polar_axis_entry_sub,show polarCoordinateUnitary x*S-polarCoordinateUnitary x =
    polarCoordinateUnitary x*(S-1) by rw [Matrix.mul_sub,Matrix.mul_one]]
  exact (polar_axis_entry_norm _ _ _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (polar_coordinate_unitary x hx))))

theorem polar_axis_entry_root_difference (S T : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (j : Fin 3) (i : Fin 2) :
    ‖polarAxisEntry (polarCoordinateUnitary x*S) j i-polarAxisEntry (polarCoordinateUnitary x*T) j i‖
      ≤ ‖S-T‖ := by
  rw [← polar_axis_entry_sub,← Matrix.mul_sub]
  exact (polar_axis_entry_norm _ _ _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (polar_coordinate_unitary x hx))))

theorem polar_axis_amplitude_bounds (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) (j : Fin 3) (i : Fin 2) :
    55/64 ≤ (polarAxisEntry (polarCoordinateUnitary x*S) j i).re ∧
    |(polarAxisEntry (polarCoordinateUnitary x*S) j i).im| ≤ 9/64 := by
  have he := (polar_axis_entry_root_error S x hx j i).trans hs
  have hr := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  have hxj : |x j| ≤ 1/8 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x j).trans hx
  have ha := (polar_coordinate_sqrt_bounds x hx).1
  have hc := polar_axis_coordinate_entries x j
  fin_cases i
  · change 55/64 ≤ (polarAxisEntry (polarCoordinateUnitary x*S) j 0).re ∧
      |(polarAxisEntry (polarCoordinateUnitary x*S) j 0).im| ≤ 9/64
    change |(polarAxisEntry (polarCoordinateUnitary x*S) j 0-
      polarAxisEntry (polarCoordinateUnitary x) j 0).re| ≤ 1/64 at hr
    change |(polarAxisEntry (polarCoordinateUnitary x*S) j 0-
      polarAxisEntry (polarCoordinateUnitary x) j 0).im| ≤ 1/64 at hi
    rw [hc.1] at hr hi
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at hr
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.I_im,Complex.I_re,Complex.ofReal_re,zero_mul,one_mul,zero_add] at hi
    exact ⟨by linarith [(abs_le.mp hr).1],(by
      have h := abs_add_le ((polarAxisEntry (polarCoordinateUnitary x*S) j 0).im-x j) (x j)
      simpa only [sub_add_cancel] using h.trans (by linarith))⟩
  · change 55/64 ≤ (polarAxisEntry (polarCoordinateUnitary x*S) j 1).re ∧
      |(polarAxisEntry (polarCoordinateUnitary x*S) j 1).im| ≤ 9/64
    change |(polarAxisEntry (polarCoordinateUnitary x*S) j 1-
      polarAxisEntry (polarCoordinateUnitary x) j 1).re| ≤ 1/64 at hr
    change |(polarAxisEntry (polarCoordinateUnitary x*S) j 1-
      polarAxisEntry (polarCoordinateUnitary x) j 1).im| ≤ 1/64 at hi
    rw [hc.2] at hr hi
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at hr
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_re,zero_mul,one_mul,zero_add,zero_sub,sub_neg_eq_add] at hi
    exact ⟨by linarith [(abs_le.mp hr).1],(by
      have h := abs_sub_le ((polarAxisEntry (polarCoordinateUnitary x*S) j 1).im+x j) 0 (x j)
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_right] at h
      linarith)⟩

theorem polar_phase_map_entry_formula (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hs : ‖S-1‖ ≤ 1/64) (j : Fin 3) :
    polarPhaseMap S x j = (polarAxisEntry (polarCoordinateUnitary x*S) j 0).arg-
      (polarAxisEntry (polarCoordinateUnitary x*S) j 1).arg := by
  have hp : 0 < (polarAxisEntry (polarCoordinateUnitary x*S) j 0).re := by
    linarith [(polar_axis_amplitude_bounds S x hx hs j 0).1]
  have hm : 0 < (polarAxisEntry (polarCoordinateUnitary x*S) j 1).re := by
    linarith [(polar_axis_amplitude_bounds S x hx hs j 1).1]
  exact polar_arg_product_right_half _ _ hp hm

/-- One of G51's complete contracts: the full root matrix perturbs the real phase vector stably. -/
theorem polar_phase_root_perturbation (S T : Operator 2)
    (_hS : S.IsHermitian) (_hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    ‖polarPhaseMap S x-polarPhaseMap T x‖ ≤ 5*‖S-T‖ := by
  have he (j : Fin 3) (i : Fin 2) :
      |(polarAxisEntry (polarCoordinateUnitary x*S) j i).arg-
        (polarAxisEntry (polarCoordinateUnitary x*T) j i).arg| ≤ (4096/3025)*‖S-T‖ := by
    have h := polar_arg_lipschitz_amplitude _ _
      (polar_axis_amplitude_bounds S x hx hs j i).1
      (polar_axis_amplitude_bounds T x hx ht j i).1
      (polar_axis_amplitude_bounds T x hx ht j i).2
    exact h.trans (mul_le_mul_of_nonneg_left (polar_axis_entry_root_difference S T x hx j i)
      (by norm_num))
  have hv := polar_euclidean_uniform_bound (polarPhaseMap S x-polarPhaseMap T x)
    (2*(4096/3025)*‖S-T‖) (by positivity) (fun j => by
      change |polarPhaseMap S x j-polarPhaseMap T x j| ≤ _
      rw [polar_phase_map_entry_formula S x hx hs,polar_phase_map_entry_formula T x hx ht]
      have h := abs_sub_le
        ((polarAxisEntry (polarCoordinateUnitary x*S) j 0).arg-
          (polarAxisEntry (polarCoordinateUnitary x*T) j 0).arg) 0
        ((polarAxisEntry (polarCoordinateUnitary x*S) j 1).arg-
          (polarAxisEntry (polarCoordinateUnitary x*T) j 1).arg)
      simp only [sub_zero,zero_sub,abs_neg] at h
      have hid (a b c d : ℝ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring
      rw [hid]
      exact h.trans (by linarith [he j 0,he j 1]))
  exact hv.trans (by nlinarith [norm_nonneg (S-T)])

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
