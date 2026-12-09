import QuantumAlgorithmResearch.CouplingCPCharacterization.Core
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-!
# Explicit stationary weighting and qsample identification

This closes the finite source-representation bridge: the uniform positive
stationary law, its square-root qsample, and the literal weighted lift are
computed rather than given as free promises.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

open scoped BigOperators

/-- The actual stationary probability vector of the qutrit kernel. -/
noncomputable def stationary (_x : Point) : ℝ := 1 / 3

/-- The source qsample vector, with its actual positive square roots. -/
noncomputable def qsample (x : Point) : ℂ := (Real.sqrt (stationary x) : ℂ)

/-- Definition 6's coefficient, keeping all four stationary square roots visible. -/
noncomputable def stationaryRatio (x y a b : Point) : ℝ :=
  (Real.sqrt (stationary x) * Real.sqrt (stationary y)) /
    (Real.sqrt (stationary a) * Real.sqrt (stationary b))

/-- The weighted source formula before cancelling the uniform ratios. -/
noncomputable def weightedSourceLift (t : ℝ) (A : Operator 3) : Operator 3 :=
  fun x y => ∑ a : Point, ∑ b : Point,
    (stationaryRatio x y a b : ℂ) * (coupling t a b x y : ℂ) * A a b

theorem stationary_pos (x : Point) : 0 < stationary x := by
  norm_num [stationary]

theorem stationary_sum : (∑ x : Point, stationary x) = 1 := by
  norm_num [stationary, Fin.sum_univ_three]

theorem kernel_pos (a x : Point) : 0 < kernel a x := by
  norm_num [kernel]

theorem kernel_column_sum (x : Point) : (∑ a : Point, kernel a x) = 1 := by
  norm_num [kernel, Fin.sum_univ_three]

theorem kernel_stationary (a : Point) :
    (∑ x : Point, kernel a x * stationary x) = stationary a := by
  norm_num [kernel, stationary, Fin.sum_univ_three]

@[simp] theorem stationaryRatio_eq_one (x y a b : Point) :
    stationaryRatio x y a b = 1 := by
  have h : Real.sqrt (1 / 3 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  exact div_self (mul_ne_zero h h)

/-- Exact source identity on every complex matrix. -/
theorem weightedSourceLift_eq_sourceLift (t : ℝ) (A : Operator 3) :
    weightedSourceLift t A = sourceLift t A := by
  ext x y
  simp [weightedSourceLift, sourceLift]

/-- The target really is the source qsample projector. -/
theorem target_eq_qsample_outer :
    target = fun x y => qsample x * star (qsample y) := by
  ext x y
  simp only [target, qsample, stationary, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

end QuantumAlgorithmResearch.CouplingCPCharacterization
