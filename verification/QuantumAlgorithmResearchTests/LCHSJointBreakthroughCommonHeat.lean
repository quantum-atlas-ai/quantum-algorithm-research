module

public import Mathlib.Analysis.Complex.Norm
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCommonHeat

import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped ComplexConjugate
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCommonHeat

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The Hermitian numerical-range form of a complex residual between the
two antialigned configurations of a bond. The bond vanishes at both
endpoints, and each endpoint can have a different nonnegative site loss.
The estimate is uniform as either endpoint loss tends to zero. -/
theorem antialigned_pair_common_heat_absorption
    (x m C J r s : ℝ) (u v z : ℂ)
    (hx : 0 ≤ x) (hm : 0 < m)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrJ : r ≤ J) (hsJ : s ≤ J)
    (hz : ‖z‖ ≤ C * (2 * r + 2 * s)) :
    2 * x ^ 2 * (conj u * z * v).re -
        (x / m) * (2 * r * ‖u‖ ^ 2 + 2 * s * ‖v‖ ^ 2) ≤
      (2 * m * C ^ 2 * J) * x ^ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hentry : (conj u * z * v).re ≤ C * (2 * r + 2 * s) * |‖u‖| * |‖v‖| := by
    rw [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)]
    calc
      _ ≤ ‖conj u * z * v‖ := Complex.re_le_norm _
      _ = (‖u‖ * ‖z‖) * ‖v‖ := by rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj]
      _ ≤ (‖u‖ * (C * (2 * r + 2 * s))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (norm_nonneg u))
          (norm_nonneg v)
      _ = _ := by ring
  calc
    _ ≤ m * C ^ 2 * (2 * J) * x ^ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
      two_point_heat_absorption x m C (2 * J) (2 * r) (2 * s) ‖u‖ ‖v‖ _ hx hm
        (mul_nonneg zero_le_two hr) (mul_nonneg zero_le_two hs)
        (mul_le_mul_of_nonneg_left hrJ zero_le_two)
        (mul_le_mul_of_nonneg_left hsJ zero_le_two) hentry
    _ = _ := by ring

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
