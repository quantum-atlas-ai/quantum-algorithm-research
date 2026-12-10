import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailData
set_option backward.isDefEq.respectTransparency false
/-! Accuracy of actual array-produced packets, measured on their full square.
Tail masses and rational ratios are generated from the original array. A zero
tail has the exact identity reference. This is a single coefficient-plane
statement, not an error bound on a whole many-body quantum unitary. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailError

open Matrix BoundaryMajoranaTailData
open TaylorTreeRotation TaylorControlledNode BoundaryMajoranaGivensData
open scoped Classical Matrix.Norms.L2Operator

noncomputable def referencePlane (v : Array ℚ) (j : ℕ) : Matrix Bool Bool ℂ :=
  if tailMass v j=0 then 1 else
    planeRotation
      (signReal (negativeCos v j)*Real.sqrt ((coefficient v j:ℝ)^2/(tailMass v j:ℝ)))
      (signReal (negativeSin v j)*Real.sqrt (1-(coefficient v j:ℝ)^2/(tailMass v j:ℝ)))

theorem actual_square_error (v : Array ℚ) (j : Fin v.size) (b : ℕ) :
    ‖realRotation (halfData v j.val b)*realRotation (halfData v j.val b)-
      referencePlane v j.val‖ ≤ 4/(2:ℝ)^b := by
  by_cases ht : tailMass v j.val=0
  · rw [halfData_zero_tail v j.val b ht,referencePlane,if_pos ht]
    have hi : realRotation (1,0)= (1 : Matrix Bool Bool ℂ) := by
      ext a c
      cases a <;> cases c <;> norm_num [realRotation]
    rw [hi,Matrix.one_mul,sub_self,norm_zero]
    positivity
  · have hp : 0<tailMass v j.val :=
      lt_of_le_of_ne (tailMass_nonneg v j.val) (Ne.symm ht)
    rw [halfData_positive_tail v j.val b hp,referencePlane,if_neg ht]
    have he := signedHalfData_square_error (numerator v j.val) (denominator v j.val) b
      (negativeCos v j.val) (negativeSin v j.val)
      (denominator_pos v j.val) (numerator_le_denominator v j)
    rw [probability_ratio_real] at he
    exact he

/-- Active physical conjugation uses the adjoint coefficient plane. Both
the actual square and its reference are transported in the same direction. -/
theorem actual_active_square_error (v : Array ℚ) (j : Fin v.size) (b : ℕ) :
    ‖(realRotation (halfData v j.val b)*realRotation (halfData v j.val b))ᴴ-
      (referencePlane v j.val)ᴴ‖ ≤ 4/(2:ℝ)^b := by
  rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  exact actual_square_error v j b

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailError
