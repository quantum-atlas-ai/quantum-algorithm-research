module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! # Kernel transport through a positive comparison

This finite-dimensional lemma is used with the actual damped parent and
the already proved complete difference matrix. The input is an operator
kernel equation, not a numerical zero threshold or an assumed common kernel.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- If `B` and `c A - B` are positive, every actual zero vector of `A`
is also a zero vector of the difference. No sign assumption on `c` is needed. -/
theorem fullDifference_kernel_of_plain_kernel
    (A B : Matrix ι ι ℂ) (c : ℂ) (hB : B.PosSemidef)
    (hD : (c • A - B).PosSemidef) (z : ι → ℂ) (hz : A *ᵥ z = 0) :
    (c • A - B) *ᵥ z = 0 := by
  have he : star z ⬝ᵥ ((c • A - B) *ᵥ z) = -(star z ⬝ᵥ (B *ᵥ z)) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hz]
  apply (hD.dotProduct_mulVec_zero_iff (x := z)).mp
  apply le_antisymm
  · rw [he]
    exact neg_nonpos.mpr (hB.dotProduct_mulVec_nonneg z)
  · exact hD.dotProduct_mulVec_nonneg z

end QuantumAlgorithmResearch.GibbsParentHamiltonian
