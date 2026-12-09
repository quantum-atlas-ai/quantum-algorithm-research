import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationModel
import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Unitary change of variable preserves the unscaled canonical reference. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Scalar pullback does not increase a degree-two bound, including at zero. -/
theorem boundary_cayley_rotation_pullback_natDegree_le
    (Q : Polynomial ℂ) (eta : ℂ) (hQ : Q.natDegree ≤ 2) :
    (Q.comp (C (star eta) * X)).natDegree ≤ 2 := by
  calc
    _ ≤ Q.natDegree * (C (star eta) * X).natDegree := natDegree_comp_le
    _ ≤ 2 * 1 := Nat.mul_le_mul hQ
      (natDegree_mul_le.trans (by simp))
    _ = 2 := by decide

/-- The comparison reference is pulled back without amplitude scaling. All
clauses of canonical normalization, including the saturated zero case, persist. -/
theorem boundary_cayley_rotation_canonical_pullback
    (P Q : Polynomial ℂ) (eta : ℂ) (hunit : ‖eta‖ = 1)
    (hQ : BoundaryCanonical (P.comp (C eta * X)) Q 2) :
    BoundaryCanonical P (Q.comp (C (star eta) * X)) 2 := by
  have hnorm (z : ℂ) : ‖star eta * z‖ = ‖z‖ := by
    rw [norm_mul, norm_star, hunit, one_mul]
  have hcancel : eta * star eta = 1 := by
    simpa [hunit] using Complex.mul_conj' eta
  refine ⟨boundary_cayley_rotation_pullback_natDegree_le Q eta hQ.1, ?_, ?_⟩
  · intro z hz
    have h := hQ.2.1 (star eta * z) (by rw [hnorm, hz])
    simpa only [eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, hcancel,
      one_mul] using h
  · rcases hQ.2.2 with hzero | ⟨hpos, him, hfree⟩
    · left
      simp only [hzero, zero_comp]
    · right
      refine ⟨?_, ?_, ?_⟩
      · simpa only [eval_comp, eval_mul, eval_C, eval_X, mul_zero] using hpos
      · simpa only [eval_comp, eval_mul, eval_C, eval_X, mul_zero] using him
      · intro z hz
        simpa only [eval_comp, eval_mul, eval_C, eval_X] using
          hfree (star eta * z) (by rw [hnorm]; exact hz)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
