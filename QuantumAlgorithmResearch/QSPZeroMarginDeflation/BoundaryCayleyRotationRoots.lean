import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationModel
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option backward.isDefEq.respectTransparency false
/-! Multiset covariance for a nonzero linear change of variable. These are
mathematical observers only; factorization is not a runtime root backend. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

/-- Every root, with its full multiplicity, transforms contravariantly under
nonzero scalar composition. This also includes the zero polynomial. -/
theorem boundary_cayley_rotation_roots_comp (Q : Polynomial ℂ) (a : ℂ) (ha : a ≠ 0) :
    (Q.comp (C a * X)).roots = Q.roots.map (fun z => a⁻¹ * z) := by
  by_cases hQ : Q = 0
  · subst Q
    simp
  have hfactor := congrArg (fun p : Polynomial ℂ => p.comp (C a * X))
    (IsAlgClosed.splits Q).eq_prod_roots
  have hcomp : Q.comp (C a * X) = C Q.leadingCoeff *
      (Q.roots.map (fun z => C a * X - C z)).prod := by
    simpa only [mul_comp, C_comp, Polynomial.multiset_prod_comp,
      Multiset.map_map, Function.comp_apply, sub_comp, X_comp] using hfactor
  have hnonzero : (0 : Polynomial ℂ) ∉ Q.roots.map (fun z => C a * X - C z) := by
    intro h
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp h
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) hz
    exact ha (by simpa using hc)
  rw [hcomp, roots_C_mul _ (leadingCoeff_ne_zero.mpr hQ),
    roots_multiset_prod _ hnonzero, Multiset.bind_map]
  simp only [roots_C_mul_X_sub_C _ ha, Multiset.bind_singleton]

/-- Unitary pullback rotates only the boundary-root profile, retaining all
multiplicities. No whole-root equality of an approximation is assumed. -/
theorem boundary_cayley_rotation_pullback_boundary_roots
    (Q : Polynomial ℂ) (eta : ℂ) (hunit : ‖eta‖ = 1) :
    (Q.comp (C (star eta) * X)).roots.filter (fun z => ‖z‖ = 1) =
      (Q.roots.filter (fun z => ‖z‖ = 1)).map (fun z => eta * z) := by
  have heta : eta ≠ 0 := by
    intro h
    simp [h] at hunit
  have hinv : (star eta)⁻¹ = eta := by
    simpa only [starRingEnd_apply, star_star] using (Complex.inv_eq_conj (z := star eta)
      (by simpa only [norm_star] using hunit))
  rw [boundary_cayley_rotation_roots_comp Q (star eta) (star_ne_zero.mpr heta), hinv,
    Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro z _
  simp only [Function.comp_apply, norm_mul, hunit, one_mul]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
