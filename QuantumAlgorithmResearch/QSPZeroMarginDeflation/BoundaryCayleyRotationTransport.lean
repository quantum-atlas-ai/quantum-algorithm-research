import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationRepresentation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationGeometry
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationRoots
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Full source-derived canonical and boundary-multiplicity transport. The
reference is never scaled; only the actual output has the positive gamma. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Classical

theorem boundary_cayley_rotation_transport_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      boundaryCayleyContactRun p = some r →
      (∀ S : Polynomial ℂ,
        BoundaryCanonical (boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r)) S 2 →
        BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyRotationPullback r S) 2) ∧
      (∀ (a : GaussianDyadicArray 2) (S : Polynomial ℂ) (s : ℕ),
        (boundaryCayleyArrayPolynomial a).roots.filter (fun z => ‖z‖ = 1) =
          S.roots.filter (fun z => ‖z‖ = 1) →
        (boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).roots.filter (fun z => ‖z‖ = 1) =
          (boundaryCayleyRotationPullback r S).roots.filter (fun z => ‖z‖ = 1)) := by
  intro p r hr
  obtain ⟨hD,_,_,_,_,hE,hunit,_⟩ := boundary_cayley_rat_contact_soundness_certificate p r hr
  constructor
  · intro S hS
    have hc : BoundaryCanonical
        ((boundaryCayleyInputPolynomial p).comp (C (boundaryCayleyContactPoint r)*X)) S 2 := by
      rw [← (boundary_cayley_rotation_input_certificate p r hD hE).2.2]
      exact hS
    exact boundary_cayley_rotation_canonical_pullback _ _ _ hunit hc
  · intro a S s hroots
    obtain ⟨_,_,_,hγ,_,_,_,_,hdecode⟩ := boundary_cayley_rotation_output_certificate r a s hE
    have hγ0 : (boundaryCayleyRotationGamma r s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hγ)
    rw [hdecode,roots_C_mul _ hγ0]
    change ((boundaryCayleyArrayPolynomial a).comp (C (star (boundaryCayleyContactPoint r))*X)).roots.filter
        (fun z => ‖z‖ = 1) =
      (S.comp (C (star (boundaryCayleyContactPoint r))*X)).roots.filter (fun z => ‖z‖ = 1)
    rw [boundary_cayley_rotation_pullback_boundary_roots _ _ hunit,
      boundary_cayley_rotation_pullback_boundary_roots _ _ hunit,hroots]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
