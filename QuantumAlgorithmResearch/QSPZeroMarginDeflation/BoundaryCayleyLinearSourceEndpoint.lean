import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearUniqueness
set_option backward.isDefEq.respectTransparency false
/-! Actual complete locator on the ORIGINAL linear-source-gcd promise class.
A full-circle bound adds all-contact uniqueness. Source multiplicity is not
silently identified with canonical-complement multiplicity or a dyadic output. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- A genuine source-only producer/consumer: no assumed return or supplied
contact appears among its inputs. The original program returns the unique point. -/
theorem boundary_cayley_linear_source_endpoint (p : BoundaryCayleyInput)
    (hp : boundaryCayleyLinearSourcePromise p)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) :
    ∃ r : BoundaryCayleyContactResult, boundaryCayleyContactRun p = some r ∧
      0 < r.etaDen ∧ boundaryCayleyContactPoint r ≠ 1 ∧
      ‖boundaryCayleyContactPoint r‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 ∧
      (boundaryCayleyRatSourcePolynomial p).rootMultiplicity r.coordinate = 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 →
        z = boundaryCayleyContactPoint r) := by
  obtain ⟨r,hr,hden,hpole,hunit,hcontact,hmult⟩ := boundary_cayley_linear_source_complete_certificate p hp
  exact ⟨r,hr,hden,hpole,hunit,hcontact,hmult,
    boundary_cayley_linear_contact_unique_certificate p r hr hbound⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
