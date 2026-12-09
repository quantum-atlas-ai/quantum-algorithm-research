import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationInput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleComplete
set_option backward.isDefEq.respectTransparency false
/-! Actual-result totality and same-execution trace extraction. No candidate
array or contact packet is an input of the complete original-source producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Extract ONLY the data actually returned by the two executable stages. -/
theorem boundary_cayley_rotation_run_extract (p : BoundaryCayleyInput) (s : ℕ)
    (result : BoundaryCayleyRotationResult) (h : boundaryCayleyRotationRun p s = some result) :
    ∃ (r : BoundaryCayleyContactResult) (k : BoundaryCayleyKnownPoleResult),
      boundaryCayleyContactRun p = some r ∧
      boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p r) (s+2) = some k ∧
      result = ⟨r,k,boundaryCayleyRotationShift r s,boundaryCayleyRotationQuotient r s,
        boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s⟩ := by
  cases hr : boundaryCayleyContactRun p with
  | none => rw [boundaryCayleyRotationRun,hr] at h; contradiction
  | some r =>
    cases hk : boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p r) (s+2) with
    | none =>
      rw [boundaryCayleyRotationRun,hr] at h
      dsimp only at h
      rw [hk] at h
      contradiction
    | some k =>
      rw [boundaryCayleyRotationRun,hr] at h
      dsimp only at h
      rw [hk] at h
      dsimp only at h
      exact ⟨r,k,rfl,hk,(Option.some.inj h).symm⟩

/-- Full G4: original source promise and circle bound yield an actual finite
DYADIC output for every target, rather than an analytic pullback surrogate. -/
theorem boundary_cayley_rotation_complete_certificate :
    ∀ p : BoundaryCayleyInput, boundaryCayleyLinearSourcePromise p →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
      ∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult, boundaryCayleyRotationRun p s = some r := by
  intro p hp hb s
  obtain ⟨r,hr⟩ := boundary_cayley_linear_source_has_output p hp
  have ha := boundary_cayley_rotation_known_pole_admissible p r hr hb
  obtain ⟨k,hk⟩ := boundary_cayley_known_pole_complete_certificate
    (boundaryCayleyRotateInput p r) ha (s+2)
  refine ⟨⟨r,k,boundaryCayleyRotationShift r s,boundaryCayleyRotationQuotient r s,
    boundaryCayleyClearRotate r (boundaryCayleyKnownPoleOutput k) s⟩,?_⟩
  simp only [boundaryCayleyRotationRun,hr,hk,boundaryCayleyRotationQuotient,boundaryCayleyClearRotate]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
