import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalPointCorrectness
import Mathlib.Data.List.Forall2
set_option backward.isDefEq.respectTransparency false
/-! A single finite preparation serves a whole batch, including duplicates. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G551: same original Q, actual binary values and one preparation charge. -/
theorem strict_rational_point_batch : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ (t : ℕ) (points : List GaussianIntegerFraction),
    (∀ z∈points, 0<z.denominator ∧ ‖gaussianPointValue z‖≤1) →
    let r := strictRationalPointBatch d u t input points
    r.results.length=points.length ∧
    List.Forall₂ (fun z v => 0<v.quotient.divisor ∧
      ‖gaussianScalarDecode r.prepared.precision v.quotient.value-
        P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t) points r.results ∧
    r.charge=r.prepared.charge+(r.results.map (fun v => v.charge)).sum := by
  intro d u input hd hP
  obtain ⟨Q,hs,hall⟩ := strict_rational_point_common_factor d u input hd hP
  refine ⟨Q,hs,?_⟩
  intro t points hp
  refine ⟨List.length_map _,?_,rfl⟩
  change List.Forall₂ _ points (points.map (strictRationalPointQuery (strictRationalPointPrepare d u t input)))
  rw [List.forall₂_map_right_iff,List.forall₂_same]
  intro z hz
  have h := hp z hz
  exact ⟨((strict_rational_point_prepared d u t input hd hP).2.2 z h.1 h.2).1,
    (hall t z h.1 h.2).1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
