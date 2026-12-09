import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointResources
import Mathlib.Data.List.Forall2
set_option backward.isDefEq.respectTransparency false
/-! One encoded-input preparation plus the actual query fees over a list.
No factor or intermediate word bounds are supplied by the caller. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G557: original-Q accuracy and complete declared costs share the actual batch. -/
theorem compact_rational_point_batch : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
  ∀ (t : ℕ) (points : List GaussianIntegerFraction),
    (∀ z∈points,0<z.denominator ∧ ‖gaussianPointValue z‖≤1) →
    let r := compactRationalPointBatch d u t input points
    let A := compactRationalPointA d u t
    let k := strictGramUniformGrid d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u+2)
    r.results.length=points.length ∧
    List.Forall₂ (fun z v => 0<v.quotient.divisor ∧
      ‖gaussianScalarDecode r.prepared.original.precision v.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
      GaussianScalarBits v.quotient.value (t+strictRootSafeGuard u+8)) points r.results ∧
    r.charge=r.prepared.charge+(r.results.map (fun v => v.charge)).sum ∧
    r.charge≤(2:ℕ)^136*((gaussianArrayPayload input)^2+2^k*A^7)+
      (2:ℕ)^60*(d+2)^3*(points.map (fun z => (A+gaussianPointWords z+16)^2)).sum := by
  intro d u input hd hP
  obtain ⟨Q,hs,hall⟩ := compact_rational_point_common_factor d u input hd hP
  refine ⟨Q,hs,?_⟩
  intro t points hp
  refine ⟨List.length_map _,?_,rfl,?_⟩
  · change List.Forall₂ _ points (points.map (compactRationalPointQuery (compactRationalPointPrepare d u t input)))
    rw [List.forall₂_map_right_iff,List.forall₂_same]
    intro z hz
    exact hall t z (hp z hz).1 (hp z hz).2
  · let p := compactRationalPointPrepare d u t input
    let A := compactRationalPointA d u t
    let C := (2:ℕ)^60*(d+2)^3
    have hq : (points.map (fun z => (compactRationalPointQuery p z).charge)).sum≤
        C*(points.map (fun z => (A+gaussianPointWords z+16)^2)).sum := by
      clear hp
      induction points with
      | nil => simp
      | cons z zs ih =>
        have h := compact_rational_point_query_resources d u t input hd hP z
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add h ih
    have hprep := compact_rational_point_prepare_charge d u t input hd hP
    have hid : (compactRationalPointBatch d u t input points).charge=
        p.charge+(points.map (fun z => (compactRationalPointQuery p z).charge)).sum := by
      simp only [compactRationalPointBatch,List.map_map,Function.comp_def]
      rfl
    exact hid.trans_le (Nat.add_le_add hprep hq)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
