import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Explicit input lookup and materialized finite output preserve the existing
whole-circle theorem. Only signed integer payload, not peak heap, is bounded. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Materialization preserves every value of the old coefficient function. -/
theorem gaussian_array_input_materialize (d : ℕ) (a : GaussianDyadicInput d) :
    gaussianArrayInput (gaussianArrayMaterialize a) = a := by
  cases a
  simp only [gaussianArrayMaterialize, gaussianArrayInput, Vector.getElem_ofFn]

/-- Converting an explicit array to the functional interface and back is exact. -/
theorem gaussian_array_materialize_input (d : ℕ) (x : GaussianDyadicArray d) :
    gaussianArrayMaterialize (gaussianArrayInput x) = x := by
  cases x with
  | mk p xs =>
    dsimp only [gaussianArrayMaterialize, gaussianArrayInput]
    congr 1
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]

/-- G210: both representation roundtrips, with no input-access hypothesis. -/
theorem gaussian_array_roundtrips (d : ℕ) (a : GaussianDyadicInput d) (x : GaussianDyadicArray d) :
    gaussianArrayInput (gaussianArrayMaterialize a) = a ∧
    gaussianArrayMaterialize (gaussianArrayInput x) = x :=
  ⟨gaussian_array_input_materialize d a, gaussian_array_materialize_input d x⟩

/-- The materialized result is exactly the previously verified producer output. -/
theorem gaussian_array_output_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianArrayInput (gaussianArrayFiniteOutput d t input) =
      generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input) :=
  gaussian_array_input_materialize d _

/-- G211: the same original-input circle guarantee with literal array data. -/
theorem gaussian_array_finite_residual (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let out := gaussianArrayFiniteOutput d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    gaussianArrayInput out = generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input) ∧
    q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := by
  have h := general_floor_optimized_finite_residual d t (gaussianArrayInput input) hd hP
  dsimp only
  rw [gaussian_array_output_eq]
  exact ⟨rfl, h.1, h.2.1⟩

private theorem materialize_payload (d : ℕ) (a : GaussianDyadicInput d)
    (h : ∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) :
    gaussianArrayPayload (gaussianArrayMaterialize a) ≤
      a.precision.size + (d + 1) * (2 * a.precision + 6) := by
  dsimp only [gaussianArrayPayload, gaussianArrayMaterialize]
  simp only [Vector.getElem_ofFn]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (d + 1), (2 * a.precision + 6) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := h i
      change (a.realNumerator i).natAbs.size + (a.imagNumerator i).natAbs.size + 2 ≤
        2 * a.precision + 6
      omega
    _ = _ := by simp

/-- G212: only the returned exponent and d+1 signed pairs contribute here. -/
theorem gaussian_array_output_payload (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let out := gaussianArrayFiniteOutput d t input
    out.coefficients.toArray.size = d + 1 ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) := by
  refine ⟨(gaussianArrayFiniteOutput d t input).coefficients.size_toArray, ?_⟩
  exact materialize_payload d (generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input))
    (general_floor_optimized_finite_residual d t (gaussianArrayInput input) hd hP).2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
