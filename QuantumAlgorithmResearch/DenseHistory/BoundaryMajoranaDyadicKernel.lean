import QuantumAlgorithmResearch.DenseHistory.InputClockParameters
import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas
import Mathlib.Data.Rat.Floor
set_option backward.isDefEq.respectTransparency false
/-!
Materialized signed integer state for one normalized-integral dyadic doubling.
Both new outputs read the same OLD matrix/vector. Vector.ofFn stores actual
Array-backed entries, so no recursive function-valued Matrix is a state.
Negative numerators use Int.ediv, with the actual positive dyadic denominator.

The rational decode identities are exact, and entry/coordinate round errors
are proved from the genuine scalar floor theorem. No caller residual, norm,
orthogonality, numerical ODE or success law is an input. This is a generic
middle kernel, not correctness of the complete original-chain array producer.
Zero dimension and precision zero are included; no Fin 0 value is fabricated.
No CPU, bit-width, Taylor initialization, bootstrap or parameter theorem is
asserted in this file.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicKernel

open Matrix
open scoped BigOperators

structure State (d : ℕ) where
  Z : Vector (Vector ℤ d) d
  z : Vector ℤ d
  deriving Repr

def scale (p : ℕ) : ℕ := 2^p

theorem scale_pos (p : ℕ) : 0 < scale p := pow_pos (by decide) p

theorem scale_cast (p : ℕ) : (scale p : ℚ) = (2 : ℚ)^p := by
  simp only [scale, Nat.cast_pow, Nat.cast_ofNat]

def entry {d : ℕ} (old : State d) (i j : Fin d) : ℤ := old.Z[i.val][j.val]
def coordinate {d : ℕ} (old : State d) (i : Fin d) : ℤ := old.z[i.val]

def matrixNumerator {d : ℕ} (old : State d) (i j : Fin d) : ℤ :=
  ∑ l : Fin d, entry old i l*entry old l j

def vectorDot {d : ℕ} (old : State d) (i : Fin d) : ℤ :=
  ∑ l : Fin d, entry old i l*coordinate old l

def averageNumerator {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) : ℤ :=
  (scale p : ℤ)*coordinate old i+vectorDot old i

/-- Both materialized outputs depend only on old, never on the new matrix. -/
def double {d : ℕ} (p : ℕ) (old : State d) : State d where
  Z := Vector.ofFn (fun i => Vector.ofFn (fun j =>
    Int.ediv (matrixNumerator old i j) (scale p : ℤ)))
  z := Vector.ofFn (fun i =>
    Int.ediv (averageNumerator p old i) ((2*scale p : ℕ) : ℤ))

theorem double_entry {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    entry (double p old) i j = matrixNumerator old i j/(scale p : ℤ) := by
  simp only [entry, double, Vector.getElem_ofFn]
  rfl

theorem double_coordinate {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    coordinate (double p old) i = averageNumerator p old i/((2*scale p : ℕ) : ℤ) := by
  simp only [coordinate, double, Vector.getElem_ofFn]
  rfl

/-- Recover the actual stored arrays, with no matrix interpretation. -/
def matrixArray {d : ℕ} (old : State d) : Array (Array ℤ) :=
  old.Z.toArray.map (fun row => row.toArray)

def vectorArray {d : ℕ} (old : State d) : Array ℤ := old.z.toArray

theorem stored_shape {d : ℕ} (old : State d) :
    (matrixArray old).size = d ∧ (vectorArray old).size = d ∧
      ∀ i : Fin d, (old.Z[i]).toArray.size = d := by
  exact ⟨by simp only [matrixArray, Array.size_map, Vector.size_toArray],
    old.z.size_toArray, fun i => (old.Z[i]).size_toArray⟩

theorem double_shape {d : ℕ} (p : ℕ) (old : State d) :
    (matrixArray (double p old)).size = d ∧ (vectorArray (double p old)).size = d ∧
      ∀ i : Fin d, ((double p old).Z[i]).toArray.size = d :=
  stored_shape (double p old)

/-- Rational interpretation reads the stored numerators. -/
def decodeMatrix {d : ℕ} (p : ℕ) (old : State d) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => (entry old i j : ℚ)/(scale p : ℚ)

def decodeVector {d : ℕ} (p : ℕ) (old : State d) : Fin d → ℚ :=
  fun i => (coordinate old i : ℚ)/(scale p : ℚ)

def averageInput {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) : ℚ :=
  (decodeVector p old i+(decodeMatrix p old*ᵥdecodeVector p old) i)/2

private theorem round_ratio (p : ℕ) (m : ℤ) (D : ℕ) (hD : 0 < D) :
    FilteredEvolution.Clock.dyadicRound p ((m : ℚ)/((D : ℚ)*(scale p : ℚ))) =
      ((m/(D : ℤ) : ℤ) : ℚ)/(scale p : ℚ) := by
  have hs : (scale p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (scale_pos p))
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  unfold FilteredEvolution.Clock.dyadicRound
  simp only [← scale_cast p]
  have he : (scale p : ℚ)*((m : ℚ)/((D : ℚ)*(scale p : ℚ))) = (m : ℚ)/(D : ℚ) := by
    field_simp [hs, hd]
  rw [he, Rat.floor_intCast_div_natCast]

theorem square_decode {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    (decodeMatrix p old*decodeMatrix p old) i j =
      (matrixNumerator old i j : ℚ)/((scale p : ℚ)*(scale p : ℚ)) := by
  simp only [Matrix.mul_apply, decodeMatrix, matrixNumerator, Int.cast_sum,
    Int.cast_mul, div_mul_div_comm, Finset.sum_div]

theorem vectorDot_decode {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    (decodeMatrix p old*ᵥdecodeVector p old) i =
      (vectorDot old i : ℚ)/((scale p : ℚ)*(scale p : ℚ)) := by
  simp only [Matrix.mulVec, dotProduct, decodeMatrix, decodeVector, vectorDot,
    Int.cast_sum, Int.cast_mul, div_mul_div_comm, Finset.sum_div]

theorem average_decode {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    averageInput p old i =
      (averageNumerator p old i : ℚ)/(((2*scale p : ℕ) : ℚ)*(scale p : ℚ)) := by
  have hs : (scale p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (scale_pos p))
  rw [averageInput, vectorDot_decode]
  unfold decodeVector averageNumerator
  push_cast
  field_simp [hs]

/-- Exact complete matrix-square rounding identity, including negative entries. -/
theorem double_decodeMatrix {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    decodeMatrix p (double p old) i j =
      FilteredEvolution.Clock.dyadicRound p ((decodeMatrix p old*decodeMatrix p old) i j) := by
  change (entry (double p old) i j : ℚ)/(scale p : ℚ) = _
  rw [double_entry, square_decode]
  exact (round_ratio p (matrixNumerator old i j) (scale p) (scale_pos p)).symm

/-- Exact OLD-E/OLD-a averaged update; the new matrix is absent on the right. -/
theorem double_decodeVector {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    decodeVector p (double p old) i =
      FilteredEvolution.Clock.dyadicRound p (averageInput p old i) := by
  change (coordinate (double p old) i : ℚ)/(scale p : ℚ) = _
  rw [double_coordinate, average_decode]
  exact (round_ratio p (averageNumerator p old i) (2*scale p)
    (Nat.mul_pos (by decide) (scale_pos p))).symm

theorem double_decodeMatrix_eq {d : ℕ} (p : ℕ) (old : State d) :
    decodeMatrix p (double p old) =
      (decodeMatrix p old*decodeMatrix p old).map (FilteredEvolution.Clock.dyadicRound p) := by
  ext i j
  exact double_decodeMatrix p old i j

theorem double_decodeVector_eq {d : ℕ} (p : ℕ) (old : State d) :
    decodeVector p (double p old) =
      fun i => FilteredEvolution.Clock.dyadicRound p (averageInput p old i) := by
  funext i
  exact double_decodeVector p old i

theorem matrix_round_error_rat {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    |decodeMatrix p (double p old) i j-(decodeMatrix p old*decodeMatrix p old) i j| ≤
      1/(scale p : ℚ) := by
  rw [double_decodeMatrix, abs_sub_comm]
  simpa only [scale_cast] using
    FilteredEvolution.Clock.dyadicRound_error p ((decodeMatrix p old*decodeMatrix p old) i j)

theorem vector_round_error_rat {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    |decodeVector p (double p old) i-averageInput p old i| ≤ 1/(scale p : ℚ) := by
  rw [double_decodeVector, abs_sub_comm]
  simpa only [scale_cast] using FilteredEvolution.Clock.dyadicRound_error p (averageInput p old i)

theorem matrix_round_error_real {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    |(decodeMatrix p (double p old) i j : ℝ)-
      ((decodeMatrix p old*decodeMatrix p old) i j : ℝ)| ≤ 1/(2 : ℝ)^p := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (matrix_round_error_rat p old i j)
  simpa [scale] using hh

theorem vector_round_error_real {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    |(decodeVector p (double p old) i : ℝ)-(averageInput p old i : ℝ)| ≤ 1/(2 : ℝ)^p := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (vector_round_error_rat p old i)
  simpa [scale] using hh

/-- Recover an actual materialized rational array for a later output adapter. -/
def decodedVectorArray {d : ℕ} (p : ℕ) (old : State d) : Array ℚ :=
  Array.ofFn (decodeVector p old)

theorem decodedVectorArray_size {d : ℕ} (p : ℕ) (old : State d) :
    (decodedVectorArray p old).size = d := by simp only [decodedVectorArray, Array.size_ofFn]

theorem decodedVectorArray_entry {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    (decodedVectorArray p old)[i.val]'(by rw [decodedVectorArray_size]; exact i.isLt) =
      decodeVector p old i := by
  simp only [decodedVectorArray, Array.getElem_ofFn]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicKernel
