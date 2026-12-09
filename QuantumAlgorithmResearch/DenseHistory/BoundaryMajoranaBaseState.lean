import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicRoundNorm
set_option backward.isDefEq.respectTransparency false
/-!
The actual p+2-term rational Taylor tables are rounded entry by entry into
the materialized signed integer state used by the doubling kernel. Floor
is Int-valued, including negative numerators; there is no toNat conversion.
The complete initial matrix/vector rounding bounds come from the actual
scalar floor and the public real-L2 norm consumers, not caller residuals.

The final finite-polynomial real-cast identities concern the SAME stored
Taylor E/a. No exp remainder, source normalization, orthogonality, parameter
schedule, ODE success law or matrix-exponential value enters the constructor.
Dimension/precision zero are total. These dense stored tables do not establish
the Python sparse-base operation count or a CPU/bit-time result.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaBaseState

open Matrix
open BoundaryMajoranaTaylorTable (MatrixTable VectorTable)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def taylor {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    BoundaryMajoranaTaylorTable.State d :=
  BoundaryMajoranaTaylorTable.initializeTable A source (p+2)

/-- Every rounded numerator is actually stored; both fields read the same table. -/
def roundTable {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d) :
    BoundaryMajoranaDyadicKernel.State d where
  Z := Vector.ofFn (fun i => Vector.ofFn (fun j =>
    ⌊(2 : ℚ)^p*BoundaryMajoranaTaylorTable.matrixView old.E i j⌋))
  z := Vector.ofFn (fun i => ⌊(2 : ℚ)^p*BoundaryMajoranaTaylorTable.vectorView old.a i⌋)

def produce {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    BoundaryMajoranaDyadicKernel.State d := roundTable p (taylor A source p)

theorem roundTable_entry {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i j : Fin d) :
    BoundaryMajoranaDyadicKernel.entry (roundTable p old) i j =
      ⌊(2 : ℚ)^p*BoundaryMajoranaTaylorTable.matrixView old.E i j⌋ := by
  simp only [BoundaryMajoranaDyadicKernel.entry, roundTable, Vector.getElem_ofFn]

theorem roundTable_coordinate {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i : Fin d) :
    BoundaryMajoranaDyadicKernel.coordinate (roundTable p old) i =
      ⌊(2 : ℚ)^p*BoundaryMajoranaTaylorTable.vectorView old.a i⌋ := by
  simp only [BoundaryMajoranaDyadicKernel.coordinate, roundTable, Vector.getElem_ofFn]

theorem decodeMatrix_entry {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i j : Fin d) :
    BoundaryMajoranaDyadicKernel.decodeMatrix p (roundTable p old) i j =
      FilteredEvolution.Clock.dyadicRound p (BoundaryMajoranaTaylorTable.matrixView old.E i j) := by
  simp only [BoundaryMajoranaDyadicKernel.decodeMatrix, roundTable_entry,
    BoundaryMajoranaDyadicKernel.scale_cast, FilteredEvolution.Clock.dyadicRound]

theorem decodeVector_entry {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i : Fin d) :
    BoundaryMajoranaDyadicKernel.decodeVector p (roundTable p old) i =
      FilteredEvolution.Clock.dyadicRound p (BoundaryMajoranaTaylorTable.vectorView old.a i) := by
  simp only [BoundaryMajoranaDyadicKernel.decodeVector, roundTable_coordinate,
    BoundaryMajoranaDyadicKernel.scale_cast, FilteredEvolution.Clock.dyadicRound]

theorem decodeMatrix_eq {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d) :
    BoundaryMajoranaDyadicKernel.decodeMatrix p (roundTable p old) =
      (BoundaryMajoranaTaylorTable.matrixView old.E).map (FilteredEvolution.Clock.dyadicRound p) := by
  ext i j
  exact decodeMatrix_entry p old i j

theorem decodeVector_eq {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d) :
    BoundaryMajoranaDyadicKernel.decodeVector p (roundTable p old) =
      fun i => FilteredEvolution.Clock.dyadicRound p (BoundaryMajoranaTaylorTable.vectorView old.a i) := by
  funext i
  exact decodeVector_entry p old i

theorem matrix_entry_error_rat {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i j : Fin d) :
    |BoundaryMajoranaDyadicKernel.decodeMatrix p (roundTable p old) i j-
      BoundaryMajoranaTaylorTable.matrixView old.E i j| ≤ 1/(2 : ℚ)^p := by
  rw [decodeMatrix_entry, abs_sub_comm]
  exact FilteredEvolution.Clock.dyadicRound_error p _

theorem vector_entry_error_rat {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i : Fin d) :
    |BoundaryMajoranaDyadicKernel.decodeVector p (roundTable p old) i-
      BoundaryMajoranaTaylorTable.vectorView old.a i| ≤ 1/(2 : ℚ)^p := by
  rw [decodeVector_entry, abs_sub_comm]
  exact FilteredEvolution.Clock.dyadicRound_error p _

noncomputable def exactMatrix {d : ℕ} (old : BoundaryMajoranaTaylorTable.State d) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => (BoundaryMajoranaTaylorTable.matrixView old.E i j : ℝ)

noncomputable def exactVector {d : ℕ} (old : BoundaryMajoranaTaylorTable.State d) : Fin d → ℝ :=
  fun i => (BoundaryMajoranaTaylorTable.vectorView old.a i : ℝ)

theorem matrix_entry_error_real {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i j : Fin d) :
    |BoundaryMajoranaDyadicRoundNorm.realMatrix p (roundTable p old) i j-exactMatrix old i j| ≤
      1/(2 : ℝ)^p := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (matrix_entry_error_rat p old i j)
  push_cast at hh
  exact hh

theorem vector_entry_error_real {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d)
    (i : Fin d) :
    |BoundaryMajoranaDyadicRoundNorm.realVector p (roundTable p old) i-exactVector old i| ≤
      1/(2 : ℝ)^p := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (vector_entry_error_rat p old i)
  push_cast at hh
  exact hh

/-- Complete actual initialization-rounding residual, real L2 operator norm. -/
theorem matrix_round_norm {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d) :
    ‖BoundaryMajoranaDyadicRoundNorm.realMatrix p (roundTable p old)-exactMatrix old‖ ≤
      (d : ℝ)/(2 : ℝ)^p := by
  have hh := BoundaryMajoranaDyadicRoundNorm.matrix_norm_le_of_abs_entry
    (BoundaryMajoranaDyadicRoundNorm.realMatrix p (roundTable p old)-exactMatrix old)
    (1/(2 : ℝ)^p) (by positivity) (matrix_entry_error_real p old)
  simpa only [div_eq_mul_inv, one_mul] using hh

/-- Complete actual initialization-rounding residual, genuine Euclidean vector norm. -/
theorem vector_round_norm {d : ℕ} (p : ℕ) (old : BoundaryMajoranaTaylorTable.State d) :
    ‖(WithLp.toLp 2 (BoundaryMajoranaDyadicRoundNorm.realVector p (roundTable p old)-
      exactVector old) : EuclideanSpace ℝ (Fin d))‖ ≤ ((d : ℝ)+1)/(2 : ℝ)^p := by
  have hh := BoundaryMajoranaDyadicRoundNorm.vector_norm_le_of_abs_coordinate
    (BoundaryMajoranaDyadicRoundNorm.realVector p (roundTable p old)-exactVector old)
    (1/(2 : ℝ)^p) (by positivity) (vector_entry_error_real p old)
  simpa only [div_eq_mul_inv, one_mul] using hh

theorem produce_matrix_round_norm {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    ‖BoundaryMajoranaDyadicRoundNorm.realMatrix p (produce A source p)-exactMatrix (taylor A source p)‖ ≤
      (d : ℝ)/(2 : ℝ)^p := matrix_round_norm p (taylor A source p)

theorem produce_vector_round_norm {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    ‖(WithLp.toLp 2 (BoundaryMajoranaDyadicRoundNorm.realVector p (produce A source p)-
      exactVector (taylor A source p)) : EuclideanSpace ℝ (Fin d))‖ ≤ ((d : ℝ)+1)/(2 : ℝ)^p :=
  vector_round_norm p (taylor A source p)

theorem taylor_E {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    BoundaryMajoranaTaylorTable.matrixView (taylor A source p).E =
      ∑ r ∈ Finset.range (p+2), BoundaryMajoranaTaylorTable.termFormula A r :=
  BoundaryMajoranaTaylorTable.initialize_E A source (p+2) (by omega)

theorem taylor_a {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    BoundaryMajoranaTaylorTable.vectorView (taylor A source p).a =
      ∑ r ∈ Finset.range (p+2), BoundaryMajoranaTaylorTable.averageFormula A source r :=
  BoundaryMajoranaTaylorTable.initialize_a A source (p+2) (by omega)

noncomputable def inputRealMatrix {d : ℕ} (A : MatrixTable d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (BoundaryMajoranaTaylorTable.matrixView A i j : ℝ)

noncomputable def inputRealSource {d : ℕ} (source : VectorTable d) : Fin d → ℝ :=
  fun i => (BoundaryMajoranaTaylorTable.vectorView source i : ℝ)

private theorem cast_power_entry {d : ℕ} (A : MatrixTable d) (r : ℕ) (i j : Fin d) :
    (((BoundaryMajoranaTaylorTable.matrixView A)^r) i j : ℝ) = ((inputRealMatrix A)^r) i j := by
  have hmap : (BoundaryMajoranaTaylorTable.matrixView A).map (Rat.cast : ℚ → ℝ) =
      inputRealMatrix A := rfl
  have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
    (Matrix.map_pow (BoundaryMajoranaTaylorTable.matrixView A) (Rat.castHom ℝ) r)
  simpa only [Matrix.map_apply, Rat.coe_castHom, hmap] using hh

/-- Same materialized Taylor E, transported through the actual finite Rat cast. -/
theorem taylor_E_real {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    exactMatrix (taylor A source p) =
      ∑ r ∈ Finset.range (p+2), (r.factorial : ℝ)⁻¹ • (inputRealMatrix A)^r := by
  ext i j
  change (BoundaryMajoranaTaylorTable.matrixView (taylor A source p).E i j : ℝ) = _
  rw [taylor_E]
  simp only [Matrix.sum_apply, BoundaryMajoranaTaylorTable.termFormula, Matrix.smul_apply,
    smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, cast_power_entry]

/-- Same materialized Taylor a, before any analytic integral-remainder theorem. -/
theorem taylor_a_real {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    exactVector (taylor A source p) =
      ∑ r ∈ Finset.range (p+2), ((r+1).factorial : ℝ)⁻¹ •
        ((inputRealMatrix A)^r*ᵥinputRealSource source) := by
  funext i
  change (BoundaryMajoranaTaylorTable.vectorView (taylor A source p).a i : ℝ) = _
  rw [taylor_a]
  simp only [Finset.sum_apply, BoundaryMajoranaTaylorTable.averageFormula,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_inv, Rat.cast_natCast, cast_power_entry, inputRealSource]

theorem produce_shape {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    (BoundaryMajoranaDyadicKernel.matrixArray (produce A source p)).size = d ∧
      (BoundaryMajoranaDyadicKernel.vectorArray (produce A source p)).size = d ∧
      ∀ i : Fin d, ((produce A source p).Z[i.val]).toArray.size = d :=
  BoundaryMajoranaDyadicKernel.stored_shape (produce A source p)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaBaseState
