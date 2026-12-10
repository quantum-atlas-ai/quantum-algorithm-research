import QuantumAlgorithmResearch.DenseHistory.InputClockParameters
import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas
set_option backward.isDefEq.respectTransparency false
/-!
Materialized exact rational Taylor initialization. Every state field is an
Array-backed Vector, including both matrix tables. A shared newly stored
term is used to update OLD E and OLD a; no function-valued Matrix recurrence
is stored. Matrix/function views below are finite decoders of stored entries.

run r includes terms 0,...,r, starting with I,I,source. initializeTable N uses
run (N-1), exactly the Python range(1,N) convention: N=0 and N=1 BOTH return
the initial I,I,source. Consequently its N-term sum laws explicitly require
N>0. The actual ODE caller uses N=p+2. There is no fabricated Fin 0 seed:
the source is a supplied materialized vector, so dimension zero is total.

This is the generic exact-table middle layer, not a source-array adapter,
exponential tail, rounded doubling, automatic precision or CPU theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable

open Matrix
open scoped BigOperators

abbrev MatrixTable (d : ℕ) := Vector (Vector ℚ d) d
abbrev VectorTable (d : ℕ) := Vector ℚ d

def matrixView {d : ℕ} (M : MatrixTable d) : Matrix (Fin d) (Fin d) ℚ := fun i j => M[i.val][j.val]
def vectorView {d : ℕ} (v : VectorTable d) : Fin d → ℚ := fun i => v[i.val]

/-- Actual materialization, not a stored function closure. -/
def matrixTable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) : MatrixTable d :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => M i j))

def vectorTable {d : ℕ} (v : Fin d → ℚ) : VectorTable d := Vector.ofFn v

@[simp] theorem matrixView_table {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    matrixView (matrixTable M) = M := by
  ext i j
  simp only [matrixView, matrixTable, Vector.getElem_ofFn]

@[simp] theorem vectorView_table {d : ℕ} (v : Fin d → ℚ) : vectorView (vectorTable v) = v := by
  funext i
  simp only [vectorView, vectorTable, Vector.getElem_ofFn]

structure State (d : ℕ) where
  term : MatrixTable d
  E : MatrixTable d
  a : VectorTable d
  deriving Repr

def initial {d : ℕ} (source : VectorTable d) : State d :=
  let I := matrixTable (1 : Matrix (Fin d) (Fin d) ℚ)
  ⟨I, I, source⟩

/-- r is the NEW term index. run only calls this with r>=1. -/
def step {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) (old : State d) :
    State d :=
  let nextTerm := matrixTable ((r : ℚ)⁻¹ • (matrixView old.term*matrixView A))
  { term := nextTerm
    E := matrixTable (matrixView old.E+matrixView nextTerm)
    a := vectorTable (vectorView old.a+
      ((r+1 : ℕ) : ℚ)⁻¹ • (matrixView nextTerm*ᵥvectorView source)) }

theorem step_term {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (r : ℕ) (old : State d) :
    matrixView (step A source r old).term = (r : ℚ)⁻¹ • (matrixView old.term*matrixView A) := by
  simp only [step, matrixView_table]

theorem step_term_entry {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (r : ℕ) (old : State d) (i j : Fin d) :
    matrixView (step A source r old).term i j =
      (matrixView old.term*matrixView A) i j/(r : ℚ) := by
  rw [step_term]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem step_E {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (r : ℕ) (old : State d) :
    matrixView (step A source r old).E =
      matrixView old.E+matrixView (step A source r old).term := by
  simp only [step, matrixView_table]

theorem step_a {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (r : ℕ) (old : State d) :
    vectorView (step A source r old).a = vectorView old.a+
      ((r+1 : ℕ) : ℚ)⁻¹ • (matrixView (step A source r old).term*ᵥvectorView source) := by
  simp only [step, vectorView_table, matrixView_table]

/-- r actual updates, using the new term indices 1,...,r exactly once each. -/
def run {d : ℕ} (A : MatrixTable d) (source : VectorTable d) : ℕ → State d
  | 0 => initial source
  | r+1 => step A source (r+1) (run A source r)

/-- Proof-side finite power representation of the actual new term. -/
def termFormula {d : ℕ} (A : MatrixTable d) (r : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  (r.factorial : ℚ)⁻¹ • (matrixView A)^r

def averageFormula {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) : Fin d → ℚ :=
  ((r+1).factorial : ℚ)⁻¹ • ((matrixView A)^r*ᵥvectorView source)

private theorem factorial_inverse_step (r : ℕ) :
    ((r+1 : ℕ) : ℚ)⁻¹*(r.factorial : ℚ)⁻¹ = ((r+1).factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, _root_.mul_inv_rev]
  exact mul_comm _ _

theorem run_term {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) :
    matrixView (run A source r).term = termFormula A r := by
  induction r with
  | zero => simp [run, initial, termFormula]
  | succ r ih =>
    rw [run, step_term, ih]
    unfold termFormula
    rw [Matrix.smul_mul, smul_smul, ← pow_succ, factorial_inverse_step]

private theorem term_average {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) :
    ((r+1 : ℕ) : ℚ)⁻¹ • (termFormula A r*ᵥvectorView source) =
      averageFormula A source r := by
  unfold termFormula averageFormula
  rw [Matrix.smul_mulVec, smul_smul, factorial_inverse_step]

theorem run_E {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) :
    matrixView (run A source r).E = ∑ l ∈ Finset.range (r+1), termFormula A l := by
  induction r with
  | zero => simp [run, initial, termFormula]
  | succ r ih =>
    have ht : matrixView (step A source (r+1) (run A source r)).term = termFormula A (r+1) :=
      run_term A source (r+1)
    rw [run, step_E, ih, ht]
    exact (Finset.sum_range_succ _ _).symm

theorem run_a {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) :
    vectorView (run A source r).a = ∑ l ∈ Finset.range (r+1), averageFormula A source l := by
  induction r with
  | zero => simp [run, initial, averageFormula]
  | succ r ih =>
    have ht : matrixView (step A source (r+1) (run A source r)).term = termFormula A (r+1) :=
      run_term A source (r+1)
    rw [run, step_a, ih, ht, term_average]
    exact (Finset.sum_range_succ _ _).symm

/-- Three simultaneous actual-table invariants, with no supplied power/sum law. -/
theorem run_spec {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (r : ℕ) :
    matrixView (run A source r).term = termFormula A r ∧
      matrixView (run A source r).E = ∑ l ∈ Finset.range (r+1), termFormula A l ∧
      vectorView (run A source r).a = ∑ l ∈ Finset.range (r+1), averageFormula A source l :=
  ⟨run_term A source r, run_E A source r, run_a A source r⟩

/-- Literal Python range(1,N) convention, including its N=0 initial-state branch. -/
def initializeTable {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (N : ℕ) : State d :=
  run A source (N-1)

theorem initialize_zero {d : ℕ} (A : MatrixTable d) (source : VectorTable d) :
    initializeTable A source 0 = initial source := rfl

theorem initialize_one {d : ℕ} (A : MatrixTable d) (source : VectorTable d) :
    initializeTable A source 1 = initial source := rfl

theorem initialize_term {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (N : ℕ) :
    matrixView (initializeTable A source N).term = termFormula A (N-1) := run_term A source (N-1)

theorem initialize_E {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (N : ℕ) (hN : 0 < N) :
    matrixView (initializeTable A source N).E = ∑ l ∈ Finset.range N, termFormula A l := by
  have he : N-1+1 = N := by omega
  simpa only [initializeTable, he] using run_E A source (N-1)

theorem initialize_a {d : ℕ} (A : MatrixTable d) (source : VectorTable d)
    (N : ℕ) (hN : 0 < N) :
    vectorView (initializeTable A source N).a = ∑ l ∈ Finset.range N, averageFormula A source l := by
  have he : N-1+1 = N := by omega
  simpa only [initializeTable, he] using run_a A source (N-1)

theorem stored_shape {d : ℕ} (s : State d) :
    s.term.toArray.size = d ∧ s.E.toArray.size = d ∧ s.a.toArray.size = d :=
  ⟨s.term.size_toArray, s.E.size_toArray, s.a.size_toArray⟩

theorem stored_row_shape {d : ℕ} (s : State d) (i : Fin d) :
    s.term[i].toArray.size = d ∧ s.E[i].toArray.size = d :=
  ⟨s.term[i].size_toArray, s.E[i].size_toArray⟩

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable
