module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSRowSpace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Three-local SAT matrices for Sum-QLS
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace SumQLSSat

/-- The computational basis of the Hilbert space on `n` qubits. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A normalized 3-CNF clause stores its support and the bit that falsifies each literal.
Repeated literals can be coalesced, and clauses with opposite literals can be discarded. -/
structure Clause (n : ℕ) where
  support : Finset (Fin n)
  badBit : support → Bool
  arity : support.card ≤ 3

/-- A clause is violated exactly when all supported bits match the falsifying pattern. -/
def Clause.bad {n : ℕ} (c : Clause n) (s : Assignment n) : Prop :=
  ∀ i : c.support, s i.1 = c.badBit i

instance {n : ℕ} (c : Clause n) (s : Assignment n) : Decidable (c.bad s) :=
  inferInstanceAs (Decidable (∀ i : c.support, s i.1 = c.badBit i))

/-- A 3-CNF formula lists its normalized clauses by index. -/
abbrev Formula (n m : ℕ) := Fin m → Clause n

/-- Classical verification of an assignment checks every clause. -/
def Satisfies {n m : ℕ} (F : Formula n m) (s : Assignment n) : Prop :=
  ∀ j, ¬ (F j).bad s

instance {n m : ℕ} (F : Formula n m) (s : Assignment n) : Decidable (Satisfies F s) :=
  inferInstanceAs (Decidable (∀ j, ¬ (F j).bad s))

/-- The one-qubit Hadamard entries in the computational basis. -/
def hadBit (a b : Bool) : ℝ :=
  if a && b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹

/-- The two single-qubit rows have unit norm and zero mutual inner product. -/
private theorem hadBit_orth (a b : Bool) :
    ∑ s : Bool, hadBit a s * hadBit b s = if a = b then 1 else 0 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases a <;> cases b <;> norm_num [hadBit, Fintype.sum_bool, h]

/-- The tensor product of the one-qubit Hadamards, with columns indexed by assignments. -/
def walsh (n : ℕ) : Matrix (Assignment n) (Assignment n) ℂ :=
  fun a b => ((∏ i, hadBit (a i) (b i) : ℝ) : ℂ)

/-- The adjoint of the tensor Hadamard is itself. -/
theorem walsh_adjoint (n : ℕ) : (walsh n)ᴴ = walsh n := by
  ext a b
  rw [Matrix.conjTranspose_apply, Complex.star_def, walsh, Complex.conj_ofReal, walsh]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [hadBit, Bool.and_comm]

/-- Tensor Hadamard rows are orthonormal. -/
theorem walsh_square (n : ℕ) : walsh n * walsh n = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have symm (u v : Bool) : hadBit u v = hadBit v u := by simp [hadBit, Bool.and_comm]
  have hterm (s : Assignment n) : walsh n a s * walsh n s b =
      ((∏ i, (hadBit (a i) (s i) * hadBit (b i) (s i)) : ℝ) : ℂ) := by
    simp only [walsh, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [symm (s i) (b i)]
  simp only [hterm, ← Complex.ofReal_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i s => hadBit (a i) s * hadBit (b i) s)]
  simp only [hadBit_orth]
  by_cases h : a = b
  · subst b
    simp
  · have hex : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i, hi⟩ := hex
    have hz : (∏ j, if a j = b j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz]
    simp [h]

/-- Encode a real diagonal in the assignment basis. -/
def diag {n : ℕ} (f : Assignment n → ℝ) : Matrix (Assignment n) (Assignment n) ℂ :=
  Matrix.diagonal fun s => (f s : ℂ)

/-- Reexpress a real diagonal as an operator in the computational basis. -/
def xDiagonal {n : ℕ} (f : Assignment n → ℝ) : Matrix (Assignment n) (Assignment n) ℂ :=
  walsh n * diag f * walsh n

/-- Conjugation transports pointwise multiplication to operator composition. -/
theorem xDiagonal_mul {n : ℕ} (f g : Assignment n → ℝ) :
    xDiagonal f * xDiagonal g = xDiagonal (fun s => f s * g s) := by
  unfold xDiagonal
  calc
    _ = walsh n * diag f * (walsh n * walsh n) * diag g * walsh n := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [walsh_square, diag, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]

/-- Real X-diagonal operators are Hermitian. -/
theorem xDiagonal_adjoint {n : ℕ} (f : Assignment n → ℝ) :
    (xDiagonal f)ᴴ = xDiagonal f := by
  have hstar : star (fun s => (f s : ℂ)) = fun s => (f s : ℂ) :=
    funext fun s => Complex.conj_ofReal (f s)
  simp [xDiagonal, walsh_adjoint, diag, hstar, Matrix.mul_assoc]

/-- The constant-one diagonal gives the identity. -/
theorem xDiagonal_one (n : ℕ) : xDiagonal (fun _ : Assignment n => 1) = 1 := by
  have h : diag (fun _ : Assignment n => 1) = 1 := by simp [diag, Matrix.diagonal_one]
  simp [xDiagonal, h, walsh_square]

/-- The coefficient of the projector selecting the violated assignment of a clause. -/
def badWeight {n : ℕ} (c : Clause n) (s : Assignment n) : ℝ :=
  if c.bad s then 1 else 0

/-- The projector onto the assignments violating a clause, in the computational basis. -/
def badProjector {n : ℕ} (c : Clause n) : Matrix (Assignment n) (Assignment n) ℂ :=
  xDiagonal (badWeight c)

/-- The bad-clause operator is an orthogonal projector. -/
theorem badProjector_spec {n : ℕ} (c : Clause n) :
    (badProjector c)ᴴ = badProjector c ∧ badProjector c * badProjector c = badProjector c := by
  have h (s : Assignment n) : badWeight c s * badWeight c s = badWeight c s := by
    unfold badWeight
    split <;> simp
  exact ⟨xDiagonal_adjoint _, by simp [badProjector, xDiagonal_mul, h]⟩

/-- The complementary qubits carry only the identity. Each supported qubit carries
the rank-one projector onto the appropriate one-qubit X eigenstate. -/
theorem badProjector_tensor {n : ℕ} (c : Clause n) (u v : Assignment n) :
    badProjector c u v =
      ((∏ i : Fin n, if h : i ∈ c.support then
        hadBit (u i) (c.badBit ⟨i, h⟩) * hadBit (v i) (c.badBit ⟨i, h⟩)
      else if u i = v i then 1 else 0 : ℝ) : ℂ) := by
  classical
  let part (i : Fin n) (b : Bool) : ℝ :=
    if h : i ∈ c.support then if b = c.badBit ⟨i, h⟩ then 1 else 0 else 1
  have hpart (s : Assignment n) : badWeight c s = ∏ i, part i (s i) := by
    by_cases hs : c.bad s
    · rw [badWeight, ite_eq_left hs]
      symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ c.support
      · simp [part, hi, hs ⟨i, hi⟩]
      · simp [part, hi]
    · rw [badWeight, ite_eq_right hs]
      symm
      unfold Clause.bad at hs
      push Not at hs
      obtain ⟨i, hi⟩ := hs
      exact Finset.prod_eq_zero (Finset.mem_univ i.1) (by simp [part, i.2, hi])
  unfold badProjector xDiagonal
  rw [Matrix.mul_apply]
  simp only [diag, Matrix.mul_diagonal, walsh, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  simp only [hpart, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i s => hadBit (u i) s * part i s * hadBit s (v i))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have symm (a b : Bool) : hadBit a b = hadBit b a := by simp [hadBit, Bool.and_comm]
  have hbit (s : Bool) : hadBit s (v i) = hadBit (v i) s := symm _ _
  simp only [hbit]
  by_cases hi : i ∈ c.support
  · simp [part, hi, mul_ite, ite_mul]
  · simpa [part, hi] using hadBit_orth (u i) (v i)

/-- A strictly positive local term shifts the bad-clause projector by a scalar. -/
def localTerm {n : ℕ} (δ : ℝ) (c : Clause n) : Matrix (Assignment n) (Assignment n) ℂ :=
  xDiagonal (fun s => δ + badWeight c s)

/-- A local term is the shifted bad-clause projector. -/
theorem localTerm_eq {n : ℕ} (δ : ℝ) (c : Clause n) :
    localTerm δ c = (δ : ℂ) • (1 : Matrix (Assignment n) (Assignment n) ℂ) + badProjector c := by
  have h : diag (fun s => δ + badWeight c s) =
      (δ : ℂ) • (1 : Matrix (Assignment n) (Assignment n) ℂ) + diag (badWeight c) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diag]
    · simp [diag, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  simp [localTerm, xDiagonal, h, Matrix.mul_add, Matrix.add_mul, walsh_square, badProjector]

/-- Each violated clause contributes one energy unit above the common floor. -/
def eigenvalue {n m : ℕ} (F : Formula n m) (δ : ℝ) (s : Assignment n) : ℝ :=
  m * δ + ∑ j, badWeight (F j) s

/-- The actual SAT Hamiltonian is the sum of all shifted local terms. -/
def hamiltonian {n m : ℕ} (F : Formula n m) (δ : ℝ) :
    Matrix (Assignment n) (Assignment n) ℂ :=
  ∑ j, localTerm δ (F j)

/-- The Walsh columns diagonalize the Hamiltonian with the violation-count eigenvalues. -/
theorem hamiltonian_diagonal {n m : ℕ} (F : Formula n m) (δ : ℝ) :
    hamiltonian F δ = xDiagonal (eigenvalue F δ) := by
  unfold hamiltonian localTerm xDiagonal
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 1
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [diag, eigenvalue, Matrix.sum_apply, Finset.sum_add_distrib, ← Complex.ofReal_sum]
  · simp [diag, Matrix.diagonal_apply_ne _ h, Matrix.sum_apply]

/-- Multiplication by the physical Hamiltonian scales each Walsh column by its eigenvalue. -/
theorem hamiltonian_mul_walsh {n m : ℕ} (F : Formula n m) (δ : ℝ) :
    hamiltonian F δ * walsh n = walsh n * diag (eigenvalue F δ) := by
  rw [hamiltonian_diagonal]
  simp [xDiagonal, Matrix.mul_assoc, walsh_square]

/-- Every eigenvalue lies within the promised interval. -/
theorem eigenvalue_bounds {n m : ℕ} (F : Formula n m) (δ : ℝ) (s : Assignment n) :
    m * δ ≤ eigenvalue F δ s ∧ eigenvalue F δ s ≤ m * δ + m := by
  have hb (j : Fin m) : 0 ≤ badWeight (F j) s ∧ badWeight (F j) s ≤ 1 := by
    unfold badWeight
    split <;> norm_num
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hb j).1), ?_⟩
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hb j).2)
  have hs : (∑ j, badWeight (F j) s) ≤ (m : ℝ) := by simpa using h
  unfold eigenvalue
  linarith

/-- A satisfying assignment attains the spectral floor. -/
theorem eigenvalue_sat {n m : ℕ} {F : Formula n m} {s : Assignment n} (δ : ℝ)
    (hs : Satisfies F s) : eigenvalue F δ s = m * δ := by
  have hbad (j : Fin m) : ¬ (F j).bad s := hs j
  simp [eigenvalue, badWeight, hbad]

/-- Every nonsatisfying assignment costs at least one additional energy unit. -/
theorem eigenvalue_bad {n m : ℕ} {F : Formula n m} {s : Assignment n} (δ : ℝ)
    (hs : ¬ Satisfies F s) : m * δ + 1 ≤ eigenvalue F δ s := by
  unfold Satisfies at hs
  push Not at hs
  obtain ⟨j, hj⟩ := hs
  have h : 1 ≤ ∑ i, badWeight (F i) s := by
    calc
      1 = badWeight (F j) s := by simp [badWeight, hj]
      _ ≤ ∑ i, badWeight (F i) s := Finset.single_le_sum
        (f := fun i => badWeight (F i) s)
        (fun i _ => by unfold badWeight; split <;> norm_num) (Finset.mem_univ j)
  unfold eigenvalue
  linarith

/-- On an unsatisfiable formula the entire spectrum has the one-unit gap. -/
theorem eigenvalue_unsat {n m : ℕ} (F : Formula n m) (δ : ℝ)
    (h : ¬ ∃ s, Satisfies F s) (s : Assignment n) :
    m * δ + 1 ≤ eigenvalue F δ s :=
  eigenvalue_bad δ fun hs => h ⟨s, hs⟩

/-- A unique satisfying assignment is the only floor mode; all others have a one-unit gap. -/
theorem eigenvalue_unique {n m : ℕ} (F : Formula n m) (δ : ℝ) (s : Assignment n)
    (hs : Satisfies F s) (hu : ∀ t, Satisfies F t → t = s) :
    eigenvalue F δ s = m * δ ∧ ∀ t, t ≠ s → m * δ + 1 ≤ eigenvalue F δ t :=
  ⟨eigenvalue_sat δ hs, fun t ht => eigenvalue_bad δ fun hb => ht (hu t hb)⟩

/-- The sparse computational-basis input is the ket of the all-zero string. -/
def rhs (n : ℕ) : Matrix (Assignment n) (Fin 1) ℂ :=
  fun s _ => if s = fun _ => false then 1 else 0

/-- The Walsh amplitude of the sparse right-hand side is uniform across all assignments. -/
theorem rhs_walsh {n : ℕ} (s : Assignment n) :
    (walsh n * rhs n) s 0 = (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  simp [Matrix.mul_apply, rhs, mul_ite, walsh, hadBit]

end SumQLSSat
