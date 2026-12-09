module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!

# Diagonal assignment energies for the SAT reduction

Evaluate a clause list in a Boolean assignment and bound the corresponding
diagonal energy. Satisfying assignments attain the floor and every other
assignment costs at least one additional unit.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SumQLSRound2

/-- A Boolean literal stores its variable and the Boolean value that satisfies it. -/
structure Literal (n : ℕ) where
  variableIndex : Fin n
  positive : Bool

/-- An assignment violates a clause if every listed literal is false. -/
def clauseBad {n : ℕ} (assignment : Fin n → Bool) (clause : List (Literal n)) : Bool :=
  clause.all (fun lit => assignment lit.variableIndex != lit.positive)

/-- The number of clauses violated by a given assignment. -/
def violationCount {n : ℕ} (formula : List (List (Literal n)))
    (assignment : Fin n → Bool) : ℕ :=
  (formula.filter (clauseBad assignment)).length

/-- The SAT Hamiltonian eigenvalue in the assignment basis. -/
def satEigenvalue {n : ℕ} (formula : List (List (Literal n))) (assignment : Fin n → Bool)
    (delta : ℝ) : ℝ :=
  (formula.length : ℝ) * delta + (violationCount formula assignment : ℝ)

/-- The Boolean violation count vanishes exactly on satisfying assignments. -/
theorem violationCount_eq_zero_iff {n : ℕ} (formula : List (List (Literal n)))
    (s : Fin n → Bool) :
    violationCount formula s = 0 ↔ ∀ clause ∈ formula, ¬ clauseBad s clause := by
  simp only [violationCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]

/-- The diagonal eigenvalues lie in the promised interval. -/
theorem satEigenvalue_bounds {n : ℕ} (formula : List (List (Literal n))) (s : Fin n → Bool)
    (delta : ℝ) :
    (formula.length : ℝ) * delta ≤ satEigenvalue formula s delta ∧
      satEigenvalue formula s delta ≤ (formula.length : ℝ) * delta + (formula.length : ℝ) := by
  have hNat : violationCount formula s ≤ formula.length :=
    List.length_filter_le (clauseBad s) formula
  have hUpper : (violationCount formula s : ℝ) ≤ (formula.length : ℝ) := by exact_mod_cast hNat
  have hLower : (0 : ℝ) ≤ (violationCount formula s : ℝ) := Nat.cast_nonneg _
  unfold satEigenvalue
  exact ⟨le_add_of_nonneg_right hLower, add_le_add_right hUpper _⟩

/-- The promised minimum eigenvalue is attained precisely at witnesses. -/
theorem satEigenvalue_eq_floor_iff {n : ℕ} (formula : List (List (Literal n))) (s : Fin n → Bool)
    (delta : ℝ) :
    satEigenvalue formula s delta = (formula.length : ℝ) * delta ↔
      ∀ clause ∈ formula, ¬ clauseBad s clause := by
  rw [← violationCount_eq_zero_iff formula s]
  constructor
  · intro h
    have hc : (violationCount formula s : ℝ) = 0 := by
      unfold satEigenvalue at h
      linarith
    exact_mod_cast hc
  · intro h
    simp [satEigenvalue, h]

/-- Every nonwitness assignment lies at least one energy unit above the floor. -/
theorem satEigenvalue_nonwitness_gap {n : ℕ} (formula : List (List (Literal n)))
    (s : Fin n → Bool) (delta : ℝ) (hbad : ∃ clause ∈ formula, clauseBad s clause) :
    (formula.length : ℝ) * delta + 1 ≤ satEigenvalue formula s delta := by
  have hpos : 0 < violationCount formula s := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨clause, hmem, hb⟩ := hbad
    exact (violationCount_eq_zero_iff formula s).mp hz clause hmem hb
  have hcast : (1 : ℝ) ≤ (violationCount formula s : ℝ) := by
    have hNat : 1 ≤ violationCount formula s := hpos
    exact_mod_cast hNat
  exact add_le_add_right hcast _

end SumQLSRound2
