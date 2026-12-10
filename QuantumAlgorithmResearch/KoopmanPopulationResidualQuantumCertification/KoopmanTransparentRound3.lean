module

public import Init.Data.List.Int.Sum
import Lean.Elab.Tactic.Omega

/-!

Round 3 arithmetic certificates for the 1988 research draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification

def bit (x : Bool) : Int := if x then 1 else 0

def falseProduct : List Bool → Int
  | [] => 1
  | x :: xs => (1 - bit x) * falseProduct xs

/-- The clause-violation polynomial vanishes exactly when the clause is true. -/
theorem clause_polynomial (xs : List Bool) :
    falseProduct xs = 1 - bit (xs.any id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [falseProduct, bit, ih]

/-- The quadratic AND equation has exactly the gate value as its Boolean output. -/
theorem and_equation (x y z : Bool) :
    bit z = bit x * bit y ↔ z = (x && y) := by
  cases x <;> cases y <;> cases z <;> decide

/-- The affine NOT equation has exactly the gate value as its Boolean output. -/
theorem not_equation (x z : Bool) :
    bit z = 1 - bit x ↔ z = !x := by
  cases x <;> cases z <;> decide

/-- The polynomial system of all clause equations has exactly the CNF witnesses. -/
theorem cnf_equations (clauses : List (List Bool)) :
    (∀ clause ∈ clauses, falseProduct clause = 0) ↔
      (∀ clause ∈ clauses, clause.any id = true) := by
  have he (clause : List Bool) :
      falseProduct clause = 0 ↔ clause.any id = true := by
    rw [clause_polynomial]
    cases clause.any id <;> decide
  exact ⟨fun h clause hc => (he clause).mp (h clause hc),
    fun h clause hc => (he clause).mpr (h clause hc)⟩

/-- Relative counts preserve every residual quadratic form with nonnegative row energies. -/
theorem count_sandwich (rows : List (Int × Int × Int))
    (h : ∀ (row : Int × Int × Int), row ∈ rows →
      0 ≤ row.2.2 ∧ 4 * row.1 ≤ 5 * row.2.1 ∧ 5 * row.2.1 ≤ 6 * row.1) :
    let exactEnergy := (rows.map fun row => row.1 * row.2.2).sum
    let approxEnergy := (rows.map fun row => row.2.1 * row.2.2).sum
    4 * exactEnergy ≤ 5 * approxEnergy ∧ 5 * approxEnergy ≤ 6 * exactEnergy := by
  induction rows with
  | nil => decide
  | cons row tail ih =>
    obtain ⟨he, hlo, hhi⟩ := h row (by simp)
    have ha := Int.mul_le_mul_of_nonneg_right hlo he
    have hb := Int.mul_le_mul_of_nonneg_right hhi he
    rw [Int.mul_assoc, Int.mul_assoc] at ha hb
    obtain ⟨hl, hh⟩ := ih (fun row hr => h row (by simp [hr]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    exact ⟨Int.add_le_add ha hl, Int.add_le_add hb hh⟩

/-- The relative energy envelopes strictly separate both promised thresholds after scaling. -/
theorem threshold_separation (t lowApprox highApprox : Int) (ht : 0 < t)
    (hl : 5 * lowApprox ≤ 6 * t) (hh : 16 * t ≤ 5 * highApprox) :
    lowApprox < 2 * t ∧ 2 * t < highApprox := by
  omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification
