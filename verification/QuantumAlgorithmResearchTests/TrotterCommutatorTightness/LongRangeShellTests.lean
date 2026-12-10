import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeShellBudget

/-! Literal geometry, real-weight certificate and exact full-cutoff consumers. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeShellTests
open TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeShell)
open scoped BigOperators

/-- The actual centre of a 3-by-3 open square has eight nearest neighbours. -/
theorem centre_shell :
    (latticeShell (fun _ : Fin 2 => (1 : Fin 3)) 1).card = 8 := by decide

/-- The corner loses neighbours; the infinite-lattice envelope is not an equality. -/
theorem corner_shell :
    (latticeShell (fun _ : Fin 2 => (0 : Fin 3)) 1).card = 3 := by decide

/-- A nonintegral exponent is bounded by exact integer arithmetic. -/
theorem half_integer_decay :
    (5 : ℝ)/16 ≤ rationalDecay 2 3 2 ∧ rationalDecay 2 3 2 ≤ 6/16 := by
  constructor
  · simpa using! dyadic_decay_lower 2 3 2 4 5 (by decide) (by decide) (by decide)
  · simpa using! dyadic_decay_upper 2 3 2 4 6 (by decide) (by decide) (by decide)

/-- Two-dimensional shell budgeting consumes a real, rather than rationalized, weight. -/
theorem square_neighbour_budget (x : LatticeSite 2 3) :
    latticeWindowWeight x 1 1 (fun m => rationalDecay (m+1) 3 2) ≤ 3 := by
  have h := latticeWindowWeight_dyadic x 1 1 3 2 4 (fun _ => 6) (by decide) (by decide)
    (by
      intro m hm
      have he : m = 1 := by simpa using! hm
      subst m
      norm_num)
  norm_num [latticeShellCapacity] at h
  exact h

/-- Full finite cutoff has no tail, at every decay exponent including zero. -/
theorem full_cutoff_tail (d L a b : ℕ) (x : LatticeSite d L) :
    latticeWindowWeight x ((L-1)+1) (L-1) (fun m => rationalDecay (m+1) a b) = 0 :=
  latticeWindowWeight_above_diameter x ((L-1)+1) (L-1) (by omega) _

#print axioms centre_shell
#print axioms corner_shell
#print axioms half_integer_decay
#print axioms square_neighbour_budget
#print axioms full_cutoff_tail
end TrotterLongRangeShellTests
