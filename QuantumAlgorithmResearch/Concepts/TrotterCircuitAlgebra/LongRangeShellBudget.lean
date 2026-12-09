module

public import Qatlib.Concepts.FiniteLattice.ShellBounds.LongRangeLatticeShells
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecayCertificate

@[expose] public section

/-! Actual lattice neighbours are partitioned by their integer infinity
distance. Nonnegative shell envelopes yield retained and discarded budgets. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_le_diameter latticeShell
  latticeShell_card_le)
open scoped Classical BigOperators

def latticeShellCapacity (d m : ℕ) : ℕ := (2*m+1)^d-(2*m-1)^d

def latticeWindowWeight {d L : ℕ} (x : LatticeSite d L)
    (lo hi : ℕ) (weight : ℕ → ℝ) : ℝ :=
  ∑ y, if lo ≤ latticeDist x y ∧ latticeDist x y ≤ hi then weight (latticeDist x y) else 0

/-- Exact grouping of the actual neighbours, with no infinite-volume replacement. -/
theorem latticeWindowWeight_eq_shells {d L : ℕ} (x : LatticeSite d L)
    (lo hi : ℕ) (weight : ℕ → ℝ) :
    latticeWindowWeight x lo hi weight =
      ∑ m ∈ Finset.Icc lo hi, ((latticeShell x m).card : ℝ)*weight m := by
  have h := Finset.sum_fiberwise_eq_sum_filter' (Finset.univ : Finset (LatticeSite d L))
    (Finset.Icc lo hi) (latticeDist x) weight
  simpa only [latticeWindowWeight, latticeShell, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_filter, Finset.mem_Icc] using! h.symm

theorem latticeWindowWeight_le {d L : ℕ} (x : LatticeSite d L)
    (lo hi : ℕ) (hlo : 0 < lo) (weight : ℕ → ℝ)
    (hweight : ∀ m ∈ Finset.Icc lo hi, 0 ≤ weight m) :
    latticeWindowWeight x lo hi weight ≤
      ∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)*weight m := by
  rw [latticeWindowWeight_eq_shells]
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_right _ (hweight m hm)
  exact_mod_cast latticeShell_card_le x m (lt_of_lt_of_le hlo (Finset.mem_Icc.mp hm).1)

/-- Empty tail at full diameter is an exact zero, including singleton/empty boxes. -/
theorem latticeWindowWeight_above_diameter {d L : ℕ} (x : LatticeSite d L)
    (lo hi : ℕ) (hlo : L-1 < lo) (weight : ℕ → ℝ) :
    latticeWindowWeight x lo hi weight = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  have hd := latticeDist_le_diameter x y
  have hn : ¬ (lo ≤ latticeDist x y ∧ latticeDist x y ≤ hi) := by omega
  simp only [if_neg hn]

/-- Exact integer comparisons certify the real power-law shell budget. -/
theorem latticeWindowWeight_dyadic {d L : ℕ} (x : LatticeSite d L)
    (lo hi a b w : ℕ) (z : ℕ → ℕ) (hlo : 0 < lo) (hb : 0 < b)
    (hcert : ∀ m ∈ Finset.Icc lo hi, (2^w)^b ≤ (z m)^b*(m+1)^a) :
    latticeWindowWeight x lo hi (fun m => rationalDecay (m+1) a b) ≤
      ∑ m ∈ Finset.Icc lo hi,
        (latticeShellCapacity d m : ℝ)*((z m : ℝ)/(2^w : ℕ)) := by
  calc
    _ ≤ ∑ m ∈ Finset.Icc lo hi,
        (latticeShellCapacity d m : ℝ)*rationalDecay (m+1) a b :=
      latticeWindowWeight_le x lo hi hlo _ (fun _ _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left
        (dyadic_decay_upper (m+1) a b w (z m) (by omega) hb (hcert m hm)) (by positivity)

#print axioms latticeShellCapacity
#print axioms latticeWindowWeight
#print axioms latticeWindowWeight_eq_shells
#print axioms latticeWindowWeight_le
#print axioms latticeWindowWeight_above_diameter
#print axioms latticeWindowWeight_dyadic
end TrotterLongRangeResearch
