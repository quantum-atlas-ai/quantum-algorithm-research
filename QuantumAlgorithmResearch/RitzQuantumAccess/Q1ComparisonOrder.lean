import Qatlib.Concepts.ClusterPatterns.AdaptiveEuler.CountedClusterSequence
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler

/-!
# Unique most-significant first difference and the actual register order

The predicate is derived from the existing MSB-first `bitVecEquiv`, rather than
assuming an ordering oracle. The phase product contains at most one negative
factor, and all theorems include the empty register.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open scoped Classical BigOperators

/-- The first unequal MSB position has `m=1`, `u=0`. -/
def q1ComparisonFirstDifference (b : ℕ) (m u : Reg b) (i : Fin b) : Prop :=
  (∀ j : Fin b, j.val < i.val → m j = u j) ∧ m i = true ∧ u i = false

theorem q1_comparison_first_difference_unique (b : ℕ) (m u : Reg b)
    (i j : Fin b) (hi : q1ComparisonFirstDifference b m u i)
    (hj : q1ComparisonFirstDifference b m u j) : i = j := by
  rcases hi with ⟨hip, him, hiu⟩
  rcases hj with ⟨hjp, hjm, hju⟩
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he := hjp i hlt
    simp [him, hiu] at he
  · have he := hip j hgt
    simp [hjm, hju] at he

private theorem q1_event_cons_zero (b : ℕ) (a d : Bool) (m u : Reg b) :
    q1ComparisonFirstDifference (b+1) (Fin.cons a m) (Fin.cons d u) 0 ↔
      a = true ∧ d = false := by
  simp [q1ComparisonFirstDifference]

private theorem q1_event_cons_succ (b : ℕ) (a d : Bool) (m u : Reg b) (i : Fin b) :
    q1ComparisonFirstDifference (b+1) (Fin.cons a m) (Fin.cons d u) i.succ ↔
      a = d ∧ q1ComparisonFirstDifference b m u i := by
  constructor
  · rintro ⟨hp, hm, hu⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hp 0 (by simp)
    · intro j hj
      simpa using hp j.succ (by simpa using hj)
    · simpa using hm
    · simpa using hu
  · rintro ⟨had, hp, hm, hu⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      revert hj
      refine Fin.cases ?_ (fun k => ?_) j
      · intro _
        simpa using had
      · intro hj
        simpa using hp k (by simpa using hj)
    · simpa using hm
    · simpa using hu

private theorem q1_event_cons_exists (b : ℕ) (a d : Bool) (m u : Reg b) :
    (∃ i, q1ComparisonFirstDifference (b+1) (Fin.cons a m) (Fin.cons d u) i) ↔
      (a = true ∧ d = false) ∨
        (a = d ∧ ∃ i, q1ComparisonFirstDifference b m u i) := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      exact Or.inl ((q1_event_cons_zero b a d m u).mp hi)
    · intro hi
      obtain ⟨had, hj⟩ := (q1_event_cons_succ b a d m u j).mp hi
      exact Or.inr ⟨had, j, hj⟩
  · rintro (h | ⟨had, i, hi⟩)
    · exact ⟨0, (q1_event_cons_zero b a d m u).mpr h⟩
    · exact ⟨i.succ, (q1_event_cons_succ b a d m u i).mpr ⟨had, hi⟩⟩

/-- Exact numerical order, including the empty register. -/
theorem q1_comparison_first_difference_iff (b : ℕ) (m u : Reg b) :
    (∃ i, q1ComparisonFirstDifference b m u i) ↔
      (bitVecEquiv b u).val < (bitVecEquiv b m).val := by
  induction b with
  | zero => simp
  | succ b ih =>
    generalize ha : m 0 = a
    generalize hd : u 0 = d
    let mt : Reg b := Fin.tail m
    let ut : Reg b := Fin.tail u
    have hmc : m = Fin.cons a mt := by
      rw [← ha]
      exact (Fin.cons_self_tail m).symm
    have huc : u = Fin.cons d ut := by
      rw [← hd]
      exact (Fin.cons_self_tail u).symm
    rw [hmc, huc, q1_event_cons_exists, bitVecEquiv_cons_val, bitVecEquiv_cons_val]
    rw [ih mt ut]
    have hm := (bitVecEquiv b mt).isLt
    have hu := (bitVecEquiv b ut).isLt
    cases a <;> cases d <;> simp [boolEquivFin2] <;> omega

/-- The unique first-difference phase is negative exactly for `m > u`.
The complementary overall phase required by G24 adds its fixed dummy `-I`. -/
theorem q1_comparison_first_difference_product (b : ℕ) (m u : Reg b) :
    (∏ i : Fin b, if q1ComparisonFirstDifference b m u i then (-1 : ℂ) else 1) =
      if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val then 1 else -1 := by
  classical
  by_cases he : ∃ i, q1ComparisonFirstDifference b m u i
  · obtain ⟨i, hi⟩ := he
    have hlt := (q1_comparison_first_difference_iff b m u).mp ⟨i, hi⟩
    rw [if_neg (Nat.not_le.mpr hlt)]
    calc
      _ = (if q1ComparisonFirstDifference b m u i then (-1 : ℂ) else 1) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          have hj : ¬ q1ComparisonFirstDifference b m u j := by
            intro hj
            exact hji (q1_comparison_first_difference_unique b m u j i hj hi)
          simp [hj]
        · intro hni
          exact (hni (Finset.mem_univ i)).elim
      _ = -1 := by simp [hi]
  · have hn (i : Fin b) : ¬ q1ComparisonFirstDifference b m u i := by
      intro hi
      exact he ⟨i, hi⟩
    have hle : (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val := by
      apply Nat.le_of_not_gt
      intro hlt
      exact he ((q1_comparison_first_difference_iff b m u).mpr hlt)
    simp [hn, hle]

end QuantumAlgorithmResearch.RitzQuantumAccess
