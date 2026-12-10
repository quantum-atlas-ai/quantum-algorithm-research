module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceArithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Charged Gaussian addition along a supplied distinct-index list -/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianStructural


def sum {I : Type} (x : I → GaussianRational) :
    List I → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational
  | [] => ⟨0,1,0⟩
  | i::is =>
    let tail := sum x is
    let s := add (x i) tail.value
    ⟨s.value,tail.work+s.work+3,tail.cells+s.cells⟩

def sumWorkCap (n w : ℕ) : ℕ := n*(workCap w+3)+1

/-- Singleton and suffix subsets supply the two actual adder operands. -/
theorem sum_spec {I : Type} [DecidableEq I] (x : I → GaussianRational) (w : ℕ)
    (hs : ∀ S : Finset I, (compactGaussianHeight (∑ i ∈ S,x i)).size ≤ w)
    (is : List I) (hn : is.Nodup) :
    (sum x is).value=(∑ i ∈ is.toFinset,x i) ∧
    (sum x is).cells ≤ (sum x is).work ∧
    (sum x is).work ≤ sumWorkCap is.length w := by
  induction is with
  | nil => simp [sum,sumWorkCap]
  | cons i is ih =>
    have hi := List.nodup_cons.mp hn
    have ht := ih hi.2
    have xw : (compactGaussianHeight (x i)).size ≤ w := by simpa using hs {i}
    have tw : (compactGaussianHeight (sum x is).value).size ≤ w := by
      rw [ht.1]
      exact hs is.toFinset
    have ha := add_bound (x i) (sum x is).value w xw tw
    have hv : (sum x (i::is)).value=(∑ j ∈ (i::is).toFinset,x j) := by
      change (add (x i) (sum x is).value).value=_
      rw [add_value,ht.1]
      simp [List.toFinset_cons,Finset.sum_insert,hi.1]
    refine ⟨hv,?_,?_⟩
    · dsimp only [sum]
      exact (Nat.add_le_add ht.2.1 ha.1).trans (Nat.le_add_right _ _)
    · change (sum x is).work+(add (x i) (sum x is).value).work+3 ≤ _
      dsimp only [SourceBound] at ha
      dsimp only [sumWorkCap] at ht ⊢
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

end QuantumAlgorithmResearch.MultivarNorm.GaussianStructural
