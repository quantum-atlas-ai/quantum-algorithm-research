module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceArithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # A charged scalar dot-product fold

Each list position executes one Gaussian product and one Gaussian addition.
The suffix and product values passed to the adder are the actual child results.
The fixed list-control tariff is 3 per position and 1 at the empty list.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianStructural


def dot {I : Type} (x y : I → GaussianRational) :
    List I → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational
  | [] => ⟨0,1,0⟩
  | i::is =>
    let p := mul (x i) (y i)
    let tail := dot x y is
    let s := add p.value tail.value
    ⟨s.value,p.work+tail.work+s.work+3,p.cells+tail.cells+s.cells⟩

def dotWorkCap (n w : ℕ) : ℕ := n*(2*workCap w+3)+1

/-- Distinct-index traversal computes the finite sum and charges every child.
All partial-sum widths are semantic hypotheses discharged by the tail trace. -/
theorem dot_spec {I : Type} [DecidableEq I] (x y : I → GaussianRational) (w : ℕ)
    (hx : ∀ i, (compactGaussianHeight (x i)).size ≤ w)
    (hy : ∀ i, (compactGaussianHeight (y i)).size ≤ w)
    (hs : ∀ S : Finset I, (compactGaussianHeight (∑ i ∈ S,x i*y i)).size ≤ w)
    (is : List I) (hn : is.Nodup) :
    (dot x y is).value=(∑ i ∈ is.toFinset,x i*y i) ∧
    (dot x y is).cells ≤ (dot x y is).work ∧
    (dot x y is).work ≤ dotWorkCap is.length w := by
  induction is with
  | nil => simp [dot,dotWorkCap]
  | cons i is ih =>
    have hi := List.nodup_cons.mp hn
    have ht := ih hi.2
    have hp := mul_bound (x i) (y i) w (hx i) (hy i)
    have pw : (compactGaussianHeight (mul (x i) (y i)).value).size ≤ w := by
      rw [mul_value]
      simpa using hs {i}
    have tw : (compactGaussianHeight (dot x y is).value).size ≤ w := by
      rw [ht.1]
      exact hs is.toFinset
    have ha := add_bound (mul (x i) (y i)).value (dot x y is).value w pw tw
    have hv : (dot x y (i::is)).value=(∑ j ∈ (i::is).toFinset,x j*y j) := by
      change (add (mul (x i) (y i)).value (dot x y is).value).value=_
      rw [add_value,mul_value,ht.1]
      simp [List.toFinset_cons,Finset.sum_insert,hi.1]
    refine ⟨hv,?_,?_⟩
    · dsimp only [dot]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hp.1 ht.2.1) ha.1)
        (Nat.le_add_right _ _)
    · change (mul (x i) (y i)).work+(dot x y is).work+
        (add (mul (x i) (y i)).value (dot x y is).value).work+3 ≤ _
      dsimp only [SourceBound] at hp ha
      dsimp only [dotWorkCap] at ht ⊢
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

end QuantumAlgorithmResearch.MultivarNorm.GaussianStructural
