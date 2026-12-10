module

public import Mathlib.Data.Fin.Basic

/-!

# Fold a fixed address space with a sized accumulator
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- Execute the first `count` steps of a fold without narrowing or
rebuilding the step's address space. The accumulator may track its size. -/
def foldIndexedPrefix {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin n) → α i.val → α (i.val + 1)) :
    (count : ℕ) → count ≤ n → α count
  | 0, _ => initial
  | count + 1, bound =>
    step ⟨count, bound⟩ (foldIndexedPrefix initial step count (Nat.le_of_succ_le bound))

/-- Execute all steps in a fixed address space. -/
noncomputable def foldIndexed {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin n) → α i.val → α (i.val + 1)) : α n :=
  foldIndexedPrefix initial step n (Nat.le_refl n)

/-- A prefix has the same value when read through a larger address space. -/
theorem foldIndexedPrefix_castSucc {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin (n + 1)) → α i.val → α (i.val + 1))
    (count : ℕ) (bound : count ≤ n) :
    foldIndexedPrefix initial step count (Nat.le_trans bound (Nat.le_succ n)) =
      foldIndexedPrefix initial (fun i : Fin n => step i.castSucc) count bound := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [foldIndexedPrefix, ih (Nat.le_of_succ_le bound)]
    rfl

/-- The induction equation for the indexed fold. The restricted
accessor occurs only in the proof and is erased by the compiler. -/
theorem foldIndexed_succ {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin (n + 1)) → α i.val → α (i.val + 1)) :
    foldIndexed initial step =
      step (Fin.last n) (foldIndexed initial (fun i : Fin n => step i.castSucc)) := by
  unfold foldIndexed
  rw [foldIndexedPrefix]
  rw [foldIndexedPrefix_castSucc initial step n (Nat.le_refl n)]
  rfl

/-- Run the same steps in tail position with the fixed step accessor. -/
def foldIndexedForward {α : ℕ → Type} {n : ℕ}
    (step : (i : Fin n) → α i.val → α (i.val + 1))
    (i : ℕ) (bound : i ≤ n) (state : α i) : α n :=
  if more : i < n then
    foldIndexedForward step (i + 1) more (step ⟨i, more⟩ state)
  else
    Nat.le_antisymm bound (Nat.le_of_not_gt more) ▸ state
termination_by n - i
decreasing_by omega

/-- The forward loop continues from the exact state of the completed prefix. -/
theorem foldIndexedForward_at_prefix {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin n) → α i.val → α (i.val + 1)) (i : ℕ) (bound : i ≤ n) :
    foldIndexedForward step i bound (foldIndexedPrefix initial step i bound) =
      foldIndexed initial step := by
  rw [foldIndexedForward]
  split
  · rename_i more
    exact foldIndexedForward_at_prefix initial step (i + 1) more
  · rename_i done
    have hi : i = n := Nat.le_antisymm bound (Nat.le_of_not_gt done)
    subst i
    rfl
termination_by n - i
decreasing_by omega

/-- Start the forward loop at index zero. -/
def foldIndexedTR {α : ℕ → Type} {n : ℕ} (initial : α 0)
    (step : (i : Fin n) → α i.val → α (i.val + 1)) : α n :=
  foldIndexedForward step 0 (Nat.zero_le n) initial

/-- Compile the indexed fold to the tail-recursive loop. -/
@[csimp] theorem foldIndexed_eq_forward : @foldIndexed = @foldIndexedTR := by
  funext α n initial step
  exact (foldIndexedForward_at_prefix initial step 0 (Nat.zero_le n)).symm

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
