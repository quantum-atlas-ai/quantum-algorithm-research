module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailLedgerBounds
/-! # Actual fixed scalar-ledger additions and their source observations

The returned values feed the caller's ledger fields. The observation counter's
own arithmetic is outside this selected source-event category.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.FixedLedger
open CompactTailObserved

structure Observed (α : Type) where
  value : α
  adds : ℕ

def add (a b : ℕ) : Observed ℕ := ⟨a+b,1⟩

def merge3 (a b c : ℕ) : Observed ℕ :=
  let ab := add a b
  let abc := add ab.value c
  ⟨abc.value,ab.adds+abc.adds⟩

def merge4 (a b c d : ℕ) : Observed ℕ :=
  let abc := merge3 a b c
  let abcd := add abc.value d
  ⟨abcd.value,abc.adds+abcd.adds⟩

theorem merge3_spec (a b c : ℕ) : merge3 a b c = ⟨a+b+c,2⟩ := rfl

theorem merge4_spec (a b c d : ℕ) : merge4 a b c d = ⟨a+b+c+d,3⟩ := rfl

/-- Bounds on the two inputs and actual returned value of one observed add. -/
def AddBound (C a b : ℕ) : Prop :=
  LedgerWordBound C a ∧ LedgerWordBound C b ∧ LedgerWordBound C (add a b).value

/-- Follow the actual left-associated dataflow, including both call inputs. -/
def Merge3Bound (C a b c : ℕ) : Prop :=
  AddBound C a b ∧ AddBound C (add a b).value c

def Merge4Bound (C a b c d : ℕ) : Prop :=
  Merge3Bound C a b c ∧ AddBound C (merge3 a b c).value d

theorem merge3_bound_iff (C a b c : ℕ) :
    Merge3Bound C a b c ↔ CompactTailObserved.Merge3Bound C a b c := by
  simp only [Merge3Bound,AddBound,CompactTailObserved.Merge3Bound,add]
  tauto

theorem merge4_bound_iff (C a b c d : ℕ) :
    Merge4Bound C a b c d ↔ CompactTailObserved.Merge4Bound C a b c d := by
  simp only [Merge4Bound,merge3_bound_iff,AddBound,
    CompactTailObserved.Merge3Bound,CompactTailObserved.Merge4Bound,merge3_spec,add]
  tauto

theorem merge3_bound_of_total {C a b c : ℕ} (h : a+b+c ≤ C) :
    Merge3Bound C a b c :=
  (merge3_bound_iff C a b c).mpr (merge3Bound_of_total h)

theorem merge4_bound_of_total {C a b c d : ℕ} (h : a+b+c+d ≤ C) :
    Merge4Bound C a b c d :=
  (merge4_bound_iff C a b c d).mpr (merge4Bound_of_total h)

end QuantumAlgorithmResearch.MultivarNorm.FixedLedger
