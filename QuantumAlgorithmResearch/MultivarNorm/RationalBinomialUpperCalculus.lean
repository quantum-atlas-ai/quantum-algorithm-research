module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperData
public import Mathlib.Tactic.FunProp
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Compositional certificates for linear value width and quartic source work

Every constant is uniform over inputs. Composition checks the intermediate value's
width before applying the next actual run; finiteness alone is not an assumption.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[fun_prop] def LinearSize {α β : Type} [Width α] [Width β] (f : α → β) : Prop :=
  ∃ C : ℕ, ∀ x, width (f x) ≤ C*(width x+1)

variable {α β γ : Type} [Width α] [Width β] [Width γ]

@[fun_prop] theorem linear_id : LinearSize (fun x : α => x) := ⟨1,by intro x; simp⟩
@[fun_prop] theorem linear_const (v : β) : LinearSize (fun _ : α => v) := by
  refine ⟨width v,?_⟩; intro x; nlinarith

@[fun_prop] theorem linear_comp {f : β → γ} {g : α → β}
    (hf : LinearSize f) (hg : LinearSize g) : LinearSize (fun x => f (g x)) := by
  obtain ⟨C,hC⟩ := hf; obtain ⟨D,hD⟩ := hg
  refine ⟨C*(D+1),?_⟩; intro x
  calc width (f (g x)) ≤ C*(width (g x)+1) := hC _
       _ ≤ C*((D+1)*(width x+1)) := Nat.mul_le_mul_left _ (by nlinarith [hD x])
       _ = C*(D+1)*(width x+1) := by ring

@[fun_prop] theorem linear_pair {f : α → β} {g : α → γ}
    (hf : LinearSize f) (hg : LinearSize g) : LinearSize (fun x => (f x,g x)) := by
  obtain ⟨C,hC⟩ := hf; obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩; intro x
  change width (f x)+width (g x) ≤ _
  nlinarith [hC x,hD x]

@[fun_prop] theorem linear_fst : LinearSize (fun p : α × β => p.1) := by
  refine ⟨1,?_⟩; intro p; change width p.1 ≤ 1*(width p.1+width p.2+1); omega
@[fun_prop] theorem linear_snd : LinearSize (fun p : α × β => p.2) := by
  refine ⟨1,?_⟩; intro p; change width p.2 ≤ 1*(width p.1+width p.2+1); omega

/-- A certificate of the actual returned value, cumulative Bool cells, and source work. -/
structure SourceBudget (f : α → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β) : Prop where
  output : LinearSize (fun x => (f x).value)
  cells : ∀ x, (f x).cells ≤ (f x).work
  work : ∃ C : ℕ, ∀ x, (f x).work ≤ C*(width x+1)^4

private theorem linear_le_fourth (n : ℕ) : n+1 ≤ (n+1)^4 := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n+1) (by decide : 1 ≤ 4)

 theorem budget_comp {f : β → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run γ} {g : α → β}
    (hf : SourceBudget f) (hg : LinearSize g) : SourceBudget (fun x => f (g x)) := by
  obtain ⟨D,hD⟩ := hg
  obtain ⟨C,hC⟩ := hf.work
  refine ⟨linear_comp (f := fun y => (f y).value) (g := g) hf.output ⟨D,hD⟩,
    fun x => hf.cells (g x),C*(D+1)^4,?_⟩
  intro x
  calc (f (g x)).work ≤ C*(width (g x)+1)^4 := hC _
       _ ≤ C*((D+1)*(width x+1))^4 := by gcongr; nlinarith [hD x]
       _ = C*(D+1)^4*(width x+1)^4 := by ring

 theorem budget_chain {f : α → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β} {g : α → β → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run γ}
    (hf : SourceBudget f) (hg : SourceBudget (fun p : α × β => g p.1 p.2)) :
    SourceBudget (fun x => chain (f x) (g x)) := by
  obtain ⟨D,hD⟩ := hf.output
  obtain ⟨C,hC⟩ := hf.work
  obtain ⟨E,hE⟩ := hg.work
  refine ⟨linear_comp (f := fun p : α × β => (g p.1 p.2).value)
    (g := fun x => (x,(f x).value)) hg.output
    (linear_pair (f := fun x : α => x) (g := fun x => (f x).value) linear_id ⟨D,hD⟩),
    ?_,C+E*(D+1)^4+1,?_⟩
  · intro x; have a := hf.cells x; have b := hg.cells (x,(f x).value)
    dsimp only at b
    dsimp only [chain]; omega
  · intro x
    have hw : width (x,(f x).value)+1 ≤ (D+1)*(width x+1) := by
      change width x+width (f x).value+1 ≤ _; nlinarith [hD x]
    have hb : (g x (f x).value).work ≤ E*(D+1)^4*(width x+1)^4 := by
      calc (g x (f x).value).work ≤ E*(width (x,(f x).value)+1)^4 := hE (x,(f x).value)
           _ ≤ E*((D+1)*(width x+1))^4 := by gcongr
           _ = E*(D+1)^4*(width x+1)^4 := by ring
    have hp : 1 ≤ (width x+1)^4 := Nat.one_le_pow _ _ (by omega)
    dsimp only [chain]; nlinarith [hC x]

 theorem budget_emit {f : α → β} (hf : LinearSize f) : SourceBudget (fun x => emit (f x)) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨⟨C,hC⟩,by intro x; simp [emit],C+1,?_⟩
  intro x; have hp := linear_le_fourth (width x)
  have hc := Nat.mul_le_mul_left C hp
  dsimp only [emit]; nlinarith [hC x]

 theorem budget_inspect {f : β → γ} {g : α → β} (hf : LinearSize f) (hg : LinearSize g) :
    SourceBudget (fun x => inspect f (g x)) := by
  apply budget_comp (g := g) ?_ hg
  obtain ⟨C,hC⟩ := hf
  refine ⟨⟨C,hC⟩,by intro x; simp [inspect],C+2,?_⟩
  intro x; have hp := linear_le_fourth (width x)
  have hc := Nat.mul_le_mul_left C hp
  dsimp only [inspect]; nlinarith [hC x]

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
