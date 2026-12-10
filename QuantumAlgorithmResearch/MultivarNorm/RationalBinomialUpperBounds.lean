module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperPrimitives
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # All upper-source budgets, obtained by checking every actual composition -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

attribute [local irreducible] chain emit inspect ratMul ratDiv ratAdd ratSub intMul intAdd intSub root floor grid nonzero

-- Each rule is a kernel-checked composition or an already proved primitive certificate.
macro "source_step" : tactic => `(tactic|
  first
    | apply budget_chain
    | (apply budget_emit; fun_prop)
    | (apply budget_inspect <;> fun_prop)
    | (apply budget_binary_apply ratMul_budget <;> fun_prop)
    | (apply budget_binary_apply ratDiv_budget <;> fun_prop)
    | (apply budget_binary_apply ratAdd_budget <;> fun_prop)
    | (apply budget_binary_apply ratSub_budget <;> fun_prop)
    | (apply budget_binary_apply intMul_budget <;> fun_prop)
    | (apply budget_binary_apply intAdd_budget <;> fun_prop)
    | (apply budget_binary_apply intSub_budget <;> fun_prop)
    | (apply budget_comp root_budget; fun_prop)
    | (apply budget_comp floor_budget; fun_prop)
    | (apply budget_comp grid_budget; fun_prop)
    | (apply budget_comp nonzero_budget; fun_prop))

macro "source_steps" : tactic => `(tactic| repeat' source_step)

 theorem budget_apply2 {Γ α β γ : Type} [Width Γ] [Width α] [Width β] [Width γ]
    {op : α → β → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run γ} (ho : SourceBudget (fun p : α × β => op p.1 p.2))
    {f : Γ → α} {g : Γ → β} (h : LinearSize (fun x => (f x,g x))) :
    SourceBudget (fun x => op (f x) (g x)) :=
  budget_comp (f := fun p : α × β => op p.1 p.2) (g := fun x => (f x,g x)) ho h

 theorem source_budget : SourceBudget source := by unfold source; source_steps
 theorem precision_budget : SourceBudget precision := by unfold precision; source_steps
 theorem upper_budget : SourceBudget (fun p : (ℚ × ℚ) × ℕ => upper p.1 p.2) := by
  unfold upper; source_steps


 theorem parameters_budget : SourceBudget
    (fun p : (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ × ℚ × ℕ =>
      parameters p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold parameters; source_steps

 theorem assembly_budget : SourceBudget
    (fun p : ℤ × ℤ × ℤ × ℤ × ℤ => assembly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold assembly; source_steps

 theorem budget_assembly_apply {Γ : Type} [Width Γ] {a b d n k : Γ → ℤ}
    (h : LinearSize (fun x => (a x,b x,d x,n x,k x))) :
    SourceBudget (fun x => assembly (a x) (b x) (d x) (n x) (k x)) :=
  budget_comp (f := fun p : ℤ × ℤ × ℤ × ℤ × ℤ =>
    assembly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g := fun x => (a x,b x,d x,n x,k x)) assembly_budget h

 theorem budget_parameters_apply {Γ : Type} [Width Γ]
    {d z : Γ → ℚ × ℚ} {a b e : Γ → ℚ} {n : Γ → ℕ}
    (h : LinearSize (fun x => (d x,z x,a x,b x,e x,n x))) :
    SourceBudget (fun x => parameters (d x) (z x) (a x) (b x) (e x) (n x)) :=
  budget_comp (f := fun p : (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ × ℚ × ℕ =>
    parameters p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (g := fun x => (d x,z x,a x,b x,e x,n x)) parameters_budget h

attribute [local irreducible] assembly

 theorem scalar_budget : SourceBudget (fun p : (ℚ × ℚ) × ℕ => scalar p.1 p.2) := by
  unfold scalar; source_steps
  apply budget_assembly_apply
  fun_prop

 theorem grades_budget : SourceBudget (fun p : ℚ × (ℚ × ℚ) => grades p.1 p.2) := by
  unfold grades; source_steps


attribute [local irreducible] source precision upper parameters scalar grades

 theorem program_budget : SourceBudget (fun p : BinomialParameterValues × ℕ => program p.1 p.2) := by
  unfold program
  repeat' first
    | source_step
    | (apply budget_apply2 scalar_budget; fun_prop)
    | (apply budget_apply2 grades_budget; fun_prop)

attribute [local irreducible] program

 theorem target_budget : SourceBudget
    (fun p : (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ => target p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold target
  repeat' first
    | source_step
    | (apply budget_comp source_budget; fun_prop)
    | (apply budget_comp precision_budget; fun_prop)
    | (apply budget_apply2 upper_budget; fun_prop)
    | (apply budget_parameters_apply; fun_prop)
    | (apply budget_apply2 program_budget; fun_prop)

/-- The single existential constant is independent of all original coefficients and precisions. -/
theorem target_input_budget : ∃ C : ℕ, ∀ (d z : ℚ × ℚ) (τ η : ℚ),
    let r := target d z τ η
    r.cells ≤ r.work ∧ r.work ≤ C*(binomialTargetInputBits d z τ η+1)^4 := by
  obtain ⟨C,hC⟩ := target_budget.work
  refine ⟨C,?_⟩
  intro d z τ η
  have hp (q : ℚ) : width q ≤ binomialRatPayload q := by
    change (max q.num.natAbs q.den).size ≤ q.num.natAbs.size+q.den.size+1
    rcases le_total q.num.natAbs q.den with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hw : width (d,z,τ,η) ≤ binomialTargetInputBits d z τ η := by
    change width d.1+width d.2+(width z.1+width z.2+(width τ+width η)) ≤ _
    unfold binomialTargetInputBits
    nlinarith [hp d.1,hp d.2,hp z.1,hp z.2,hp τ,hp η]
  exact ⟨target_budget.cells (d,z,τ,η),(hC (d,z,τ,η)).trans (by gcongr)⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
