import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidStackCleanup
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace PaidStackCleanupRegression

example {K Λ σ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c d : TM2.Cfg (fun _ : K => Bool) Λ σ} {B : ℕ}
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M c d B) (k : K) :
    (d.stk k).length ≤ (c.stk k).length + B :=
  PaidStackCleanup.execution_length_le h k

-- A consumer of arbitrary real residuals: the execution budget is proof data,
-- while the cleanup machine has only the fixed banks in its finite control.
example {K Λ σ : Type} [DecidableEq K] {n : ℕ}
    (banks : Fin n → K) (hinj : Function.Injective banks)
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ}
    {c d : TM2.Cfg (fun _ : K => Bool) Λ σ} {B H : ℕ}
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M c d B) (hinit : ∀ i, (c.stk (banks i)).length ≤ H)
    (saved : Symbol) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidStackCleanup.program banks) ⟨some 0, saved, d.stk⟩
      ⟨none, none, PaidStackCleanup.cleared banks d.stk⟩
      (n * ((H + B) ^ 2 + 3 * (H + B) + 3) + 1) := by
  exact (PaidStackCleanup.source_exec banks hinj d.stk saved).mono
    (Nat.add_le_add_right (PaidStackCleanup.cost_bound_after_execution banks h hinit) 1)

inductive Slot where
  | first | empty | retained
  deriving DecidableEq, Fintype

def banks : Fin 2 → Slot | 0 => .first | _ => .empty
def initial : Slot → Bits
  | .first => [true, false]
  | .empty => []
  | .retained => [false, true, true]
def final : Slot → Bits
  | .first => []
  | .empty => []
  | .retained => [false, true, true]

theorem banks_inj : Function.Injective banks := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [banks]

-- Two-bit drain, empty drain and final reset: 3 + 1 + 1 dispatches.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidStackCleanup.program banks)
    ⟨some 0, some true, initial⟩ ⟨none, none, PaidStackCleanup.cleared banks initial⟩ 17 := by
  exact PaidStackCleanup.source_exec banks banks_inj initial (some true)
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidStackCleanup.program banks) 5
    ⟨some 0, some true, initial⟩ = 17 := rfl
example : PaidStackCleanup.cost banks initial = 16 := rfl

example : PaidStackCleanup.cleared banks initial = final := by
  funext k
  cases k <;> simp [PaidStackCleanup.cleared, banks, initial, final,
    Fin.exists_fin_two]

-- Zero selected banks still pay for resetting a nonempty local register.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidStackCleanup.program (K := Slot) Fin.elim0) 1
    ⟨some 0, some true, initial⟩ = some ⟨none, none, initial⟩ := rfl
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidStackCleanup.program (K := Slot) Fin.elim0) 1
    ⟨some 0, some true, initial⟩ = 1 := rfl

end PaidStackCleanupRegression
