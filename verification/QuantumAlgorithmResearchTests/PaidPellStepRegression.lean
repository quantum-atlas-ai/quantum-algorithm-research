import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellStep
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only input is the original pair codec. No sum or duplicate is supplied.
example (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellStep.program
    (TM2.init PaidPellStep.rawSlot (natBits a ++ natBits b).reverse)
    ⟨none, default, PaidPellStep.finalState a b⟩ (PaidPellStep.budget a b) :=
  PaidPellStep.source_exec a b

example (a b : ℕ) : PaidPellStep.finalState a b PaidPellStep.outputSlot =
    (natBits (a + 2 * b) ++ natBits (a + b)).reverse := PaidPellStep.output a b

example (a b : ℕ) :
    PaidPellStep.finalState a b (.field false) = (natBits a).reverse ∧
    PaidPellStep.finalState a b (.field true) = (natBits b).reverse :=
  ⟨PaidPellStep.field_preserved a b false, PaidPellStep.field_preserved a b true⟩

example (a b : ℕ) : PaidPellStep.budget a b ≤
    1000000 * (1 + (natBits a ++ natBits b).length) ^ 2 := PaidPellStep.budget_bound a b

-- The same raw machine precedes both runtime values, and physically erases
-- the retained a/b banks as well as all addition and copy scratch banks.
example : ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧
    ∀ a b : ℕ, Runs M (natBits a ++ natBits b)
      (natBits (a + 2 * b) ++ natBits (a + b))
      (H * (1 + (natBits a ++ natBits b).length) ^ 4)
      (H * (1 + (natBits a ++ natBits b).length) ^ 4) := PaidPellStep.raw_step

-- This is the original recurrence, without normalization or an alternate
-- representation of the pair.
example : PellRuntimeData.step (1, 1) = (3, 2) := rfl
example : PellRuntimeData.step (0, 0) = (0, 0) := rfl
example : PellRuntimeData.step (0, 1) = (2, 1) := rfl
example : PellRuntimeData.step (5, 0) = (5, 5) := rfl

example : ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧
    ∀ k : ℕ, Runs M (PellRuntimeData.encode (PellGateParameters.pair k))
      (PellRuntimeData.encode (PellGateParameters.pair (k + 1)))
      (H * (1 + (PellRuntimeData.encode (PellGateParameters.pair k)).length) ^ 4)
      (H * (1 + (PellRuntimeData.encode (PellGateParameters.pair k)).length) ^ 4) := by
  obtain ⟨q, H, M, hH, hM⟩ := PaidPellStep.raw_step
  refine ⟨q, H, M, hH, ?_⟩
  intro k
  exact hM (PellGateParameters.pair k).1 (PellGateParameters.pair k).2

-- The actual readonly copy of s preserves its bank while preparing s+b.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidPellStep.program 7
      ⟨some (.copy true true .emit), default,
        PaidPellStep.tape [] {PaidPellStep.empty with
          addOut := fun w => if w then [] else [true, false], buffer := [false]}⟩).map
      (fun c => (c.l, c.stk (.addition false .output), c.stk .buffer, c.stk .copyTemp)) =
      some (some (.transfer true 0), [true, false], [false, true, false], []) := rfl

example : Fintype PaidPellStep.Slot := inferInstance
example : Fintype PaidPellStep.Label := inferInstance
example : Fintype PaidPellStep.Local := inferInstance
