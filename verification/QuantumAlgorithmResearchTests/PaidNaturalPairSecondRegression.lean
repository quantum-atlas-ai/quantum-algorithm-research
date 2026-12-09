import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPairSecond
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only input tape contains both original fields; all work banks are empty.
-- The final configuration contains just the original second field.
example (a b : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalPairSecond.program
    (TM2.init PaidNaturalPairSecond.rawSlot (natBits a ++ natBits b).reverse)
    ⟨none, default, Function.update (fun _ => []) PaidNaturalPairSecond.outputSlot (natBits b).reverse⟩
    (PaidNaturalPairSecond.budget a b) := PaidNaturalPairSecond.source_exec a b

example (a b : ℕ) : PaidNaturalPairSecond.budget a b ≤
    1000 * (1 + (natBits a ++ natBits b).length) ^ 2 := PaidNaturalPairSecond.budget_bound a b

-- Fixed actual machines and coefficients precede both runtime natural fields.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b : ℕ,
    Runs M (natBits a ++ natBits b) (natBits b)
      (coef * (1 + (natBits a ++ natBits b).length) ^ 2)
      (coef * (1 + (natBits a ++ natBits b).length) ^ 2) := PaidNaturalPairSecond.raw_second_quadratic

example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b : ℕ,
    Runs M (natBits a ++ natBits b) (natBits b)
      (coef * (1 + (natBits a ++ natBits b).length) ^ 4)
      (coef * (1 + (natBits a ++ natBits b).length) ^ 4) := PaidNaturalPairSecond.raw_second

example : PaidNaturalPairSecond.input 0 0 = [false, false] := rfl
example : PaidNaturalPairSecond.finalState 0 PaidNaturalPairSecond.outputSlot = [false] := rfl
example (b : ℕ) : PaidNaturalPairSecond.finalState b PaidNaturalPairSecond.rawSlot = [] := by
  simp [PaidNaturalPairSecond.finalState, PaidNaturalPairSecond.rawSlot, PaidNaturalPairSecond.outputSlot]

-- The remaining forward reader word is physically reversed into the output.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidNaturalPairSecond.program 4
      ⟨some (.transfer 0), default,
        PaidNaturalPairSecond.state [] [true, false, false] [] [] []⟩).map
      (fun c => (c.l, c.stk PaidNaturalPairSecond.outputSlot, c.stk .reader)) =
      some (some .done, [false, false, true], []) := rfl

example : Fintype PaidNaturalPairSecond.Slot := inferInstance
example : Fintype PaidNaturalPairSecond.Label := inferInstance
example : Fintype PaidNaturalPairSecond.Local := inferInstance
