import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Four original natural fields, three actual output banks and an empty
-- complement. No fraction, signed value, or pi approximation is supplied.
example (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidAngleInput.program
      (TM2.init .raw (natBits q ++ natBits r ++ natBits t ++ natBits d).reverse)
      ⟨none, default,
        Function.update (Function.update (Function.update (fun _ => []) .q (natBits q).reverse)
          .index (natBits r ++ natBits t).reverse) .precision (natBits d).reverse⟩
      (PaidAngleInput.budget q r t d) := by
  simpa only [PaidAngleInput.initial, PaidAngleInput.input,
    PaidAngleInput.finalState_eq_updates, List.append_assoc] using
    PaidAngleInput.source_exec q r t d

example (q r t d : ℕ) : PaidAngleInput.budget q r t d ≤
    2000 * (1 + (natBits q ++ natBits r ++ natBits t ++ natBits d).length) ^ 2 := by
  simpa only [PaidAngleInput.budgetCoefficient, PaidAngleInput.input,
    List.append_assoc] using PaidAngleInput.budget_bound q r t d

example : Fintype PaidAngleInput.Slot := inferInstance
example : Fintype PaidAngleInput.Label := inferInstance
example : Fintype PaidAngleInput.Local := inferInstance

-- The precision suffix is actually reversed into its output; the already
-- emitted q and ordered index tapes remain untouched.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidAngleInput.program 4
      ⟨some (.transfer 0), default,
        PaidAngleInput.state [] [true, false, false] [] [false, true] [true, true, false] []⟩).map
      (fun c => (c.l, c.stk .q, c.stk .index, c.stk .precision, c.stk .reader)) =
      some (some .done, [false, true], [true, true, false], [false, false, true], []) := rfl

example : PaidAngleInput.finalState 0 0 0 0 .q = [false] ∧
    PaidAngleInput.finalState 0 0 0 0 .index = [false, false] ∧
    PaidAngleInput.finalState 0 0 0 0 .precision = [false] := ⟨rfl, rfl, rfl⟩

example : PaidAngleInput.finalState 0 2 5 0 .index = (natBits 2 ++ natBits 5).reverse := rfl
