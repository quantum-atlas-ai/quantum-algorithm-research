import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Sole original parameter word; the two precision copies are actual outputs.
example (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCayleyInput.program
      (TM2.init PaidCayleyInput.rawSlot
        (natBits q ++ natBits r ++ natBits t ++ natBits d).reverse)
      ⟨none, default,
        Function.update (Function.update (Function.update (fun _ => []) PaidCayleyInput.angleSlot
          (natBits q ++ natBits r ++ natBits t ++ natBits d).reverse)
          PaidCayleyInput.denominatorSlot (natBits d).reverse)
          PaidCayleyInput.countSlot (natBits d).reverse⟩
      (PaidCayleyInput.budget q r t d) := by
  simpa only [PaidCayleyInput.initial, PaidCayleyInput.input, PaidAngleInput.input,
    PaidCayleyInput.finalState_eq_updates, List.append_assoc] using
    PaidCayleyInput.source_exec q r t d

example (q r t d : ℕ) : PaidCayleyInput.budget q r t d ≤
    10000 * (1 + (natBits q ++ natBits r ++ natBits t ++ natBits d).length) ^ 2 := by
  simpa only [PaidCayleyInput.budgetCoefficient, PaidCayleyInput.input,
    PaidAngleInput.input, List.append_assoc] using PaidCayleyInput.budget_bound q r t d

example : Fintype PaidCayleyInput.Slot := inferInstance
example : Fintype PaidCayleyInput.Label := inferInstance
example : Fintype PaidCayleyInput.Local := inferInstance

-- Actual precision transfer preserves the independent angle and count banks.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidCayleyInput.program 3
      ⟨some (.transfer 1 0), default,
        PaidCayleyInput.copyState 1 [true, false] [true, false] [false, true, true] []⟩).map
      (fun c => (c.l, c.stk PaidCayleyInput.angleSlot, c.stk PaidCayleyInput.denominatorSlot,
        c.stk PaidCayleyInput.countSlot, c.stk .copied)) =
      some (some .done, [false, true, true], [false, true], [false, true], []) := rfl

-- Zero needs no exceptional header, and remains two separate canonical fields.
example : PaidCayleyInput.finalState 0 0 0 0 PaidCayleyInput.angleSlot = [false, false, false, false] ∧
    PaidCayleyInput.finalState 0 0 0 0 PaidCayleyInput.denominatorSlot = [false] ∧
    PaidCayleyInput.finalState 0 0 0 0 PaidCayleyInput.countSlot = [false] := ⟨rfl, rfl, rfl⟩

example : PaidCayleyInput.finalState 0 2 5 0 PaidCayleyInput.angleSlot =
    (natBits 0 ++ natBits 2 ++ natBits 5 ++ natBits 0).reverse := by
  simp only [PaidCayleyInput.finalState, PaidCayleyInput.state,
    PaidCayleyInput.input, PaidAngleInput.input, List.append_assoc]
