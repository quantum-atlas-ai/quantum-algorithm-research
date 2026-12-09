import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only original count and original reversed word are supplied. The updated
-- count, length header and packed loop input are all actual computed outputs.
example (d : ℕ) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCayleyPhaseInput.program
      ⟨some default, default,
        Function.update (Function.update (fun _ => []) PaidCayleyPhaseInput.countSlot (natBits d).reverse)
          PaidCayleyPhaseInput.wordSlot bits.reverse⟩
      ⟨none, default,
        Function.update (Function.update (Function.update (fun _ => []) PaidCayleyPhaseInput.wordSlot bits.reverse)
          (.count PaidMachinCountPreparation.secondSlot) (natBits (d + 3)).reverse)
          PaidCayleyPhaseInput.outputSlot (natBits (d + 3) ++ (natBits bits.length ++ bits)).reverse⟩
      (PaidCayleyPhaseInput.budget d bits) := by
  simpa only [PaidCayleyPhaseInput.initial, PaidCayleyPhaseInput.finalState_eq_updates,
    PaidCayleyPhaseInput.packed, framed] using PaidCayleyPhaseInput.source_exec d bits

example {d W : ℕ} {bits : Bits} (hc : (natBits d).length ≤ W) (hw : bits.length ≤ W) :
    PaidCayleyPhaseInput.budget d bits ≤
      400000 * (1 + W) ^ 2 + 10000 * (1 + W) ^ 3 +
        20 * (3 * W + 2) ^ 2 + 100 * (4 * W + 8) ^ 2 + 1 :=
  PaidCayleyPhaseInput.budget_bound hc hw

example {d W : ℕ} {bits : Bits} (hc : (natBits d).length ≤ W) (hw : bits.length ≤ W) :
    (natBits (d + 3) ++ framed bits).length ≤ 4 * W + 7 :=
  PaidCayleyPhaseInput.output_length_bound hc hw

example (d : ℕ) (bits : Bits) :
    PaidCayleyPhaseInput.finalState d bits PaidCayleyPhaseInput.wordSlot = bits.reverse ∧
    PaidCayleyPhaseInput.finalState d bits (.count PaidMachinCountPreparation.secondSlot) =
      (natBits (d + 3)).reverse :=
  ⟨PaidCayleyPhaseInput.word_preserved d bits, PaidCayleyPhaseInput.spare_count d bits⟩

example : PaidCayleyPhaseInput.finalState 0 [] PaidCayleyPhaseInput.outputSlot =
    (natBits 3 ++ natBits 0).reverse := rfl

-- The actual forward frame is reversed before the final count/frame handoff.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidCayleyPhaseInput.program 3
      ⟨some (.transfer 0), default,
        PaidCayleyPhaseInput.state [] [true] [true] [false, true] [true, false] [] []⟩).map
      (fun c => (c.l, c.stk PaidCayleyPhaseInput.wordSlot, c.stk .frameReverse,
        c.stk (.count PaidMachinCountPreparation.secondSlot))) =
      some (some (.hand default), [false, true], [false, true], [true]) := rfl

example : Fintype PaidCayleyPhaseInput.Slot := inferInstance
example : Fintype PaidCayleyPhaseInput.Label := inferInstance
example : Fintype PaidCayleyPhaseInput.Local := inferInstance
