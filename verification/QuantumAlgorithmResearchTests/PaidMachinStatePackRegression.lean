import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStatePack
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinStatePack.program
      ⟨some .start, none, PaidMachinStatePack.state
        (natBits power ++ natBits odd).reverse [negative] (RedundantGridTable.encode acc).reverse [] []⟩
      ⟨none, none, PaidMachinStatePack.finalState power odd negative acc⟩
      (PaidMachinStatePack.budget power odd negative acc) :=
  PaidMachinStatePack.source_exec power odd negative acc

example (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidMachinStatePack.finalState power odd negative acc PaidMachinStatePack.outputSlot =
      (framed ((natBits power ++ natBits odd) ++ [negative]) ++ RedundantGridTable.encode acc).reverse :=
  PaidMachinStatePack.output power odd negative acc

-- The polynomial is in the lengths of the three actual initial banks; no
-- header, binary length counter or already-packed input is supplied.
example (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidMachinStatePack.budget power odd negative acc ≤ 11000 *
      (1 + ((PaidMachinStatePack.initial power odd negative acc PaidMachinStatePack.countersSlot).length +
        (PaidMachinStatePack.initial power odd negative acc PaidMachinStatePack.signSlot).length +
        (PaidMachinStatePack.initial power odd negative acc PaidMachinStatePack.accumulatorSlot).length)) ^ 3 := by
  simpa only [PaidMachinStatePack.initial, PaidMachinStatePack.state,
    PaidMachinStatePack.countersSlot, PaidMachinStatePack.signSlot, PaidMachinStatePack.accumulatorSlot,
    List.length_reverse, List.length_singleton, PaidMachinStatePack.budgetCoefficient,
    PaidMachinStatePack.dataLength] using PaidMachinStatePack.budget_bound power odd negative acc

-- The sign already supplied by the frontend is retained unchanged.
example : PaidMachinStatePack.finalState 5 3 true (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)
    PaidMachinStatePack.countersSlot = true :: (natBits 5 ++ natBits 3).reverse := rfl
example : PaidMachinStatePack.finalState 5 3 false (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)
    PaidMachinStatePack.countersSlot = false :: (natBits 5 ++ natBits 3).reverse := rfl

example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidMachinStatePack.program 1
    ⟨some .start, none, PaidMachinStatePack.initial 5 3 true (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)⟩ = 31 := rfl
example : PaidMachinStatePack.dataLength 5 3 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) = 19 := rfl
example : (PaidMachinStatePack.packed 5 3 true (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)).length = 28 := rfl
