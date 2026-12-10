import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateFrontend
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Original sole input, real copy, and the four physical outputs. Every other
-- stack is explicitly empty; the original sign remains with the term source.
example (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinStateFrontend.program
      (TM2.init .raw
        (framed ((natBits power ++ natBits odd) ++ [negative]) ++ RedundantGridTable.encode acc).reverse)
      ⟨none, default,
        Function.update (Function.update (Function.update (Function.update (fun _ => [])
          .term ((natBits power ++ natBits odd) ++ [negative]).reverse)
          .counters (natBits power ++ natBits odd).reverse)
          .accumulator (RedundantGridTable.encode acc).reverse) .sign [!negative]⟩
      (PaidMachinStateFrontend.budget power odd negative acc) := by
  simpa only [PaidMachinStateFrontend.initial, PaidMachinStateFrontend.input,
    PaidMachinTerm.input, PaidMachinStateFrontend.finalState_eq_updates] using
    PaidMachinStateFrontend.source_exec power odd negative acc

example (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidMachinStateFrontend.budget power odd negative acc ≤
      10000 * (1 + (framed ((natBits power ++ natBits odd) ++ [negative]) ++
        RedundantGridTable.encode acc).length) ^ 3 :=
  PaidMachinStateFrontend.budget_bound power odd negative acc

example : Fintype PaidMachinStateFrontend.Slot := inferInstance
example : Fintype PaidMachinStateFrontend.Label := inferInstance
example : Fintype PaidMachinStateFrontend.Local := inferInstance

-- The real sign transition preserves the original nonpalindromic block,
-- removes only the copied sign, and pushes its complement separately.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinStateFrontend.program 1
      ⟨some .sign, default,
        PaidMachinStateFrontend.state [] [true, false]
          [false, false, true, true] [] [false, false, true, true] [] []⟩).map
      (fun c => (c.stk .term, c.stk .counters, c.stk .sign, c.stk (.work .reader), c.var)) =
      some ([false, false, true, true], [false, true, true], [true], [true, false], default) := rfl

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinStateFrontend.program 1
      ⟨some .sign, default,
        PaidMachinStateFrontend.state [] [] [true, false, true] [] [true, false, true] [] []⟩).map
      (fun c => (c.stk .term, c.stk .counters, c.stk .sign, c.var)) =
      some ([true, false, true], [false, true], [false], default) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidMachinStateFrontend.program 1
      ⟨some .sign, default,
        PaidMachinStateFrontend.state [] [] [false, false, true, true] []
          [false, false, true, true] [] []⟩ = 13 := rfl
