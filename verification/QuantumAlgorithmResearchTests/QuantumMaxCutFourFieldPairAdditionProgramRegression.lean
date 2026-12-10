import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting

example (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram.program
      ⟨some (.route (.emit 0 .count)), default,
        state (operands a.bits b.bits c.bits d.bits) [] [] [] []⟩
      ⟨none, default,
        state (operands [] [] [] []) [] []
          (natBits (a + c)).reverse (natBits (b + d)).reverse⟩
      (1000000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) :=
  source_exec a b c d

set_option maxRecDepth 100000 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram.program 102
      ⟨some (.route (.emit 0 .count)), default,
        state (operands (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits)
          [] [] [] []⟩).map
      (fun c => ((c.stk (Slot.route .left), c.stk (Slot.route .right)),
        c.stk (Slot.leftWork .output), c.stk (Slot.rightWork .output))) =
    some (([], []),
      (natBits (0 + 0)).reverse, (natBits (0 + 0)).reverse) := by decide +kernel

set_option maxRecDepth 100000 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram.program 271
      ⟨some (.route (.emit 0 .count)), default,
        state (operands (1 : ℕ).bits (2 : ℕ).bits (3 : ℕ).bits (4 : ℕ).bits)
          [] [] [] []⟩).map
      (fun c => ((c.stk (Slot.route .left), c.stk (Slot.route .right)),
        c.stk (Slot.leftWork .output), c.stk (Slot.rightWork .output))) =
    some (([], []),
      (natBits (1 + 3)).reverse, (natBits (2 + 4)).reverse) := by decide +kernel
