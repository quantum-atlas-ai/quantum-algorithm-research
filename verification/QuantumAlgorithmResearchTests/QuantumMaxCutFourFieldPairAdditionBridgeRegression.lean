import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionBridge
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionBridge
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore

example (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.program
      (TM2.init QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.Slot.raw (leftInput a b c d))
      ⟨none, default,
        QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.state [] [] [] [] [] [] [] [] (natBits (a + c)).reverse⟩
      (10000 * (1 + (leftInput a b c d).length) ^ 2 + 1) := left_execution a b c d

example (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.program
      (TM2.init QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.Slot.raw (rightInput a b c d))
      ⟨none, default,
        QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore.state [] [] [] [] [] [] [] [] (natBits (b + d)).reverse⟩
      (10000 * (1 + (rightInput a b c d).length) ^ 2 + 1) := right_execution a b c d
