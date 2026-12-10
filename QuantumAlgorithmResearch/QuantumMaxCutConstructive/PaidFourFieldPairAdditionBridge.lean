import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Consumer bridge from the two physical Pair inputs to the paid adders.

This bridge executes each paid Pair addition on the exact tape emitted by the
four-field routing contract.  It is intentionally a two-stage consumer; the
single finite-program orchestration and the raw front-end parser remain open.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionBridge
open PaidFourFieldPairRouting PaidPairAdditionCore

def leftInput (a b c d : ℕ) : Bits := (PaidFourFieldPairRouting.output a b c d).1
def rightInput (a b c d : ℕ) : Bits := (PaidFourFieldPairRouting.output a b c d).2

theorem left_execution (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      (TM2.init PaidPairAdditionCore.Slot.raw (leftInput a b c d))
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] []
          (natBits (a + c)).reverse⟩
      (10000 * (1 + (leftInput a b c d).length) ^ 2 + 1) := by
  simpa [leftInput, PaidFourFieldPairRouting.output, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (PaidPairAdditionCore.source_exec a c)

theorem right_execution (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      (TM2.init PaidPairAdditionCore.Slot.raw (rightInput a b c d))
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] []
          (natBits (b + d)).reverse⟩
      (10000 * (1 + (rightInput a b c d).length) ^ 2 + 1) := by
  simpa [rightInput, PaidFourFieldPairRouting.output, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (PaidPairAdditionCore.source_exec b d)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionBridge
