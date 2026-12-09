import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionProducts
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-!
# The numerator Pair.add consumer after the two cross products

`PaidFractionAdditionProducts` leaves the two numerator cross products first in
the fixed four-field order

```
  (x.num*y.den).1, (x.num*y.den).2,
  (y.num*x.den).1, (y.num*x.den).2.
```

followed by the denominator product.  This file exposes the next checked
consumer boundary.  It reuses the finite four-field Pair.add shell and records
the exact numerator field tape and output.  The raw parser/single-run
composition is intentionally still represented by the explicit boundary
between the two programs.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionAddBridge
open PaidFractionAdditionProducts

def leftFirst (a b c d e f g h : ℕ) : ℕ := a * g + b * h
def leftSecond (a b c d e f g h : ℕ) : ℕ := a * h + b * g
def rightFirst (a b c d e f g h : ℕ) : ℕ := e * c + f * d
def rightSecond (a b c d e f g h : ℕ) : ℕ := e * d + f * c

def fieldInput (a b c d e f g h : ℕ) : Bits :=
  natBits (leftFirst a b c d e f g h) ++
    (natBits (leftSecond a b c d e f g h) ++
      (natBits (rightFirst a b c d e f g h) ++ natBits (rightSecond a b c d e f g h)))

def fieldOutput (a b c d e f g h : ℕ) : Bits :=
  natBits (leftFirst a b c d e f g h + rightFirst a b c d e f g h) ++
    natBits (leftSecond a b c d e f g h + rightSecond a b c d e f g h)

def denominatorOutput (a b c d e f g h : ℕ) : Bits :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output c d g h

theorem product_output_eq_numeratorInput (a b c d e f g h : ℕ) :
    PaidFractionAdditionProducts.output a b c d e f g h =
      fieldInput a b c d e f g h ++ denominatorOutput a b c d e f g h := by
  simp [PaidFractionAdditionProducts.output, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output,
    fieldInput, denominatorOutput, leftFirst, leftSecond, rightFirst,
    rightSecond, List.append_assoc]

theorem fieldOutput_eq_pair_add (a b c d e f g h : ℕ) :
    fieldOutput a b c d e f g h =
      natBits ((leftFirst a b c d e f g h) + (rightFirst a b c d e f g h)) ++
        natBits ((leftSecond a b c d e f g h) + (rightSecond a b c d e f g h)) := by
  rfl

def leftInput (a b c d e f g h : ℕ) : Bits :=
  (natBits (leftFirst a b c d e f g h) ++ natBits (rightFirst a b c d e f g h)).reverse

def rightInput (a b c d e f g h : ℕ) : Bits :=
  (natBits (leftSecond a b c d e f g h) ++ natBits (rightSecond a b c d e f g h)).reverse

/-- The first coordinate of the two cross products is consumed by the checked
    canonical Pair.add core. -/
theorem left_execution (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      (TM2.init PaidPairAdditionCore.Slot.raw (leftInput a b c d e f g h))
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] []
          (natBits (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse⟩
      (10000 * (1 + (leftInput a b c d e f g h).length) ^ 2 + 1) := by
  simpa [leftInput, leftFirst, rightFirst, PaidPairAdditionCore.state,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    (PaidPairAdditionCore.source_exec
      (leftFirst a b c d e f g h) (rightFirst a b c d e f g h))

/-- The second coordinate is consumed by the same checked Pair.add core. -/
theorem right_execution (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      (TM2.init PaidPairAdditionCore.Slot.raw (rightInput a b c d e f g h))
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] []
          (natBits (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse⟩
      (10000 * (1 + (rightInput a b c d e f g h).length) ^ 2 + 1) := by
  simpa [rightInput, leftSecond, rightSecond, PaidPairAdditionCore.state,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    (PaidPairAdditionCore.source_exec
      (leftSecond a b c d e f g h) (rightSecond a b c d e f g h))

/-- Both numerator coordinates are also consumed by the existing shared finite
    four-field Pair.add program.  This is one finite execution for the two
    additions after the four product fields have been separated. -/
theorem numerator_program_execution (a b c d e f g h : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFourFieldPairAdditionProgram.program
      ⟨some (.route (.emit 0 .count)), default,
        PaidFourFieldPairAdditionProgram.state
          (PaidFourFieldPairRouting.operands
            (leftFirst a b c d e f g h).bits
            (leftSecond a b c d e f g h).bits
            (rightFirst a b c d e f g h).bits
            (rightSecond a b c d e f g h).bits)
          [] [] [] []⟩
      ⟨none, default,
        PaidFourFieldPairAdditionProgram.state
          (PaidFourFieldPairRouting.operands [] [] [] []) [] []
          (natBits (leftFirst a b c d e f g h + rightFirst a b c d e f g h)).reverse
          (natBits (leftSecond a b c d e f g h + rightSecond a b c d e f g h)).reverse⟩
      (1000000 * (1 +
        ((leftFirst a b c d e f g h).bits ++
          (leftSecond a b c d e f g h).bits ++
          (rightFirst a b c d e f g h).bits ++
          (rightSecond a b c d e f g h).bits).length) ^ 2) := by
  simpa [leftFirst, leftSecond, rightFirst, rightSecond] using
    (PaidFourFieldPairAdditionProgram.source_exec
      (leftFirst a b c d e f g h)
      (leftSecond a b c d e f g h)
      (rightFirst a b c d e f g h)
      (rightSecond a b c d e f g h))

theorem numerator_output_spec (a b c d e f g h : ℕ) :
    fieldOutput a b c d e f g h =
      natBits (a * g + b * h + (e * c + f * d)) ++
        natBits (a * h + b * g + (e * d + f * c)) := by
  rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionAddBridge
