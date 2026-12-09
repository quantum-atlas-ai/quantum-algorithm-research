import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BinaryArithmeticModel
/-! Finite-control binary comparison programs. programs contain only the existing
single-bit push/pop/halt instructions. Arithmetic below appears exclusively in
decoders, specification fuel, and space bounds. Both programs consume both
inputs. No uncharged preservation or integer-to-binary conversion is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Mathematical LSB-first decoder; empty and high zero padding are allowed. -/
def binaryLSBValue : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binaryLSBValue bs

/-- Structural representation interface for the existing G46 PosNum data.
This definition is not a claim that constructing an input tape costs zero. -/
def posNumLSBBits : PosNum → List Bool
  | .one => [true]
  | .bit0 n => false :: posNumLSBBits n
  | .bit1 n => true :: posNumLSBBits n

/-- States 0/4/8 remember equal/less/greater for the low bits already read.
Each round pops X, then Y; absent bits are zero. A more significant unequal
pair overrides that memory. States 1/5/9 distinguish an absent X bit from
an actual zero, so only two simultaneous empty reads terminate the scan. -/
def binaryUnsignedLeProgram : Fin 15 → BitStackInstruction 15 3 :=
  ![.pop 0 1 2 3,
    .pop 1 12 0 4, .pop 1 0 0 4, .pop 1 8 8 0,
    .pop 0 5 6 7,
    .pop 1 12 4 4, .pop 1 4 4 4, .pop 1 8 8 4,
    .pop 0 9 10 11,
    .pop 1 13 8 4, .pop 1 8 8 4, .pop 1 8 8 8,
    .push 2 true 14, .push 2 false 14, .halt]

def binaryUnsignedLeInput (xs ys : List Bool) : BitStackConfig 15 3 :=
  ⟨0, ![xs, ys, []]⟩

def binaryUnsignedLeOutput (xs ys : List Bool) : BitStackConfig 15 3 :=
  ⟨14, ![[], [], [decide (binaryLSBValue xs ≤ binaryLSBValue ys)]]⟩

/-- Mathematical signed decoder, including negative zero. -/
def binarySignedValue (negative : Bool) (bits : List Bool) : ℤ :=
  if negative then -(binaryLSBValue bits : ℤ) else (binaryLSBValue bits : ℤ)

/-- Same unsigned kernel twice: normal orientation in 0--11, reversed
orientation in 12--23. States 24/25 emit the Boolean and 26 halts.
States 27--29 read the two physical sign bits.
For -x <= +y, states 32/33 drain both magnitudes and return true.
For +x <= -y, states 30/31 test that BOTH magnitudes are zero, with 34/35
draining after finding a one. Thus arbitrary padding and negative zero require
no well-formedness promise. All branches consume both sign-tagged tapes. -/
def binarySignedLeProgram : Fin 36 → BitStackInstruction 36 3 :=
  ![.pop 0 1 2 3,
    .pop 1 24 0 4, .pop 1 0 0 4, .pop 1 8 8 0,
    .pop 0 5 6 7,
    .pop 1 24 4 4, .pop 1 4 4 4, .pop 1 8 8 4,
    .pop 0 9 10 11,
    .pop 1 25 8 4, .pop 1 8 8 4, .pop 1 8 8 8,
    .pop 1 13 14 15,
    .pop 0 24 12 16, .pop 0 12 12 16, .pop 0 20 20 12,
    .pop 1 17 18 19,
    .pop 0 24 16 16, .pop 0 16 16 16, .pop 0 20 20 16,
    .pop 1 21 22 23,
    .pop 0 25 20 16, .pop 0 20 20 16, .pop 0 20 20 20,
    .push 2 true 26, .push 2 false 26, .halt,
    .pop 0 28 28 29,
    .pop 1 0 0 30,
    .pop 1 32 32 12,
    .pop 0 31 30 34,
    .pop 1 24 31 35,
    .pop 0 33 32 32,
    .pop 1 24 33 33,
    .pop 0 35 34 34,
    .pop 1 25 35 35]

def binarySignedLeInput (nx ny : Bool) (xs ys : List Bool) : BitStackConfig 36 3 :=
  ⟨27, ![nx :: xs, ny :: ys, []]⟩

def binarySignedLeOutput (nx ny : Bool) (xs ys : List Bool) : BitStackConfig 36 3 :=
  ⟨26, ![[], [], [decide (binarySignedValue nx xs ≤ binarySignedValue ny ys)]]⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
