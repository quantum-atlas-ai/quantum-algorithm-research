import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompareModel
import Mathlib.Data.Nat.Size
/-! Finite four-stack arithmetic programs, with specifications.
No theorem below is asserted proved. Inputs are arbitrary LSB-first bit lists,
including empty and high-zero padding. Both inputs are consumed. Stack 2 is
scratch, stack 3 is output; both start empty. Only the existing single-bit
pop/push/halt syntax executes. Nat arithmetic and Nat.bits occur only in specs.

Both programs share this paid canonicalizer:
13 pops scratch (MSB first), discarding false bits. The first true goes to 16.
14/15/16 reverse the remaining bits into stack 3, one pop and one push per bit.
17 halts. This produces [] for zero and otherwise a high true bit. No free
trimming, reversal, integer conversion, or whole-stack copy is present. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Carry 0/1 is held in states 0/4. States 1--3 and 5--7 remember the X
read (empty/zero/one). States 8--11 push one sum bit and choose next carry.
After two empty reads, carry 1 is physically pushed by 12 before trimming. -/
def binaryStackAddProgram : Fin 18 → BitStackInstruction 18 4 :=
  ![.pop 0 1 2 3,
    .pop 1 13 8 9,
    .pop 1 8 8 9,
    .pop 1 9 9 10,
    .pop 0 5 6 7,
    .pop 1 12 9 10,
    .pop 1 9 9 10,
    .pop 1 10 10 11,
    .push 2 false 0,
    .push 2 true 0,
    .push 2 false 4,
    .push 2 true 4,
    .push 2 true 13,
    .pop 2 17 13 16,
    .pop 2 17 15 16,
    .push 3 false 14,
    .push 3 true 14,
    .halt]

/-- Borrow 0/1 is held in states 0/4; every scanned digit uses two pops and
one literal push. Terminal borrow 1 goes to 12, which physically drains the
entire scratch stack and returns zero: this is saturating unsigned subtraction.
Thus even the underflow branch is executable and has no arithmetic oracle.
When Y <= X, borrow 1 is unreachable at termination and ordinary subtraction
is obtained. The paid canonicalizer 13--17 is identical to addition. -/
def binaryStackSubProgram : Fin 18 → BitStackInstruction 18 4 :=
  ![.pop 0 1 2 3,
    .pop 1 13 8 11,
    .pop 1 8 8 11,
    .pop 1 9 9 8,
    .pop 0 5 6 7,
    .pop 1 12 11 10,
    .pop 1 11 11 10,
    .pop 1 8 8 11,
    .push 2 false 0,
    .push 2 true 0,
    .push 2 false 4,
    .push 2 true 4,
    .pop 2 17 12 12,
    .pop 2 17 13 16,
    .pop 2 17 15 16,
    .push 3 false 14,
    .push 3 true 14,
    .halt]

def binaryStackArithmeticInput (xs ys : List Bool) : BitStackConfig 18 4 :=
  ⟨0, ![xs, ys, [], []]⟩

/-- Specification only: Nat.bits names the unique canonical LSB output. -/
def binaryStackArithmeticOutput (n : ℕ) : BitStackConfig 18 4 :=
  ⟨17, ![[], [], [], n.bits]⟩

/-- Both functional values and canonical output widths are explicit.
The integer-call equalities connect the executed bit programs with the
existing raw payload semantics; they are specification equalities, not
instructions executed by the machine. -/
def BinaryStackArithmeticContract : Prop :=
  (∀ xs ys : List Bool,
    let a := binaryLSBValue xs
    let b := binaryLSBValue ys
    let n := 5 * max xs.length ys.length + 6
    let run := bitStackRun binaryStackAddProgram n (binaryStackArithmeticInput xs ys)
    run = binaryStackArithmeticOutput (a + b) ∧
    binaryLSBValue (run.tapes 3) = a + b ∧
    (run.tapes 3).length = (a + b).size ∧
    (binaryLSBValue (run.tapes 3) : ℤ) =
      (rawScheduleCall .add (a : ℤ) (b : ℤ)).value ∧
    binaryStackAddProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryStackAddProgram (n + extra) (binaryStackArithmeticInput xs ys) =
        binaryStackArithmeticOutput (a + b)) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binaryStackAddProgram k
        (binaryStackArithmeticInput xs ys)) ≤ 6 * (xs.length + ys.length) + 6)) ∧
  (∀ xs ys : List Bool,
    let a := binaryLSBValue xs
    let b := binaryLSBValue ys
    let n := 5 * max xs.length ys.length + 3
    let run := bitStackRun binaryStackSubProgram n (binaryStackArithmeticInput xs ys)
    run = binaryStackArithmeticOutput (a - b) ∧
    binaryLSBValue (run.tapes 3) = a - b ∧
    (run.tapes 3).length = (a - b).size ∧
    (b ≤ a → (binaryLSBValue (run.tapes 3) : ℤ) =
      (rawScheduleCall .sub (a : ℤ) (b : ℤ)).value) ∧
    binaryStackSubProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryStackSubProgram (n + extra) (binaryStackArithmeticInput xs ys) =
        binaryStackArithmeticOutput (a - b)) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binaryStackSubProgram k
        (binaryStackArithmeticInput xs ys)) ≤ 6 * (xs.length + ys.length) + 3))


end QuantumAlgorithmResearch.LCHSCommutatorScaling
