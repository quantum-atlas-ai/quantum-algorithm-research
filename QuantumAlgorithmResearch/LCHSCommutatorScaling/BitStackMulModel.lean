import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
/-! Fixed finite-control multiplication with actual paid copy/add continuations.
The table below is literal lowering of existing copy/add blocks; it introduces
no machine syntax. The table has the following paid exits: every reused halt is replaced by a pop on the empty port 7.

Ports: 0 multiplier (consumed), 1 original multiplicand (restored),
2 shifted multiplicand, 3 addend/final output, 4/5 alternating accumulators,
6 copy/add scratch, 7 empty connector. Every scratch starts and ends empty.

State ranges:
  0..8 init copy 1->2, scratch6, exit to9;
  9 loopA: pop0 -> empty67 / zero10 / one11;
  10 shiftA: push2 false ->9;
  11..19 copy 2->3, scratch6, exit20;
  20..37 add [4,3,6,5], exit38;
  38 shiftB: push2 false ->39;
  39 loopB: pop0 -> empty77 / zero38 / one40;
  40..48 copy 2->3, scratch6, exit49;
  49..66 add [5,3,6,4], exit10;
  67..75 copy 4->3, scratch6, exit76;
  76 drain4 then87;
  77..85 copy 5->3, scratch6, exit86;
  86 drain5 then87; 87 drain2 then88; 88 halt.
The original Y is temporarily popped and restored by the first copy; only
its final preservation is specified, not impossible prefix preservation.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def binaryStackMulProgram : Fin 89 → BitStackInstruction 89 8 :=
  ![.pop 1 3 1 2,
    .push 6 false 0,
    .push 6 true 0,
    .pop 6 8 4 5,
    .push 1 false 6,
    .push 1 true 7,
    .push 2 false 3,
    .push 2 true 3,
    .pop 7 9 9 9,
    .pop 0 67 10 11,
    .push 2 false 9,
    .pop 2 14 12 13,
    .push 6 false 11,
    .push 6 true 11,
    .pop 6 19 15 16,
    .push 2 false 17,
    .push 2 true 18,
    .push 3 false 14,
    .push 3 true 14,
    .pop 7 20 20 20,
    .pop 4 21 22 23,
    .pop 3 33 28 29,
    .pop 3 28 28 29,
    .pop 3 29 29 30,
    .pop 4 25 26 27,
    .pop 3 32 29 30,
    .pop 3 29 29 30,
    .pop 3 30 30 31,
    .push 6 false 20,
    .push 6 true 20,
    .push 6 false 24,
    .push 6 true 24,
    .push 6 true 33,
    .pop 6 37 33 36,
    .pop 6 37 35 36,
    .push 5 false 34,
    .push 5 true 34,
    .pop 7 38 38 38,
    .push 2 false 39,
    .pop 0 77 38 40,
    .pop 2 43 41 42,
    .push 6 false 40,
    .push 6 true 40,
    .pop 6 48 44 45,
    .push 2 false 46,
    .push 2 true 47,
    .push 3 false 43,
    .push 3 true 43,
    .pop 7 49 49 49,
    .pop 5 50 51 52,
    .pop 3 62 57 58,
    .pop 3 57 57 58,
    .pop 3 58 58 59,
    .pop 5 54 55 56,
    .pop 3 61 58 59,
    .pop 3 58 58 59,
    .pop 3 59 59 60,
    .push 6 false 49,
    .push 6 true 49,
    .push 6 false 53,
    .push 6 true 53,
    .push 6 true 62,
    .pop 6 66 62 65,
    .pop 6 66 64 65,
    .push 4 false 63,
    .push 4 true 63,
    .pop 7 10 10 10,
    .pop 4 70 68 69,
    .push 6 false 67,
    .push 6 true 67,
    .pop 6 75 71 72,
    .push 4 false 73,
    .push 4 true 74,
    .push 3 false 70,
    .push 3 true 70,
    .pop 7 76 76 76,
    .pop 4 87 76 76,
    .pop 5 80 78 79,
    .push 6 false 77,
    .push 6 true 77,
    .pop 6 85 81 82,
    .push 5 false 83,
    .push 5 true 84,
    .push 3 false 80,
    .push 3 true 80,
    .pop 7 86 86 86,
    .pop 5 87 86 86,
    .pop 2 88 87 87,
    .halt]

def binaryStackMulInput (xs ys : List Bool) : BitStackConfig 89 8 :=
  ⟨0, ![xs,ys,[],[],[],[],[],[]]⟩

def binaryStackMulOutput (xs ys : List Bool) : BitStackConfig 89 8 :=
  ⟨88, ![[],ys,[],(binaryLSBValue xs * binaryLSBValue ys).bits,[],[],[],[]]⟩

/-- Specification only: this budget counts actual existing bit transitions.
The operation on decoded naturals appears only in the output and semantic
contract. No recursive call, multiplication, shift, copy, or trim oracle is
present in binaryStackMulProgram. -/
def BinaryStackMultiplicationContract : Prop :=
  ∀ xs ys : List Bool,
    let a := binaryLSBValue xs
    let b := binaryLSBValue ys
    let budget := 64 * (xs.length + ys.length + 1)^2
    let run := bitStackRun binaryStackMulProgram budget (binaryStackMulInput xs ys)
    run = binaryStackMulOutput xs ys ∧
    binaryLSBValue (run.tapes 3) = a*b ∧
    (run.tapes 3).length = (a*b).size ∧
    (binaryLSBValue (run.tapes 3) : ℤ) =
      (rawScheduleCall .mul (a : ℤ) (b : ℤ)).value ∧
    binaryStackMulProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryStackMulProgram (budget+extra) (binaryStackMulInput xs ys) =
        binaryStackMulOutput xs ys) ∧
    (∀ k : ℕ,
      (bitStackRun binaryStackMulProgram k (binaryStackMulInput xs ys)).tapes 7 = []) ∧
    (∀ k : ℕ, k ≤ budget →
      bitStackStoredBits (bitStackRun binaryStackMulProgram k
        (binaryStackMulInput xs ys)) ≤ xs.length+ys.length+budget)


end QuantumAlgorithmResearch.LCHSCommutatorScaling
