import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCanonical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompositionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmeticModel
set_option backward.isDefEq.respectTransparency false
/-! Independent complete contracts and actual instruction-table boundary consumers.
Both universal contracts are consumed from the actual proved execution theorems. -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace Qatlib.Tests.LCHSBitStackPrograms
open QuantumAlgorithmResearch.LCHSCommutatorScaling QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition

/-- G58: actual control/port embedding, paid sequential execution, and copy/comparison consumer. -/
def G58 : Prop :=
  (∀ (s t k h : ℕ) (pc : Fin s ↪ Fin t) (port : Fin k ↪ Fin h)
    (P : Fin s → BitStackInstruction s k)
    (R : Fin t → BitStackInstruction t h),
    (∀ i, R (pc i) = mapInstruction pc port (P i)) →
    ∀ (x : BitStackConfig s k) (frame : Fin h → List Bool) (steps : ℕ),
      bitStackRun R steps ⟨pc x.pc, framedTapes port x.tapes frame⟩ =
        let y := bitStackRun P steps x
        ⟨pc y.pc, framedTapes port y.tapes frame⟩) ∧
  (∀ (p q kp kq K : ℕ)
    (P : Fin p → BitStackInstruction p kp)
    (Q : Fin q → BitStackInstruction q kq)
    (portsP : Fin kp ↪ Fin K) (portsQ : Fin kq ↪ Fin K)
    (p₀ : Fin p) (q₀ : Fin q) (frame : Fin K → List Bool) (m n : ℕ),
    let left := bitStackRun P m ⟨p₀, fun i => frame (portsP i)⟩
    let middle := framedTapes portsP left.tapes frame
    let right := bitStackRun Q n ⟨q₀, fun i => middle (portsQ i)⟩
    let final : BitStackConfig (p+q) (K+1) :=
      ⟨Fin.natAdd p right.pc, Fin.snoc (framedTapes portsQ right.tapes middle) []⟩
    let program := seqProgram P Q portsP portsQ q₀
    let input := seqInput (q := q) p₀ frame
    P left.pc = .halt → Q right.pc = .halt →
    bitStackRun program (m+1+n) input = final ∧
    program final.pc = .halt ∧
    (∀ extra, bitStackRun program (m+1+n+extra) input = final) ∧
    (∀ j, (bitStackRun program j input).tapes (Fin.last K) = []) ∧
    (∀ j, j ≤ m+1+n →
      bitStackStoredBits (bitStackRun program j input) ≤ bitStackStoredBits input + j)) ∧
  (∀ xs ys : List Bool,
    let budget := 5*xs.length + 2*max xs.length ys.length + 6
    bitStackRun copyThenCompareProgram budget (copyThenCompareInput xs ys) =
      copyThenCompareOutput xs ys ∧
    copyThenCompareProgram (copyThenCompareOutput xs ys).pc = .halt ∧
    (∀ extra, bitStackRun copyThenCompareProgram (budget+extra)
      (copyThenCompareInput xs ys) = copyThenCompareOutput xs ys) ∧
    (∀ j, (bitStackRun copyThenCompareProgram j
      (copyThenCompareInput xs ys)).tapes 5 = []) ∧
    (∀ j, j ≤ budget →
      bitStackStoredBits (bitStackRun copyThenCompareProgram j
        (copyThenCompareInput xs ys)) ≤ xs.length+ys.length+budget))

/-- G59: actual canonical unsigned addition and saturating subtraction. -/
def G59 : Prop :=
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

example :
    let out := bitStackRun binaryStackAddProgram 31 (binaryStackArithmeticInput [true, true, true] [true])
    out.pc = 17 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [false, false, false, true] := by decide

example :
    let out := bitStackRun binaryStackAddProgram 16 (binaryStackArithmeticInput [false, false] [])
    out.pc = 17 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [] := by decide

example :
    let out := bitStackRun binaryStackSubProgram 18 (binaryStackArithmeticInput [false, false, true] [true])
    out.pc = 17 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [true, true] := by decide

example :
    let out := bitStackRun binaryStackSubProgram 13 (binaryStackArithmeticInput [true] [false, true])
    out.pc = 17 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [] := by decide

example :
    let out := bitStackRun binaryStackSubProgram 18 (binaryStackArithmeticInput [true, false, false] [true])
    out.pc = 17 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [] := by decide

example :
    let out := bitStackRun copyThenCompareProgram 27 (copyThenCompareInput [true, false, true] [false, true])
    out.pc = 23 ∧ out.tapes 0 = [true, false, true] ∧ out.tapes 1 = [] ∧
      out.tapes 2 = [] ∧ out.tapes 3 = [] ∧ out.tapes 4 = [false] ∧ out.tapes 5 = [] := by decide

example :
    let out := bitStackRun copyThenCompareProgram 6 (copyThenCompareInput [] [])
    out.pc = 23 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [] ∧
      out.tapes 3 = [] ∧ out.tapes 4 = [true] ∧ out.tapes 5 = [] := by decide

/-- Left is already halted, yet its advertised budget has surplus steps.
The actual transfer pop runs before Q's push, and Q absorbs the remainder. -/
example :
    let P : Fin 1 → BitStackInstruction 1 0 := fun _ => .halt
    let Q : Fin 2 → BitStackInstruction 2 1 := ![.push 0 true 1, .halt]
    let eP : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
    let eQ : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
    let out := bitStackRun (seqProgram P Q eP eQ 0) 22 (seqInput (q := 2) 0 ![[]])
    out.pc = 2 ∧ out.tapes 0 = [true] ∧ out.tapes 1 = [] := by decide

example (sub : Bool) (z : List Bool) :
    bitStackRun (if sub then binaryStackSubProgram else binaryStackAddProgram)
      (2*z.length+1) (⟨13, ![[],[],z,[]]⟩ : BitStackConfig 18 4) =
      binaryStackArithmeticOutput (binaryLSBValue z.reverse) :=
  binary_stack_canonicalize sub z

example : G58 := binary_stack_composition_execution

example : G59 := binary_stack_arithmetic_execution

end Qatlib.Tests.LCHSBitStackPrograms
