import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
set_option backward.isDefEq.respectTransparency false
/-! Independent complete G63 expectation and kernel-evaluated signed machine boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSBitStackSignedMultiplication
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G63: paid signed multiplication and complete integer payload consumer. -/
def G63 : Prop :=
  (∀ (nx ny : Bool) (xs ys : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let z := x*y
    let fuel := binarySignedMulBudget xs ys
    let input := binarySignedMulInput nx ny xs ys
    let run := bitStackRun binarySignedMulProgram fuel input
    run = binarySignedMulOutput z ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1 + z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z < 0) ∧
    (∀ i : Fin 9, i ≠ 3 → run.tapes i = []) ∧
    binarySignedTapeValue (run.tapes 3) =
      (rawScheduleCall .mul x y).value ∧
    binarySignedMulProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedMulProgram (fuel + extra) input =
        binarySignedMulOutput z) ∧
    (∀ k : ℕ,
      (bitStackRun binarySignedMulProgram k input).tapes 8 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedMulProgram k input) ≤
        xs.length + ys.length + 2 + fuel)) ∧
  (∀ x y : ℤ,
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let fuel := binarySignedMulBudget xs ys
    let input := binarySignedMulInput (decide (x < 0)) (decide (y < 0)) xs ys
    let run := bitStackRun binarySignedMulProgram fuel input
    run = binarySignedMulOutput (rawScheduleCall .mul x y).value ∧
    binarySignedTapeValue (run.tapes 3) = (rawScheduleCall .mul x y).value)


example : G63 := binary_stack_signed_multiplication_execution

/-- Both negative operands produce a positive canonical product; all scratch is drained. -/
example :
    let out := bitStackRun binarySignedMulProgram 256
      (binarySignedMulInput true true [true,true] [true,false,true])
    out.pc = 10 ∧ out.tapes 3 = [false,true,true,true,true] ∧
      (∀ i : Fin 9, i ≠ 3 → out.tapes i = []) := by decide

/-- The negative suffix restores a zero low bit instead of dropping it. -/
example :
    let out := bitStackRun binarySignedMulProgram 256
      (binarySignedMulInput true false [false,true] [true,true])
    out.pc = 10 ∧ out.tapes 3 = [true,false,true,true] ∧
      (∀ i : Fin 9, i ≠ 3 → out.tapes i = []) := by decide

/-- A noncanonical negative-zero input is physically normalized to positive zero. -/
example :
    let out := bitStackRun binarySignedMulProgram 128
      (binarySignedMulInput true false [false,false,false] [true])
    out.pc = 10 ∧ out.tapes 3 = [false] ∧
      (∀ i : Fin 9, i ≠ 3 → out.tapes i = []) := by decide

/-- Empty magnitudes still require and preserve a canonical output sign. -/
example :
    let out := bitStackRun binarySignedMulProgram 80
      (binarySignedMulInput false true [] [])
    out.pc = 10 ∧ out.tapes 3 = [false] ∧
      (∀ i : Fin 9, i ≠ 3 → out.tapes i = []) := by decide

/-- Every integer pair is consumed by the actual fixed program, without a sign promise. -/
example (x y : ℤ) :
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let input := binarySignedMulInput (decide (x < 0)) (decide (y < 0)) xs ys
    let out := bitStackRun binarySignedMulProgram (binarySignedMulBudget xs ys) input
    out = binarySignedMulOutput (rawScheduleCall .mul x y).value ∧
      binarySignedTapeValue (out.tapes 3) = (rawScheduleCall .mul x y).value :=
  binary_stack_signed_multiplication_execution.2 x y

/-- Output formatting does not inherit negative zero or padded high bits. -/
example : (binarySignedMulOutput 0).tapes 3 = [false] := rfl

example : (binarySignedMulOutput (-6)).tapes 3 = [true,false,true,true] := rfl

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_signed_multiplication_execution

end Qatlib.Tests.LCHSBitStackSignedMultiplication
