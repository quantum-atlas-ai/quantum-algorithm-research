import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawPhase
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompare
set_option backward.isDefEq.respectTransparency false
/-! Independent full contracts for the raw phase adapter and actual finite
single-bit comparison programs, including noncanonical signed zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Qatlib.Tests.LCHSClassicalExecution
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G56: actual raw input phase data feed the integer backend directly, with
correctness for every squaring prefix and for the final generated phase. -/
def G56 : Prop :=
  ∀ (A Ω T E Z : BinaryRationalInput),
    let r := (computedRawSchedule A Ω T E Z).value
    let θ := rationalCoefficientFrequency A.value Ω.value T.value E.value * T.value
    let s := r.phaseScale
    let p := r.phasePrecision
    0 < r.phaseArgument.den ∧
    (∀ j : ℕ,
      QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
        (rawGeneratedPhasePrefix A Ω T E Z j) =
      QuantumAlgorithmResearch.DenseHistory.dyadicPhaseSquares p
        (QuantumAlgorithmResearch.DenseHistory.rationalPhaseTaylor
          (θ / (2 : ℚ)^s) p) j) ∧
    QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
      (rawGeneratedPhasePrefix A Ω T E Z s) =
        rationalGeneratedPhase A.value Ω.value T.value E.value

/-- G57: genuine finite single-bit stack execution for unsigned and signed
comparison, including negative zero, consumed inputs, halt and prefix space.
The signed output is the actual integer testLe payload value. -/
def G57 : Prop :=
  ((∀ p : PosNum,
    binaryLSBValue (posNumLSBBits p) = (p : ℕ) ∧
    (posNumLSBBits p).length = p.natSize) ∧
  (∀ (xs ys : List Bool),
    let n := 2 * max xs.length ys.length + 3
    bitStackRun binaryUnsignedLeProgram n (binaryUnsignedLeInput xs ys) =
      binaryUnsignedLeOutput xs ys ∧
    binaryUnsignedLeProgram (binaryUnsignedLeOutput xs ys).pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryUnsignedLeProgram (n + extra) (binaryUnsignedLeInput xs ys) =
        binaryUnsignedLeOutput xs ys) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binaryUnsignedLeProgram k
        (binaryUnsignedLeInput xs ys)) ≤ 3 * (xs.length + ys.length) + 3))) ∧
  (∀ (nx ny : Bool) (xs ys : List Bool),
    let n := 2 * max xs.length ys.length + 5
    let run := bitStackRun binarySignedLeProgram n (binarySignedLeInput nx ny xs ys)
    run = binarySignedLeOutput nx ny xs ys ∧
    binarySignedLeProgram run.pc = .halt ∧
    (((run.tapes 2).headD false).toNat : ℤ) =
      (rawScheduleCall .testLe (binarySignedValue nx xs) (binarySignedValue ny ys)).value ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedLeProgram (n + extra) (binarySignedLeInput nx ny xs ys) =
        binarySignedLeOutput nx ny xs ys) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binarySignedLeProgram k
        (binarySignedLeInput nx ny xs ys)) ≤ 3 * (xs.length + ys.length) + 7))

example : G56 := raw_generated_phase_prefix_and_final
example : G57 := binary_stack_comparison_execution

-- Empty inputs compare equal and are both consumed.
example : let out := bitStackRun binaryUnsignedLeProgram 3 (binaryUnsignedLeInput [] [])
    out.pc = 14 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [true] := by decide

-- Low-endian order matters: these tapes encode 1 and 2.
example : let out := bitStackRun binaryUnsignedLeProgram 7 (binaryUnsignedLeInput [true,false] [false,true])
    out.pc = 14 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [true] := by decide

-- Positive zero and padded negative zero compare equal.
example : let out := bitStackRun binarySignedLeProgram 9 (binarySignedLeInput false true [false,false] [])
    out.pc = 26 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [true] := by decide

-- A positive nonzero value is greater than negative zero.
example : let out := bitStackRun binarySignedLeProgram 7 (binarySignedLeInput false true [true] [])
    out.pc = 26 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [false] := by decide

-- Two negative inputs reverse the unsigned comparison: -1 is not <= -2.
example : let out := bitStackRun binarySignedLeProgram 9 (binarySignedLeInput true true [true] [false,true])
    out.pc = 26 ∧ out.tapes 0 = [] ∧ out.tapes 1 = [] ∧ out.tapes 2 = [false] := by decide

end Qatlib.Tests.LCHSClassicalExecution
