import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPhase
set_option backward.isDefEq.respectTransparency false
/-! Independent complete G64 expectation and real evaluated floor boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSBitStackDyadic
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G64: paid signed dyadic floor with canonical output and all-integer semantics. -/
def G64 : Prop :=
  (∀ (neg : Bool) (xs clock : List Bool),
    let z := binarySignedValue neg xs / (2 : ℤ)^clock.length
    let fuel := binarySignedDyadicBudget xs clock
    let input := binarySignedDyadicInput neg xs clock
    let run := bitStackRun binarySignedDyadicProgram fuel input
    run = binarySignedDyadicOutput z ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1 + z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z < 0) ∧
    (∀ i : Fin 5, i ≠ 3 → run.tapes i = []) ∧
    binarySignedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedDyadicProgram (fuel + extra) input =
        binarySignedDyadicOutput z) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedDyadicProgram k input) ≤
        xs.length + clock.length + 1 + fuel)) ∧
  (∀ (x : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let run := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget xs clock)
      (binarySignedDyadicInput (decide (x < 0)) xs clock)
    run = binarySignedDyadicOutput (x / (2 : ℤ)^clock.length) ∧
    binarySignedTapeValue (run.tapes 3) = x / (2 : ℤ)^clock.length)

example : G64 := binary_stack_signed_dyadic_execution

/-- Negative nondivisible input rounds down: -3/2 = -2. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [true,true] [false])
    out.pc = 25 ∧ out.tapes 3 = [true,false,true] ∧
      (∀ i : Fin 5, i ≠ 3 → out.tapes i = []) := by decide

/-- Divisible negative input does not receive a spurious correction. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [false,false,true] [true])
    out.pc = 25 ∧ out.tapes 3 = [true,false,true] := by decide

/-- Rounding carry propagates across all remaining ones. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [true,true,true] [false])
    out.pc = 25 ∧ out.tapes 3 = [true,false,false,true] := by decide

/-- Overlong shift still yields floor(-1/16) = -1 and consumes the clock. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [true] [true,false,true,false])
    out.pc = 25 ∧ out.tapes 3 = [true,true] ∧ out.tapes 1 = [] := by decide

/-- Empty clock is the no-division path, even for padded negative input. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [false,true,true,false,false] [])
    out.pc = 25 ∧ out.tapes 3 = [true,false,true,true] := by decide

/-- Padded negative zero is physically canonicalized. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [false,false,false] [true,false])
    out.pc = 25 ∧ out.tapes 3 = [false] ∧
      (∀ i : Fin 5, i ≠ 3 → out.tapes i = []) := by decide

example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [] [])
    out.pc = 25 ∧ out.tapes 3 = [false] := by decide

/-- Clock digits are not interpreted as a binary exponent. -/
example :
    let out := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput false [true,true,true] [false,true])
    out.pc = 25 ∧ out.tapes 3 = [false,true] := by decide

/-- Both actual quotient runs reproduce a square with a negative real numerator. -/
example :
    let reRun := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput true [true,true] [true])
    let imRun := bitStackRun binarySignedDyadicProgram 80
      (binarySignedDyadicInput false [false,false,true] [true])
    (binarySignedTapeValue (reRun.tapes 3), binarySignedTapeValue (imRun.tapes 3)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare 2 (1,2) := by decide

/-- No supplied denominator or exact-divisibility promise is added by the consumer. -/
example (z : ℤ × ℤ) (clock : List Bool) :
    let a := z.1*z.1-z.2*z.2
    let b := z.1*z.2+z.1*z.2
    let reRun := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget a.natAbs.bits clock)
      (binarySignedDyadicInput (decide (a < 0)) a.natAbs.bits clock)
    let imRun := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget b.natAbs.bits clock)
      (binarySignedDyadicInput (decide (b < 0)) b.natAbs.bits clock)
    (binarySignedTapeValue (reRun.tapes 3), binarySignedTapeValue (imRun.tapes 3)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare (2^clock.length) z :=
  (integer_dyadic_square_actual_floor_calls z clock).2.2

open QuantumAlgorithmResearch.DenseHistory in
/-- The complete two-call budget is linear in the actual selected precision. -/
example (θ : ℚ) (r n : ℕ) (hn : n ≤ phaseScale θ) (clock : List Bool)
    (hclock : clock.length = phasePrecision θ r) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binarySignedDyadicBudget (z.1*z.1-z.2*z.2).natAbs.bits clock +
      binarySignedDyadicBudget (z.1*z.2+z.1*z.2).natAbs.bits clock ≤ 48*p+112 :=
  integer_phase_square_floor_call_budget θ r n hn clock hclock

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_signed_dyadic_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_dyadic_square_actual_floor_calls
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_square_floor_call_budget
end Qatlib.Tests.LCHSBitStackDyadic
