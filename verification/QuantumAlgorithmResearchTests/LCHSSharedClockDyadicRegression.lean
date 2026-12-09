import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPair
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPairPhase
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSSharedClockDyadic
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G66: one actual shared-clock program returns both dyadic quotients. -/
def G66 : Prop :=
  (∀ (nx ny : Bool) (xs ys clock : List Bool),
    let a := binarySignedValue nx xs / (2 : ℤ)^clock.length
    let b := binarySignedValue ny ys / (2 : ℤ)^clock.length
    let fuel := binaryDyadicPairBudget xs ys clock
    let input := binaryDyadicPairInput nx ny xs ys clock
    let run := bitStackRun binaryDyadicPairProgram fuel input
    run = binaryDyadicPairOutput nx ny xs ys clock a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = clock ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 11, 5 ≤ i.val → run.tapes i = []) ∧
    binaryDyadicPairProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryDyadicPairProgram (fuel+extra) input =
        binaryDyadicPairOutput nx ny xs ys clock a b) ∧
    (∀ k : ℕ, (bitStackRun binaryDyadicPairProgram k input).tapes 10 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDyadicPairProgram k input) ≤
        xs.length+ys.length+clock.length+2+fuel)) ∧
  (∀ (x y : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryDyadicPairProgram
      (binaryDyadicPairBudget xs ys clock) (binaryDyadicPairInput nx ny xs ys clock)
    run = binaryDyadicPairOutput nx ny xs ys clock
      (x / (2 : ℤ)^clock.length) (y / (2 : ℤ)^clock.length) ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (x / (2 : ℤ)^clock.length,y / (2 : ℤ)^clock.length))

example : G66 := binary_stack_shared_clock_dyadic_execution

/-- One actual run returns (-3)/2 and 4/2, retaining both sources and the common clock. -/
example :
    let out := bitStackRun binaryDyadicPairProgram 256
      (binaryDyadicPairInput true false [true,true] [false,false,true] [false])
    out.pc = 90 ∧ out.tapes 0 = [true,true,true] ∧ out.tapes 1 = [false,false,false,true] ∧
      out.tapes 2 = [false] ∧ out.tapes 3 = [true,false,true] ∧
      out.tapes 4 = [false,false,true] ∧
      (∀ i : Fin 11, 5 ≤ i.val → out.tapes i = []) := by decide

/-- The second call preserves the first result, with nonuniform clock digits and overlong shift. -/
example :
    let out := bitStackRun binaryDyadicPairProgram 256
      (binaryDyadicPairInput true true [true] [true,true] [true,false,true])
    out.pc = 90 ∧ out.tapes 2 = [true,false,true] ∧
      out.tapes 3 = [true,true] ∧ out.tapes 4 = [true,true] := by decide

/-- Two padded negative-zero sources remain padded while both outputs become canonical zero. -/
example :
    let out := bitStackRun binaryDyadicPairProgram 256
      (binaryDyadicPairInput true true [false,false] [] [false,true])
    out.pc = 90 ∧ out.tapes 0 = [true,false,false] ∧ out.tapes 1 = [true] ∧
      out.tapes 2 = [false,true] ∧ out.tapes 3 = [false] ∧ out.tapes 4 = [false] := by decide

/-- An empty clock is still shared through both real calls. -/
example :
    let out := bitStackRun binaryDyadicPairProgram 256
      (binaryDyadicPairInput false true [true,false,true] [false,true] [])
    out.pc = 90 ∧ out.tapes 2 = [] ∧ out.tapes 3 = [false,true,false,true] ∧
      out.tapes 4 = [true,false,true] := by decide

example (xs ys clock : List Bool) : binaryDyadicPairBudget xs ys clock =
    binaryPreservedDyadicBudget xs clock + binaryPreservedDyadicBudget ys clock + 2 := by
  simp only [binaryDyadicPairBudget,binaryPreservedDyadicBudget]
  omega

/-- Same actual run produces the existing rounded phase square on supplied numerators. -/
example (z : ℤ × ℤ) (clock : List Bool) :
    let a := z.1*z.1-z.2*z.2
    let b := z.1*z.2+z.1*z.2
    let run := bitStackRun binaryDyadicPairProgram
      (binaryDyadicPairBudget a.natAbs.bits b.natAbs.bits clock)
      (binaryDyadicPairInput (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits clock)
    run.tapes 2 = clock ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare (2^clock.length) z :=
  (integer_dyadic_square_shared_clock_run z clock).2

/-- The negative real numerator in the (1,2) square rounds to -2, not -1. -/
example :
    let out := bitStackRun binaryDyadicPairProgram 256
      (binaryDyadicPairInput true false [true,true] [false,false,true] [false])
    (binarySignedTapeValue (out.tapes 3),binarySignedTapeValue (out.tapes 4)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare 2 (1,2) := by decide

open QuantumAlgorithmResearch.DenseHistory in
/-- The single-machine bound includes copying and transitions, not just two arithmetic tolls. -/
example (θ : ℚ) (r n : ℕ) (hn : n ≤ phaseScale θ) (clock : List Bool)
    (hclock : clock.length = phasePrecision θ r) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryDyadicPairBudget (z.1*z.1-z.2*z.2).natAbs.bits
      (z.1*z.2+z.1*z.2).natAbs.bits clock ≤ 78*p+178 :=
  integer_phase_square_shared_clock_budget θ r n hn clock hclock

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_shared_clock_dyadic_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_dyadic_square_shared_clock_run
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_square_shared_clock_budget
end Qatlib.Tests.LCHSSharedClockDyadic
