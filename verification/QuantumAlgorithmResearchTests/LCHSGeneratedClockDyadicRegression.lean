import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadicPhase
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Qatlib.Tests.LCHSGeneratedClockDyadic
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G68: one program generates its clock from binary precision and divides both inputs. -/
def G68 : Prop :=
  (∀ (nx ny : Bool) (xs ys ps : List Bool),
    let p := binaryLSBValue ps
    let a := binarySignedValue nx xs / (2 : ℤ)^p
    let b := binarySignedValue ny ys / (2 : ℤ)^p
    let fuel := binaryClockedDyadicBudget xs ys ps
    let input := binaryClockedDyadicInput nx ny xs ys ps
    let run := bitStackRun binaryClockedDyadicProgram fuel input
    run = binaryClockedDyadicOutput nx ny xs ys ps a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ps ∧
    run.tapes 3 = List.replicate p true ∧ (run.tapes 3).length = p ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b) ∧
    (run.tapes 4).length = 1+a.natAbs.size ∧
    (run.tapes 5).length = 1+b.natAbs.size ∧
    (∀ i : Fin 13, 6 ≤ i.val → run.tapes i = []) ∧
    binaryClockedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryClockedDyadicProgram (fuel+extra) input =
        binaryClockedDyadicOutput nx ny xs ys ps a b) ∧
    (∀ k : ℕ, (bitStackRun binaryClockedDyadicProgram k input).tapes 12 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryClockedDyadicProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)) ∧
  (∀ (x y : ℤ) (p : ℕ),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryClockedDyadicProgram
      (binaryClockedDyadicBudget xs ys p.bits) (binaryClockedDyadicInput nx ny xs ys p.bits)
    run = binaryClockedDyadicOutput nx ny xs ys p.bits
      (x / (2 : ℤ)^p) (y / (2 : ℤ)^p) ∧
    run.tapes 3 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) =
      (x / (2 : ℤ)^p,y / (2 : ℤ)^p))


example : G68 := binary_stack_clocked_dyadic_execution

/-- Generate p=1 from binary input, then execute both signed divisions. -/
example :
    let r := bitStackRun binaryClockedDyadicProgram 512
      (binaryClockedDyadicInput true false [true,true] [false,false,true] [true])
    r.pc = 108 ∧ r.tapes 0 = [true,true,true] ∧ r.tapes 1 = [false,false,false,true] ∧
    r.tapes 2 = [true] ∧ r.tapes 3 = [true] ∧
    r.tapes 4 = [true,false,true] ∧ r.tapes 5 = [false,false,true] ∧
    (∀ i : Fin 13, 6 ≤ i.val → r.tapes i = []) := by decide

/-- Padded binary precision is preserved literally; p is its value, not length. -/
example :
    let r := bitStackRun binaryClockedDyadicProgram 512
      (binaryClockedDyadicInput true false [true] [true,true] [false,true,false])
    r.pc = 108 ∧ r.tapes 2 = [false,true,false] ∧ r.tapes 3 = [true,true] ∧
    r.tapes 4 = [true,true] ∧ r.tapes 5 = [false] := by decide

/-- No unary clock is provided; empty binary precision yields no clock bits. -/
example :
    let r := bitStackRun binaryClockedDyadicProgram 256
      (binaryClockedDyadicInput true true [] [false,false] [])
    r.pc = 108 ∧ r.tapes 0 = [true] ∧ r.tapes 1 = [true,false,false] ∧
    r.tapes 2 = [] ∧ r.tapes 3 = [] ∧ r.tapes 4 = [false] ∧ r.tapes 5 = [false] := by decide

example (nx ny : Bool) (xs ys ps : List Bool) :
    (binaryClockedDyadicInput nx ny xs ys ps).tapes 3 = [] := rfl

/-- The same generated-clock run matches a square with negative real numerator. -/
example :
    let r := bitStackRun binaryClockedDyadicProgram 512
      (binaryClockedDyadicInput true false [true,true] [false,false,true] [true])
    (binarySignedTapeValue (r.tapes 4),binarySignedTapeValue (r.tapes 5)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare 2 (1,2) := by decide

/-- Complete phase consumer has binary precision but no supplied unary clock. -/
example (z : ℤ × ℤ) (p : ℕ) :
    let a := z.1*z.1-z.2*z.2
    let b := z.1*z.2+z.1*z.2
    let r := bitStackRun binaryClockedDyadicProgram
      (binaryClockedDyadicBudget a.natAbs.bits b.natAbs.bits p.bits)
      (binaryClockedDyadicInput (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits p.bits)
    r.tapes 3 = List.replicate p true ∧
    (binarySignedTapeValue (r.tapes 4),binarySignedTapeValue (r.tapes 5)) =
      QuantumAlgorithmResearch.DenseHistory.integerDyadicSquare (2^p) z :=
  (integer_dyadic_square_generated_clock_run z p).2

open QuantumAlgorithmResearch.DenseHistory in
/-- The bound includes source copying and physical unary-clock generation. -/
example (θ : ℚ) (r n : ℕ) (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryClockedDyadicBudget (z.1*z.1-z.2*z.2).natAbs.bits
      (z.1*z.2+z.1*z.2).natAbs.bits p.bits ≤
        8*(p+1)*(p.size+1)+5*p.size+78*p+191 :=
  integer_phase_square_generated_clock_budget θ r n hn

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_clocked_dyadic_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_dyadic_square_generated_clock_run
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_square_generated_clock_budget
end Qatlib.Tests.LCHSGeneratedClockDyadic
