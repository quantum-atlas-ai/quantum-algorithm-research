import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquarePhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete G70 expectation and end-to-end primitive square boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
namespace Qatlib.Tests.LCHSRoundedSquare
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G70: a complete primitive rounded square from sources and binary precision. -/
def G70 : Prop :=
  (∀ (nx ny : Bool) (xs ys ps : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let p := binaryLSBValue ps
    let a := (x*x-y*y) / (2 : ℤ)^p
    let b := (x*y+x*y) / (2 : ℤ)^p
    let fuel := binaryRoundedSquareBudget xs ys ps
    let input := binaryRoundedSquareInput nx ny xs ys ps
    let run := bitStackRun binaryRoundedSquareProgram fuel input
    run = binaryRoundedSquareOutput nx ny xs ys ps a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧ run.tapes 2 = ps ∧
    run.tapes 5 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 21, 6 ≤ i.val → run.tapes i = []) ∧
    binaryRoundedSquareProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryRoundedSquareProgram (fuel+extra) input =
      binaryRoundedSquareOutput nx ny xs ys ps a b) ∧
    (∀ k : ℕ, (bitStackRun binaryRoundedSquareProgram k input).tapes 20 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryRoundedSquareProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)) ∧
  (∀ (x y : ℤ) (p : ℕ),
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget xs ys p.bits) (binaryRoundedSquareInput nx ny xs ys p.bits)
    run = binaryRoundedSquareOutput nx ny xs ys p.bits
      ((x*x-y*y)/(2 : ℤ)^p) ((x*y+x*y)/(2 : ℤ)^p) ∧
    run.tapes 5 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      ((x*x-y*y)/(2 : ℤ)^p,(x*y+x*y)/(2 : ℤ)^p))

example : G70 := binary_stack_rounded_square_execution

/-- Inputs contain only 1,2 and binary precision 2; no numerators or clock. -/
example :
    let input := binaryRoundedSquareInput false false [true] [false,true] [false,true]
    input.tapes 5 = [] ∧ input.tapes 6 = [] ∧ input.tapes 7 = [] := by decide

/-- One actual run generates -3 and 4, makes the clock and rounds by four. -/
example :
    let out := bitStackRun binaryRoundedSquareProgram (binaryRoundedSquareBudget [true] [false,true] [false,true])
      (binaryRoundedSquareInput false false [true] [false,true] [false,true])
    out.pc = 954 ∧ out.tapes 0 = [false,true] ∧ out.tapes 1 = [false,false,true] ∧
    out.tapes 2 = [false,true] ∧ out.tapes 3 = [true,true] ∧ out.tapes 4 = [false,true] ∧
    out.tapes 5 = [true,true] ∧ (∀ i : Fin 21, 6 ≤ i.val → out.tapes i = []) := by
  have h := (binary_stack_rounded_square_execution.1 false false [true] [false,true] [false,true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Mixed signs and nondivisible negative rounding are both physical. -/
example :
    let out := bitStackRun binaryRoundedSquareProgram (binaryRoundedSquareBudget [true] [false,true] [true])
      (binaryRoundedSquareInput true false [true] [false,true] [true])
    out.pc = 954 ∧ out.tapes 3 = [true,false,true] ∧
      out.tapes 4 = [true,false,true] ∧ out.tapes 5 = [true] := by
  have h := (binary_stack_rounded_square_execution.1 true false [true] [false,true] [true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Zero precision gives an unscaled square, not a division by zero. -/
example :
    let out := bitStackRun binaryRoundedSquareProgram (binaryRoundedSquareBudget [true] [false,true] [])
      (binaryRoundedSquareInput false false [true] [false,true] [])
    out.pc = 954 ∧ out.tapes 3 = [true,true,true] ∧
      out.tapes 4 = [false,false,false,true] ∧ out.tapes 5 = [] := by
  have h := (binary_stack_rounded_square_execution.1 false false [true] [false,true] []).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Padded negative zero and padded precision retain their literal source tapes. -/
example :
    let out := bitStackRun binaryRoundedSquareProgram (binaryRoundedSquareBudget [false,false] [] [true,false,false])
      (binaryRoundedSquareInput true false [false,false] [] [true,false,false])
    out.pc = 954 ∧ out.tapes 0 = [true,false,false] ∧ out.tapes 2 = [true,false,false] ∧
      out.tapes 3 = [false] ∧ out.tapes 4 = [false] ∧ out.tapes 5 = [true] ∧
      (∀ i : Fin 21, 6 ≤ i.val → out.tapes i = []) := by
  have h := (binary_stack_rounded_square_execution.1 true false [false,false] [] [true,false,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

open QuantumAlgorithmResearch.DenseHistory in
/-- This consumer starts from a/b, rather than from already formed numerators. -/
example (z : ℤ × ℤ) (p : ℕ) :
    let out := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits)
      (binaryRoundedSquareInput (decide (z.1<0)) (decide (z.2<0))
        z.1.natAbs.bits z.2.natAbs.bits p.bits)
    (binarySignedTapeValue (out.tapes 3),binarySignedTapeValue (out.tapes 4)) =
      integerDyadicSquare (2^p) z := (integer_dyadic_square_machine_execution z p).2.2

open QuantumAlgorithmResearch.DenseHistory in
example (θ : ℚ) (r n : ℕ) (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits ≤
      1024*(2*p+5)^2 + 8*(p+1)*(p.size+1) + 5*p.size + 138*p + 345 :=
  integer_phase_square_machine_budget θ r n hn

/-- Component exits and intermediate cleanup are actual primitive pops. -/
example : binaryRoundedSquareProgram 842 = .pop 20 843 843 843 := rfl
example : binaryRoundedSquareProgram 951 = .pop 20 952 952 952 := rfl
example : binaryRoundedSquareProgram 952 = .pop 6 953 952 952 := rfl
example : binaryRoundedSquareProgram 953 = .pop 7 954 953 953 := rfl

open QuantumAlgorithmResearch.DenseHistory in
example (z : ℤ × ℤ) (p : ℕ) :
    let out := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits)
      (binaryRoundedSquareInput (decide (z.1<0)) (decide (z.2<0))
        z.1.natAbs.bits z.2.natAbs.bits p.bits)
    integerDyadicValue p
      (binarySignedTapeValue (out.tapes 3),binarySignedTapeValue (out.tapes 4)) =
      dyadicRound p (squareGaussianRat (integerDyadicValue p z)) :=
  integer_dyadic_square_machine_value z p

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_dyadic_square_machine_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_rounded_square_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_dyadic_square_machine_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_square_machine_budget
end Qatlib.Tests.LCHSRoundedSquare
