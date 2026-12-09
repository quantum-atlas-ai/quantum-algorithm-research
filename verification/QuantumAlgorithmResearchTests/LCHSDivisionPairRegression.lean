import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPair
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPairHorner
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Qatlib.Tests.LCHSDivisionPair
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G76: one real shared-divisor program returns both signed Euclidean quotients. -/
def G76 : Prop :=
  (∀ (nx ny : Bool) (xs ys ds : List Bool), 0 < binaryLSBValue ds →
    let d := binaryLSBValue ds
    let a := binarySignedValue nx xs / (d : ℤ)
    let b := binarySignedValue ny ys / (d : ℤ)
    let fuel := binaryDivisionPairBudget xs ys ds
    let input := binaryDivisionPairInput nx ny xs ys ds
    let run := bitStackRun binaryDivisionPairProgram fuel input
    run = binaryDivisionPairOutput ds a b ∧
    run.tapes 2 = ds ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (a,b) ∧
    (run.tapes 3).length = 1+a.natAbs.size ∧
    (run.tapes 4).length = 1+b.natAbs.size ∧
    (∀ i : Fin 18, i ≠ 2 → i ≠ 3 → i ≠ 4 → run.tapes i = []) ∧
    binaryDivisionPairProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryDivisionPairProgram (fuel+extra) input =
      binaryDivisionPairOutput ds a b) ∧
    (∀ k : ℕ, (bitStackRun binaryDivisionPairProgram k input).tapes 17 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDivisionPairProgram k input) ≤
        xs.length+ys.length+ds.length+2+fuel)) ∧
  (∀ (x y : ℤ) (ds : List Bool), 0 < binaryLSBValue ds →
    let run := bitStackRun binaryDivisionPairProgram
      (binaryDivisionPairBudget x.natAbs.bits y.natAbs.bits ds)
      (binaryDivisionPairInput (decide (x<0)) (decide (y<0))
        x.natAbs.bits y.natAbs.bits ds)
    run = binaryDivisionPairOutput ds (x/(binaryLSBValue ds : ℤ))
      (y/(binaryLSBValue ds : ℤ)) ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (x/(binaryLSBValue ds : ℤ),y/(binaryLSBValue ds : ℤ)))

example : G76 := binary_stack_division_pair_execution

/-- Mixed signs share the same padded divisor; first output survives the second call. -/
example :
    let run := bitStackRun binaryDivisionPairProgram
      (binaryDivisionPairBudget [true,true,true] [true,true,false,true] [true,true,false])
      (binaryDivisionPairInput true false [true,true,true] [true,true,false,true] [true,true,false])
    run.tapes 2 = [true,true,false] ∧ run.tapes 3 = [true,true,true] ∧
      run.tapes 4 = [false,true,true] ∧
      (∀ i : Fin 18, i ≠ 2 → i ≠ 3 → i ≠ 4 → run.tapes i = []) := by
  have h := (binary_stack_division_pair_execution.1 true false
    [true,true,true] [true,true,false,true] [true,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Negative proper fraction and full carry are executed together. -/
example :
    let run := bitStackRun binaryDivisionPairProgram
      (binaryDivisionPairBudget [true] [true,true,true,true,true] [false,true,false])
      (binaryDivisionPairInput true true [true] [true,true,true,true,true] [false,true,false])
    run.tapes 3 = [true,true] ∧ run.tapes 4 = [true,false,false,false,false,true] := by
  have h := (binary_stack_division_pair_execution.1 true true
    [true] [true,true,true,true,true] [false,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Empty and padded negative zeros normalize, while the divisor stays literal. -/
example :
    let run := bitStackRun binaryDivisionPairProgram
      (binaryDivisionPairBudget [] [false,false] [true,false,false])
      (binaryDivisionPairInput true true [] [false,false] [true,false,false])
    run.tapes 2 = [true,false,false] ∧ run.tapes 3 = [false] ∧ run.tapes 4 = [false] := by
  have h := (binary_stack_division_pair_execution.1 true true
    [] [false,false] [true,false,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

example : binaryDivisionPairProgram 0 = .pop 0 15 15 119 := rfl
example : binaryDivisionPairProgram 14 = .pop 17 223 223 223 := rfl
example : binaryDivisionPairProgram 223 = .pop 1 238 238 342 := rfl
example : binaryDivisionPairProgram 237 = .pop 17 446 446 446 := rfl
example : binaryDivisionPairProgram 446 = .halt := rfl

open QuantumAlgorithmResearch.DenseHistory

example (F : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    let run := signedDivisionPairRun (z.re*(F : ℤ)) (z.im*(F : ℤ)) z.den
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      integerHornerRound F z :=
  (integer_horner_shared_divisor_execution F z hd).2.2

example (p : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    let run := signedDivisionPairRun (z.re*((2^p : ℕ) : ℤ))
      (z.im*((2^p : ℕ) : ℤ)) z.den
    integerDyadicValue p (binarySignedTapeValue (run.tapes 3),
      binarySignedTapeValue (run.tapes 4)) = dyadicRound p (integerHornerValue z) :=
  integer_horner_shared_divisor_value p z hd

example (xs ys ds : List Bool) :
    binaryDivisionPairBudget xs ys ds =
      128*(xs.length+ys.length+2)*(ds.length+1) +
        4*(xs.length+ys.length)+2*ds.length+154 :=
  division_pair_budget_polynomial xs ys ds

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_division_pair_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.signed_division_pair_actual_run
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_shared_divisor_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_shared_divisor_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.division_pair_budget_polynomial
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_shared_divisor_budget
end Qatlib.Tests.LCHSDivisionPair
