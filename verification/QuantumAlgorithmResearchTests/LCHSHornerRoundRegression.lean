import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRound
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRoundConsumers
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Qatlib.Tests.LCHSHornerRound
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G77: real source scaling and shared positive-divisor Horner rounding. -/
def G77 : Prop :=
  (∀ (nx ny : Bool) (xs ys ds fs : List Bool), 0 < binaryLSBValue ds →
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let f := binaryLSBValue fs
    let d := binaryLSBValue ds
    let a := x*(f : ℤ)/(d : ℤ)
    let b := y*(f : ℤ)/(d : ℤ)
    let fuel := binaryHornerRoundBudget xs ys ds fs
    let input := binaryHornerRoundInput nx ny xs ys ds fs
    let run := bitStackRun binaryHornerRoundProgram fuel input
    run = binaryHornerRoundOutput nx ny xs ys ds fs a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧
    run.tapes 2 = ds ∧ run.tapes 3 = fs ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b) ∧
    (run.tapes 4).length = 1+a.natAbs.size ∧
    (run.tapes 5).length = 1+b.natAbs.size ∧
    (∀ i : Fin 22, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerRoundProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerRoundProgram (fuel+extra) input =
      binaryHornerRoundOutput nx ny xs ys ds fs a b) ∧
    (∀ k : ℕ, (bitStackRun binaryHornerRoundProgram k input).tapes 21 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerRoundProgram k input) ≤
        xs.length+ys.length+ds.length+fs.length+2+fuel)) ∧
  (∀ (x y : ℤ) (ds fs : List Bool), 0 < binaryLSBValue ds →
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let a := x*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    let b := y*(binaryLSBValue fs : ℤ)/(binaryLSBValue ds : ℤ)
    let run := bitStackRun binaryHornerRoundProgram (binaryHornerRoundBudget xs ys ds fs)
      (binaryHornerRoundInput nx ny xs ys ds fs)
    run = binaryHornerRoundOutput nx ny xs ys ds fs a b ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) = (a,b))

example : G77 := binary_stack_horner_round_execution

/-- Unscaled original coordinates (-7,11), scale2 and padded divisor3.
The negative nondivisible output is floor(-14/3)=-5, not truncation. -/
example :
    let run := bitStackRun binaryHornerRoundProgram
      (binaryHornerRoundBudget [true,true,true,false] [true,true,false,true]
        [true,true,false] [false,true,false])
      (binaryHornerRoundInput true false [true,true,true,false] [true,true,false,true]
        [true,true,false] [false,true,false])
    run.tapes 0 = [true,true,true,true,false] ∧
    run.tapes 1 = [false,true,true,false,true] ∧
    run.tapes 2 = [true,true,false] ∧ run.tapes 3 = [false,true,false] ∧
    run.tapes 4 = [true,true,false,true] ∧ run.tapes 5 = [false,true,true,true] ∧
    (∀ i : Fin 22, 6 ≤ i.val → run.tapes i = []) := by
  have h := (binary_stack_horner_round_execution.1 true false
    [true,true,true,false] [true,true,false,true] [true,true,false] [false,true,false]
    (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- A zero scale physically yields positive zero without changing source signs. -/
example :
    let run := bitStackRun binaryHornerRoundProgram
      (binaryHornerRoundBudget [true,false,true] [] [true,false,false] [false,false])
      (binaryHornerRoundInput true true [true,false,true] [] [true,false,false] [false,false])
    run.tapes 0 = [true,true,false,true] ∧ run.tapes 1 = [true] ∧
    run.tapes 2 = [true,false,false] ∧ run.tapes 3 = [false,false] ∧
    run.tapes 4 = [false] ∧ run.tapes 5 = [false] := by
  have h := (binary_stack_horner_round_execution.1 true true
    [true,false,true] [] [true,false,false] [false,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Scale1 and divisor1 preserve the represented value, not its output padding. -/
example :
    let run := bitStackRun binaryHornerRoundProgram
      (binaryHornerRoundBudget [] [true,false,true,false] [true] [true])
      (binaryHornerRoundInput true true [] [true,false,true,false] [true] [true])
    run.tapes 0 = [true] ∧ run.tapes 1 = [true,true,false,true,false] ∧
    run.tapes 4 = [false] ∧ run.tapes 5 = [true,true,false,true] := by
  have h := (binary_stack_horner_round_execution.1 true true
    [] [true,false,true,false] [true] [true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

example : binaryHornerRoundProgram 8 = .pop 21 9 9 9 := rfl
example : binaryHornerRoundProgram 18 = .push 7 false 19 := rfl
example : binaryHornerRoundProgram 29 = .pop 21 208 208 208 := rfl
example : binaryHornerRoundProgram 226 = .push 7 false 227 := rfl
example : binaryHornerRoundProgram 237 = .pop 21 416 416 416 := rfl
example : binaryHornerRoundProgram 862 = .pop 21 863 863 863 := rfl
example : binaryHornerRoundProgram 863 = .halt := rfl

open QuantumAlgorithmResearch.DenseHistory

/-- Consumer starts from the unscaled original record coordinates. -/
example (F : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    (binarySignedTapeValue ((hornerRoundMachineRun F z).tapes 4),
      binarySignedTapeValue ((hornerRoundMachineRun F z).tapes 5)) = integerHornerRound F z :=
  (integer_horner_round_machine_execution F z hd).2

example (p : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    integerDyadicValue p
      (binarySignedTapeValue ((hornerRoundMachineRun (2^p) z).tapes 4),
       binarySignedTapeValue ((hornerRoundMachineRun (2^p) z).tapes 5)) =
      dyadicRound p (integerHornerValue z) := integer_horner_round_machine_value p z hd

example (F : ℕ) (z : IntegerHornerRecord) :
    binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits z.den.bits F.bits =
      80*((z.re.natAbs.size+F.size+1)^2+(z.im.natAbs.size+F.size+1)^2) +
      128*(z.re.natAbs.size+z.im.natAbs.size+2*F.size+2)*(z.den.size+1) +
      9*(z.re.natAbs.size+z.im.natAbs.size)+18*F.size+2*z.den.size+192 :=
  integer_horner_round_machine_budget F z

example (xs ys ds fs : List Bool) (B : ℕ)
    (hx : xs.length ≤ B) (hy : ys.length ≤ B)
    (hd : ds.length ≤ B) (hf : fs.length ≤ B) :
    binaryHornerRoundBudget xs ys ds fs ≤ 2048*(B+1)^2 :=
  binary_horner_round_budget_of_width xs ys ds fs B hx hy hd hf

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_horner_round_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_round_machine_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_round_machine_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_round_machine_budget
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_horner_round_budget_of_width
end Qatlib.Tests.LCHSHornerRound
