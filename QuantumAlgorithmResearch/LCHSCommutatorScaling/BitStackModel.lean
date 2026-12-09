import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.List.Iterate
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! A finite-control bit-stack execution model. A transition reads at most one
bit from one stack or writes one literal bit. There is no whole-stack copy,
unbounded integer register, arithmetic oracle, or random-access instruction.
Natural-number fuel and size functions are specification indices, not data.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

inductive BitStackInstruction (states «stacks» : ℕ) where
  | halt : BitStackInstruction states «stacks»
  | push : Fin «stacks» → Bool → Fin states → BitStackInstruction states «stacks»
  | pop : Fin «stacks» → Fin states → Fin states → Fin states → BitStackInstruction states «stacks»
  deriving DecidableEq, Repr

structure BitStackConfig (states «stacks» : ℕ) where
  pc : Fin states
  tapes : Fin «stacks» → List Bool
  deriving DecidableEq

def bitStackStep {states «stacks» : ℕ}
    (program : Fin states → BitStackInstruction states «stacks»)
    (x : BitStackConfig states «stacks») : BitStackConfig states «stacks» :=
  match program x.pc with
  | .halt => x
  | .push i b next => ⟨next, Function.update x.tapes i (b :: x.tapes i)⟩
  | .pop i empty zero one =>
    match x.tapes i with
    | [] => ⟨empty, x.tapes⟩
    | b :: tail => ⟨if b then one else zero, Function.update x.tapes i tail⟩

def bitStackRun {states «stacks» : ℕ}
    (program : Fin states → BitStackInstruction states «stacks») (fuel : ℕ)
    (x : BitStackConfig states «stacks») : BitStackConfig states «stacks» :=
  (bitStackStep program)^[fuel] x

def bitStackStoredBits {states «stacks» : ℕ} (x : BitStackConfig states «stacks») : ℕ :=
  ∑ i, (x.tapes i).length

/-- Two passes: reverse input into scratch, then restore input while producing
an equally ordered output. All three stacks are actual bit strings. -/
def binaryCopyProgram : Fin 9 → BitStackInstruction 9 3 :=
  ![.pop 0 3 1 2, .push 2 false 0, .push 2 true 0,
    .pop 2 8 4 5, .push 0 false 6, .push 0 true 7,
    .push 1 false 3, .push 1 true 3, .halt]

def binaryCopyInput (bits : List Bool) : BitStackConfig 9 3 := ⟨0, ![bits, [], []]⟩
def binaryCopyOutput (bits : List Bool) : BitStackConfig 9 3 := ⟨8, ![bits, bits, []]⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
