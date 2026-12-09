import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoopPhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
namespace Qatlib.Tests.LCHSSquareLoop
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- G72: actual binary-count-controlled iteration with generated clock and paid backedges. -/
def G72 : Prop :=
  (∀ (nx ny : Bool) (xs ys ps ks : List Bool),
    let n := binaryLSBValue ks
    let p := binaryLSBValue ps
    let t := squareLoopTapes ps (nx::xs,ny::ys) n
    let z := QuantumAlgorithmResearch.DenseHistory.integerDyadicSquares (2^p) (binarySignedValue nx xs,binarySignedValue ny ys) n
    let fuel := binarySquareLoopBudget nx ny xs ys ps ks
    let input := binarySquareLoopInput nx ny xs ys ps ks
    let run := bitStackRun binarySquareLoopProgram fuel input
    run = binarySquareLoopOutput ps ks t ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = z ∧
    run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    (n = 0 → run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys) ∧
    (0 < n → (run.tapes 0,run.tapes 1) = squareLoopEncode z) ∧
    (∀ i : Fin 26, 4 ≤ i.val → run.tapes i = []) ∧
    binarySquareLoopProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareLoopProgram (fuel+extra) input =
      binarySquareLoopOutput ps ks t) ∧
    (∀ k : ℕ, (bitStackRun binarySquareLoopProgram k input).tapes 25 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareLoopProgram k input) ≤
        xs.length+ys.length+ps.length+ks.length+2+fuel)) ∧
  (∀ (x y : ℤ) (p n : ℕ),
    let nx := decide (x<0)
    let ny := decide (y<0)
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let z := QuantumAlgorithmResearch.DenseHistory.integerDyadicSquares (2^p) (x,y) n
    let run := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget nx ny xs ys p.bits n.bits)
      (binarySquareLoopInput nx ny xs ys p.bits n.bits)
    run = binarySquareLoopOutput p.bits n.bits (squareLoopEncode z) ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = z)

example : G72 := binary_stack_square_loop_execution

/-- Zero decoded rounds must not normalize the original padded negative zeros. -/
example :
    let r := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget true true [false,false] [] [true,false] [false,false])
      (binarySquareLoopInput true true [false,false] [] [true,false] [false,false])
    r.tapes 0 = [true,false,false] ∧ r.tapes 1 = [true] ∧
      r.tapes 2 = [true,false] ∧ r.tapes 3 = [false,false] ∧
      (∀ i : Fin 26, 4 ≤ i.val → r.tapes i = []) := by
  have h := (binary_stack_square_loop_execution.1 true true [false,false] []
    [true,false] [false,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Numeric count two, not the padded count tape length three. -/
example :
    let r := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget false false [true] [false,true] [true,false] [false,true,false])
      (binarySquareLoopInput false false [true] [false,true] [true,false] [false,true,false])
    r.tapes 0 = [false] ∧ r.tapes 1 = [true,false,false,true] ∧
      r.tapes 2 = [true,false] ∧ r.tapes 3 = [false,true,false] := by
  have h := (binary_stack_square_loop_execution.1 false false [true] [false,true]
    [true,false] [false,true,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Three real iterations at zero precision: (-2,0) -> (4,0) -> (16,0) -> (256,0). -/
example :
    let r := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget true false [false,true] [] [] [true,true])
      (binarySquareLoopInput true false [false,true] [] [] [true,true])
    (binarySignedTapeValue (r.tapes 0),binarySignedTapeValue (r.tapes 1)) = (256,0) := by
  have h := (binary_stack_square_loop_execution.1 true false [false,true] [] [] [true,true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- One positive round really normalizes negative zero rather than preserving it. -/
example :
    let r := bitStackRun binarySquareLoopProgram
      (binarySquareLoopBudget true true [] [] [] [true])
      (binarySquareLoopInput true true [] [] [] [true])
    r.tapes 0 = [false] ∧ r.tapes 1 = [false] := by
  have h := (binary_stack_square_loop_execution.1 true true [] [] [] [true]).1
  dsimp only at h ⊢
  rw [h]
  decide

example : binarySquareLoopProgram 8 = .pop 25 9 9 9 := rfl
example : binarySquareLoopProgram 16 = .pop 25 17 17 17 := rfl
example : binarySquareLoopProgram 17 = .pop 4 989 18 18 := rfl
example : binarySquareLoopProgram 988 = .pop 25 17 17 17 := rfl
example : binarySquareLoopProgram 989 = .halt := rfl

example (z : ℤ × ℤ) (p n : ℕ) :
    (binarySignedTapeValue ((canonicalSquareLoopRun z p n).tapes 0),
      binarySignedTapeValue ((canonicalSquareLoopRun z p n).tapes 1)) =
      integerDyadicSquares (2^p) z n :=
  (integer_square_loop_machine_execution z p n).2

example (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
    let run := canonicalSquareLoopRun z p k
    ‖gaussianRatComplex (integerDyadicValue p (binarySignedTapeValue (run.tapes 0),
        binarySignedTapeValue (run.tapes 1))) - Complex.exp (Complex.I*(θ : ℂ))‖ ≤
      1/(2 : ℝ)^r := integer_phase_loop_machine_error θ r

example (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
    binarySquareLoopBudget (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits p.bits k.bits ≤
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+13 :=
  integer_phase_loop_machine_budget θ r

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_square_loop_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.square_loop_tapes_encode
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.square_loop_work_le
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_square_loop_machine_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_loop_machine_value
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_loop_machine_error
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_phase_loop_machine_budget
end Qatlib.Tests.LCHSSquareLoop
