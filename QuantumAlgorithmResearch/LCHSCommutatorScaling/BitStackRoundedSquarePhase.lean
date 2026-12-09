import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRoundedSquare
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! One complete arithmetic rounded-square machine step.
Only the two signed source values and binary precision are supplied. The
machine itself computes numerator products/sum/difference and builds the clock.
Original parameter generation, general Horner division and multi-step phase
control remain separate; this file does not claim an entire phase algorithm. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- The actual single run realizes the complete existing integer square. -/
theorem integer_dyadic_square_machine_execution (z : ℤ × ℤ) (p : ℕ) :
    let run := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits)
      (binaryRoundedSquareInput (decide (z.1<0)) (decide (z.2<0))
        z.1.natAbs.bits z.2.natAbs.bits p.bits)
    run = binaryRoundedSquareOutput (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits p.bits
      (integerDyadicSquare (2^p) z).1 (integerDyadicSquare (2^p) z).2 ∧
    run.tapes 5 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      integerDyadicSquare (2^p) z := by
  have h := binary_stack_rounded_square_execution.2 z.1 z.2 p
  dsimp only at h ⊢
  simpa only [integerDyadicSquare,Nat.cast_pow,Nat.cast_ofNat] using h

/-- The decoded physical outputs agree with the existing rational rounding
semantics, not just with an isolated integer payload equation. -/
theorem integer_dyadic_square_machine_value (z : ℤ × ℤ) (p : ℕ) :
    let run := bitStackRun binaryRoundedSquareProgram
      (binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits)
      (binaryRoundedSquareInput (decide (z.1<0)) (decide (z.2<0))
        z.1.natAbs.bits z.2.natAbs.bits p.bits)
    integerDyadicValue p
      (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      dyadicRound p (squareGaussianRat (integerDyadicValue p z)) := by
  have h := (integer_dyadic_square_machine_execution z p).2.2
  dsimp only at h ⊢
  rw [h]
  exact integer_dyadic_square_eq p z

/-- Full one-step primitive budget on the existing automatic phase prefix,
including numerator arithmetic, preservation, clock generation and cleanup. -/
theorem integer_phase_square_machine_budget (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits ≤
      1024*(2*p+5)^2 + 8*(p+1)*(p.size+1) + 5*p.size + 138*p + 345 := by
  let p := phasePrecision θ r
  let z := integerDyadicSquares (2^p)
    (integerHornerRound (2^p)
      (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
  obtain ⟨ha,hb⟩ := integer_phase_prefix_size_bound θ r n hn
  change z.1.natAbs.size ≤ p+2 at ha
  change z.2.natAbs.size ≤ p+2 at hb
  change binaryRoundedSquareBudget z.1.natAbs.bits z.2.natAbs.bits p.bits ≤ _
  simp only [binaryRoundedSquareBudget,binaryClockBudget,
    binary_lsb_value_bits,Nat.size_eq_bits_len]
  have hs0 : z.1.natAbs.size+z.2.natAbs.size+1 ≤ 2*p+5 := by omega
  have hs : (z.1.natAbs.size+z.2.natAbs.size+1)^2 ≤ (2*p+5)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hs0 hs0
  nlinarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling
