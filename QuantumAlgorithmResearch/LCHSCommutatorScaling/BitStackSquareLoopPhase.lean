import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoop
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual repeated squaring from supplied signed seed and binary parameters.
The parameter-level consumers below identify the supplied seed with an already
rounded Horner value. They do not implement Horner division or parameter
selection for free. All repeated-square control, writeback and clocks are paid. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Specifies a run with canonical supplied inputs, not free input conversion. -/
def canonicalSquareLoopRun (z : ℤ × ℤ) (p n : ℕ) : BitStackConfig 990 26 :=
  bitStackRun binarySquareLoopProgram
    (binarySquareLoopBudget (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits p.bits n.bits)
    (binarySquareLoopInput (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits p.bits n.bits)

/-- One actual finite-program run, including loop-clock production and backedges. -/
theorem integer_square_loop_machine_execution (z : ℤ × ℤ) (p n : ℕ) :
    canonicalSquareLoopRun z p n = binarySquareLoopOutput p.bits n.bits
      (squareLoopEncode (integerDyadicSquares (2^p) z n)) ∧
    (binarySignedTapeValue ((canonicalSquareLoopRun z p n).tapes 0),
      binarySignedTapeValue ((canonicalSquareLoopRun z p n).tapes 1)) =
      integerDyadicSquares (2^p) z n := by
  exact binary_stack_square_loop_execution.2 z.1 z.2 p n

/-- Uniform paid in-place step bound on the actual bounded phase orbit. -/
def squareLoopPhaseStepBudget (p : ℕ) : ℕ :=
  1024*(2*p+5)^2 + 8*(p+1)*(p.size+1) + 5*p.size + 179*p + 457

theorem square_writeback_budget_of_width (z : ℤ × ℤ) (p : ℕ)
    (ha : z.1.natAbs.size ≤ p+2) (hb : z.2.natAbs.size ≤ p+2) :
    binarySquareWritebackBudget z.1.natAbs.bits z.2.natAbs.bits p.bits ≤
      squareLoopPhaseStepBudget p := by
  simp only [binarySquareWritebackBudget,binaryRoundedSquareBudget,binaryClockBudget,
    binary_lsb_value_bits,Nat.size_eq_bits_len,squareLoopPhaseStepBudget]
  have hs : z.1.natAbs.size+z.2.natAbs.size+1 ≤ 2*p+5 := by omega
  have hs2 : (z.1.natAbs.size+z.2.natAbs.size+1)^2 ≤ (2*p+5)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hs hs
  nlinarith

/-- The decoded real machine result agrees with the existing rational phase
approximation. The initial rounded Horner value is supplied to the machine. -/
theorem integer_phase_loop_machine_value (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
    let run := canonicalSquareLoopRun z p k
    integerDyadicValue p (binarySignedTapeValue (run.tapes 0),
      binarySignedTapeValue (run.tapes 1)) = rationalPhaseApprox θ k p := by
  dsimp only
  rw [(integer_square_loop_machine_execution _ _ _).2]
  exact integer_phase_eq θ (phaseScale θ) (phasePrecision θ r)

/-- Automatic phase accuracy inherited by the actual repeated-square run,
with the supplied Horner seed boundary kept explicit. -/
theorem integer_phase_loop_machine_error (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
    let run := canonicalSquareLoopRun z p k
    ‖gaussianRatComplex (integerDyadicValue p (binarySignedTapeValue (run.tapes 0),
        binarySignedTapeValue (run.tapes 1))) - Complex.exp (Complex.I*(θ : ℂ))‖ ≤
      1/(2 : ℝ)^r := by
  dsimp only
  rw [(integer_square_loop_machine_execution _ _ _).2]
  exact integer_phase_automatic_error θ r

/-- Full repeated-square budget. This includes the binary-count copy, actual
loop-clock production, every step's arithmetic/clock/writeback, tests/backedges,
and the final empty test; Horner and parameter production are not included. -/
theorem integer_phase_loop_machine_budget (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
    binarySquareLoopBudget (decide (z.1<0)) (decide (z.2<0))
      z.1.natAbs.bits z.2.natAbs.bits p.bits k.bits ≤
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+13 := by
  let p := phasePrecision θ r
  let k := phaseScale θ
  let z := integerHornerRound (2^p) (integerTaylorRecord θ.num (θ.den*2^k) p)
  have hw := square_loop_work_le p.bits (squareLoopEncode z) k
    (squareLoopPhaseStepBudget p) (by
      intro j hj
      rw [square_loop_tapes_encode]
      simp only [binary_lsb_value_bits,squareLoopEncode,List.tail_cons]
      have hsize := integer_phase_prefix_size_bound θ r j (by
        change j ≤ k
        omega)
      exact square_writeback_budget_of_width
        (integerDyadicSquares (2^p) z j) p hsize.1 hsize.2)
  change 5*k.bits.length+binaryClockBudget k.bits+4+
    squareLoopWork p.bits (squareLoopEncode z) (binaryLSBValue k.bits) ≤
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+13
  simp only [binaryClockBudget,binary_lsb_value_bits,Nat.size_eq_bits_len]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
