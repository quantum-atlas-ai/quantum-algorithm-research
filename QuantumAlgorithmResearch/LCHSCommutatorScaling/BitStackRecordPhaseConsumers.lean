import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhase
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRoundConsumers
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareLoopPhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual record-to-phase execution. The input is an unrounded Horner record
and binary precision/count, not a scale or a rounded seed. The same run creates
2^p, performs scaling/rounding and repeated squaring, then deletes temporary F.
Original record production and selection of p/k remain separate obligations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Supplied source encodings only: neither F nor a rounded seed is inserted. -/
def recordPhaseMachineRun (z : IntegerHornerRecord) (p k : ℕ) : BitStackConfig 1876 31 :=
  bitStackRun binaryRecordPhaseProgram
    (binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits k.bits)
    (binaryRecordPhaseInput (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits k.bits)

/-- The entire finite-program run, not two separately initialized executions. -/
theorem integer_record_phase_machine_execution (z : IntegerHornerRecord) (p k : ℕ)
    (hd : 0 < z.den) :
    let value := integerDyadicSquares (2^p) (integerHornerRound (2^p) z) k
    recordPhaseMachineRun z p k = binaryRecordPhaseOutput
      (decide (z.re<0)) (decide (z.im<0)) z.re.natAbs.bits z.im.natAbs.bits
      z.den.bits p.bits k.bits value ∧
    (binarySignedTapeValue ((recordPhaseMachineRun z p k).tapes 6),
      binarySignedTapeValue ((recordPhaseMachineRun z p k).tapes 7)) = value := by
  simpa only [recordPhaseMachineRun,integerHornerRound] using
    (binary_stack_record_phase_execution.2 z.re z.im z.den p k hd)

private theorem record_taylor_den_pos (N : ℤ) (D p : ℕ) (hD : 0 < D) :
    0 < (integerTaylorRecord N D p).den := by
  cases p with
  | zero => simp [integerTaylorRecord]
  | succ n =>
    exact integer_horner_den_pos N D 1 n hD (by decide)

/-- Decoding the same physical run gives the original rational phase formula;
the unrounded Taylor record, rather than its already rounded value, is supplied. -/
theorem integer_record_phase_machine_value (θ : ℚ) (p k : ℕ) :
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let run := recordPhaseMachineRun z p k
    integerDyadicValue p (binarySignedTapeValue (run.tapes 6),
      binarySignedTapeValue (run.tapes 7)) = rationalPhaseApprox θ k p := by
  dsimp only
  rw [(integer_record_phase_machine_execution _ p k
    (record_taylor_den_pos _ _ _ (Nat.mul_pos θ.den_pos (Nat.pow_pos (by decide))))).2]
  exact integer_phase_eq θ k p

/-- The automatically selected accuracy applies to this entire generated-scale
machine. Producing the original record and parameter encodings is not free. -/
theorem integer_record_phase_machine_error (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let run := recordPhaseMachineRun z p k
    ‖gaussianRatComplex (integerDyadicValue p (binarySignedTapeValue (run.tapes 6),
        binarySignedTapeValue (run.tapes 7))) - Complex.exp (Complex.I*(θ : ℂ))‖ ≤
      1/(2 : ℝ)^r := by
  dsimp only
  rw [(integer_record_phase_machine_execution _ _ _
    (record_taylor_den_pos _ _ _ (Nat.mul_pos θ.den_pos (Nat.pow_pos (by decide))))).2]
  exact integer_phase_automatic_error θ r

/-- Physical width of the supplied unrounded record, excluding its two signs. -/
def recordPhaseWidth (z : IntegerHornerRecord) : ℕ :=
  max z.re.natAbs.size (max z.im.natAbs.size z.den.size)

private theorem record_source_decode (x : ℤ) :
    binarySignedValue (decide (x<0)) x.natAbs.bits = x := by
  by_cases hx : x < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hx,abs_of_neg hx]
  · simp [binarySignedValue,binary_lsb_value_bits,hx,abs_of_nonneg (le_of_not_gt hx)]

/-- An explicit full-machine bound on the actual automatic phase orbit.
All F production/deletion, Horner scaling/division and repeated-square control
are included. Original record production and binary parameter selection are not. -/
theorem integer_record_phase_machine_budget (θ : ℚ) (r : ℕ) :
    let p := phasePrecision θ r
    let k := phaseScale θ
    let z := integerTaylorRecord θ.num (θ.den*2^k) p
    let B := recordPhaseWidth z
    binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits k.bits ≤
      2048*(B+p+2)^2+8*(p+1)*(p.size+1)+5*p.size+3*p+
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+37 := by
  let p := phasePrecision θ r
  let k := phaseScale θ
  let z := integerTaylorRecord θ.num (θ.den*2^k) p
  let B := recordPhaseWidth z
  have hx : z.re.natAbs.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]
    exact Nat.le_max_left _ _
  have hy : z.im.natAbs.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]
    exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hd : z.den.bits.length ≤ B := by
    simp only [Nat.size_eq_bits_len]
    exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hf : (recordPhaseScaleTape p).length ≤ B+p+1 := by
    simp only [recordPhaseScaleTape,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have hb0 := binary_horner_round_budget_of_width z.re.natAbs.bits z.im.natAbs.bits
    z.den.bits (recordPhaseScaleTape p) (B+p+1) (by omega) (by omega) (by omega) hf
  have hb : binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits
      z.den.bits (recordPhaseScaleTape p) ≤ 2048*(B+p+2)^2 := by
    simpa only [Nat.add_assoc] using hb0
  have hseed : recordPhaseSeed (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits =
      integerHornerRound (2^p) z := by
    simp only [recordPhaseSeed,binary_lsb_value_bits,record_source_decode,integerHornerRound]
  have hl :
      binarySquareLoopBudget (decide ((integerHornerRound (2^p) z).1<0))
        (decide ((integerHornerRound (2^p) z).2<0))
        (integerHornerRound (2^p) z).1.natAbs.bits
        (integerHornerRound (2^p) z).2.natAbs.bits p.bits k.bits ≤
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+13 :=
    integer_phase_loop_machine_budget θ r
  change binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
    z.re.natAbs.bits z.im.natAbs.bits z.den.bits p.bits k.bits ≤
    2048*(B+p+2)^2+8*(p+1)*(p.size+1)+5*p.size+3*p+
      8*(k+1)*(k.size+1)+5*k.size+k*(squareLoopPhaseStepBudget p+2)+37
  simp only [binaryRecordPhaseBudget,hseed,binary_lsb_value_bits,
    binaryClockBudget,Nat.size_eq_bits_len]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
