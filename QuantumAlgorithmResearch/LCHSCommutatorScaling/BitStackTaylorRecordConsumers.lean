import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTaylorRecord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoopCost
set_option backward.isDefEq.respectTransparency false
/-! Complete Taylor-record outputs and a bound on all executed instructions.
Selection of the original parameters and connection to phase rounding remain
separate programs until their physical port composition is proved. -/
set_option autoImplicit false
set_option maxRecDepth 6000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem decode (N : ℤ) : binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

def taylorRecordMachineRun (N : ℤ) (D p : ℕ) : BitStackConfig 1033 26 :=
  bitStackRun binaryTaylorRecordProgram
    (binaryTaylorRecordBudget (decide (N<0)) N.natAbs.bits D.bits p.bits)
    (binaryTaylorRecordInput (decide (N<0)) N.natAbs.bits D.bits p.bits)

/-- All counts, including zero, without a supplied record or predecessor. -/
theorem taylor_record_machine_outputs (N : ℤ) (D p : ℕ) :
    let z := integerTaylorRecord N D p
    let run := taylorRecordMachineRun N D p
    run.tapes 7 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 8 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 9 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 7),binarySignedTapeValue (run.tapes 8)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 9) = z.den := by
  have h := binary_stack_taylor_record_execution (decide (N<0)) N.natAbs.bits D.bits p.bits
  simp only [decode,binary_lsb_value_bits] at h
  exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩

/-- The physical output divisor satisfies the next rounding-stage precondition. -/
theorem taylor_record_machine_den_pos (N : ℤ) (D p : ℕ) (hD : 0 < D) :
    0 < binaryLSBValue ((taylorRecordMachineRun N D p).tapes 9) := by
  have h := taylor_record_machine_outputs N D p
  dsimp only at h
  rw [h.2.2.2.2]
  cases p with
  | zero => exact Nat.zero_lt_one
  | succ p => exact integer_horner_den_pos N D 1 p hD (by decide)

/-- Rational interpretation of actual output, including the zero polynomial. -/
theorem taylor_record_machine_value (N : ℤ) (D p : ℕ) :
    let run := taylorRecordMachineRun N D p
    ((binarySignedTapeValue (run.tapes 7) : ℚ)/(binaryLSBValue (run.tapes 9) : ℚ),
      (binarySignedTapeValue (run.tapes 8) : ℚ)/(binaryLSBValue (run.tapes 9) : ℚ)) =
      integerTaylor N D p := by
  have h := taylor_record_machine_outputs N D p
  have hre := congrArg Prod.fst h.2.2.2.1
  have him := congrArg Prod.snd h.2.2.2.1
  dsimp only at h hre him ⊢
  rw [hre,him,h.2.2.2.2]
  exact integer_taylor_record_eq N D p

/-- Total primitive steps on the actual scaled Taylor domain. The physical
source lengths and decoded term count remain separate in the bound. -/
theorem taylor_record_scaled_budget (nn : Bool) (ns ds ps : List Bool)
    (hD : 0 < binaryLSBValue ds)
    (hscale : 2*(binarySignedValue nn ns).natAbs ≤ binaryLSBValue ds) :
    let m := binaryLSBValue ps-1
    binaryTaylorRecordBudget nn ns ds ps ≤
      12*ps.length+5*max ps.length 1+34+5*m.size+
        8*(m+1)*(m.size+1)+m*(1024*(6*hornerLoopWidth ns ds m.bits+1)^2+2) := by
  dsimp only
  by_cases hp : binaryLSBValue ps = 0
  · simp only [binaryTaylorRecordBudget,hp,ite_true,Nat.zero_sub,Nat.size_zero,
      Nat.zero_add,zero_mul]
    omega
  · have h := horner_loop_scaled_budget nn ns ds (binaryLSBValue ps-1).bits hD hscale
    simp only [binary_lsb_value_bits,Nat.size_eq_bits_len] at h
    simp only [binaryTaylorRecordBudget,hp,ite_false]
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
