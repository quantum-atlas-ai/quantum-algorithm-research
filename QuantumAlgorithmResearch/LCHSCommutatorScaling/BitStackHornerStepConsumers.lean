import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStep
import QuantumAlgorithmResearch.DenseHistory.IntegerPhase
set_option backward.isDefEq.respectTransparency false
/-! A real in-place Horner step applied to the existing recursive record.
The supplied subrecord is an input, not a free result of recursive computation.
These consumers do not claim initialization, the full loop, or quantum access. -/
set_option autoImplicit false
set_option maxRecDepth 6000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

def hornerStepMachineRun (N : ℤ) (D j : ℕ) (z : IntegerHornerRecord) :
    BitStackConfig 953 18 :=
  bitStackRun binaryHornerStepProgram
    (binaryHornerStepBudget N.natAbs.bits D.bits j.bits
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits)
    (binaryHornerStepInput (decide (N<0)) (decide (z.re<0)) (decide (z.im<0))
      N.natAbs.bits D.bits j.bits z.re.natAbs.bits z.im.natAbs.bits z.den.bits)

/-- Outputs of the actual run from a supplied record, with no arithmetic oracle. -/
theorem horner_step_machine_outputs (N : ℤ) (D j : ℕ) (z : IntegerHornerRecord) :
    let q := j*D*z.den
    let run := hornerStepMachineRun N D j z
    run = binaryHornerStepOutput (decide (N<0)) N.natAbs.bits D.bits (j-1)
      ((q : ℤ)-N*z.im) (N*z.re) q ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      ((q : ℤ)-N*z.im,N*z.re) ∧ binaryLSBValue (run.tapes 5) = q := by
  exact binary_stack_horner_step_execution.2 N z.re z.im D j z.den

/-- Uniform physical-input width bound for the full recurrence step. -/
theorem horner_step_machine_budget_of_width
    (ns ds js xs ys qs : List Bool) (B : ℕ)
    (hn : ns.length ≤ B) (hd : ds.length ≤ B) (hj : js.length ≤ B)
    (hx : xs.length ≤ B) (hy : ys.length ≤ B) (hq : qs.length ≤ B) :
    binaryHornerStepBudget ns ds js xs ys qs ≤ 1024*(6*B+1)^2 := by
  unfold binaryHornerStepBudget
  apply Nat.mul_le_mul_left
  have h : ns.length+ds.length+js.length+xs.length+ys.length+qs.length+1 ≤
      6*B+1 := by omega
  simpa only [pow_two] using Nat.mul_le_mul h h

end QuantumAlgorithmResearch.LCHSCommutatorScaling
