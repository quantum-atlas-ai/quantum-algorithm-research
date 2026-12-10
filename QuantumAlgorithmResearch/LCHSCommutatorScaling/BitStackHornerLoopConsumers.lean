import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStepConsumers
set_option backward.isDefEq.respectTransparency false
/-! Actual initialized record generation consumed as the existing Taylor
polynomial, and work bounds in physical bit lengths. Parameter selection and
connection to the rounding/squaring program remain separate execution stages. -/
set_option autoImplicit false
set_option maxRecDepth 6000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem decode (N : ℤ) :
    binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

def hornerLoopMachineRun (N : ℤ) (D m : ℕ) : BitStackConfig 976 21 :=
  bitStackRun binaryHornerLoopProgram
    (binaryHornerLoopBudget (decide (N<0)) N.natAbs.bits D.bits m.bits)
    (binaryHornerLoopInput (decide (N<0)) N.natAbs.bits D.bits m.bits)

/-- From N,D,m, without a supplied record or an arithmetic oracle. -/
theorem horner_loop_machine_record (N : ℤ) (D m : ℕ) :
    let z := integerHornerTail N D 1 m
    let run := hornerLoopMachineRun N D m
    run.tapes 3 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 4 = decide (z.im<0)::z.im.natAbs.bits ∧
    run.tapes 5 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      (z.re,z.im) ∧ binaryLSBValue (run.tapes 5) = z.den := by
  have h := binary_stack_horner_loop_execution (decide (N<0))
    N.natAbs.bits D.bits m.bits
  simp only [decode,binary_lsb_value_bits] at h
  exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩

/-- Positive original denominator gives the positive physical divisor needed
by the subsequent real rounding/phase program. -/
theorem horner_loop_machine_den_pos (N : ℤ) (D m : ℕ) (hD : 0 < D) :
    0 < binaryLSBValue ((hornerLoopMachineRun N D m).tapes 5) := by
  have h := horner_loop_machine_record N D m
  dsimp only at h
  rw [h.2.2.2.2]
  exact integer_horner_den_pos N D 1 m hD (by decide)

/-- Rational interpretation of actual output tapes equals the existing
positive-term Taylor polynomial. No free recursively computed input is used. -/
theorem horner_loop_machine_taylor (N : ℤ) (D m : ℕ) :
    let run := hornerLoopMachineRun N D m
    ((binarySignedTapeValue (run.tapes 3) : ℚ)/(binaryLSBValue (run.tapes 5) : ℚ),
      (binarySignedTapeValue (run.tapes 4) : ℚ)/(binaryLSBValue (run.tapes 5) : ℚ)) =
      integerTaylor N D (m+1) := by
  have h := horner_loop_machine_record N D m
  have hre := congrArg Prod.fst h.2.2.2.1
  have him := congrArg Prod.snd h.2.2.2.1
  dsimp only at hre him h ⊢
  rw [hre,him,h.2.2.2.2]
  rfl

/-- A bound on every actual intermediate physical width gives a complete loop
budget, including generation of the unary clock, initialization and backedges. -/
theorem horner_loop_machine_budget_of_width (nn : Bool) (ns ds ms : List Bool) (W : ℕ)
    (hn : ns.length ≤ W) (hd : ds.length ≤ W)
    (ht : ∀ j, j < binaryLSBValue ms →
      let t := hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
        (hornerLoopSeed ms) j
      t.counter.length ≤ W ∧ t.re.tail.length ≤ W ∧ t.im.tail.length ≤ W ∧ t.den.length ≤ W) :
    binaryHornerLoopBudget nn ns ds ms ≤
      5*ms.length+binaryClockBudget ms+8+
        binaryLSBValue ms*(1024*(6*W+1)^2+2)+1 := by
  have h := horner_loop_work_le (binarySignedValue nn ns) (binaryLSBValue ds)
    ns ds (hornerLoopSeed ms) (binaryLSBValue ms) (1024*(6*W+1)^2) (by
      intro j hj
      have hs := ht j hj
      exact horner_step_machine_budget_of_width ns ds _ _ _ _ W
        hn hd hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
  unfold binaryHornerLoopBudget
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
