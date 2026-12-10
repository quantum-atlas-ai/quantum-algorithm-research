import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivision
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! Actual signed positive-denominator division calls for Horner rounding.
Both negative corrections are executed by the signed program, not performed
by this decoder. Supplied numerator/denominator encodings, their multiplication
by F, and a shared two-call controller still require separate construction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Specifies one run on supplied canonical tapes; no free input generation. -/
def signedPositiveDivisionRun (x : ℤ) (d : ℕ) : BitStackConfig 223 15 :=
  bitStackRun binarySignedDivisionProgram (binarySignedDivisionBudget x.natAbs.bits d.bits)
    (binarySignedDivisionInput (decide (x<0)) x.natAbs.bits d.bits)

theorem integer_positive_division_actual_run (x : ℤ) (d : ℕ) (hd : 0 < d) :
    signedPositiveDivisionRun x d = binarySignedDivisionOutput d.bits (x/(d : ℤ)) ∧
    binarySignedTapeValue ((signedPositiveDivisionRun x d).tapes 3) = x/(d : ℤ) := by
  have h := binary_stack_signed_division_execution.2 x d.bits (by
    simpa only [binary_lsb_value_bits] using hd)
  simpa only [signedPositiveDivisionRun,binary_lsb_value_bits] using h

/-- Both actual signed outputs equal the existing Horner rounded coordinates.
These are two independent runs, not a claimed composed shared-state machine. -/
theorem integer_horner_actual_signed_division_calls (F : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    let ur := signedPositiveDivisionRun (z.re*(F : ℤ)) z.den
    let ui := signedPositiveDivisionRun (z.im*(F : ℤ)) z.den
    ur = binarySignedDivisionOutput z.den.bits (integerHornerRound F z).1 ∧
    ui = binarySignedDivisionOutput z.den.bits (integerHornerRound F z).2 ∧
    (binarySignedTapeValue (ur.tapes 3),binarySignedTapeValue (ui.tapes 3)) =
      integerHornerRound F z := by
  have hr := integer_positive_division_actual_run (z.re*(F : ℤ)) z.den hd
  have hi := integer_positive_division_actual_run (z.im*(F : ℤ)) z.den hd
  dsimp only at hr hi ⊢
  refine ⟨hr.1,hi.1,?_⟩
  rw [hr.2,hi.2]
  rfl

/-- Exact sum of the two supplied-input signed-call budgets, including both
remainder scans, negative carries and sign normalizations. Input construction
and any shared two-call controller are outside this bound. -/
theorem signed_division_two_call_budget (x y : ℤ) (d : ℕ) :
    binarySignedDivisionBudget x.natAbs.bits d.bits +
      binarySignedDivisionBudget y.natAbs.bits d.bits =
        128*(x.natAbs.size+y.natAbs.size+2)*(d.size+1) +
          4*(x.natAbs.size+y.natAbs.size)+2*d.size+152 := by
  simp only [binarySignedDivisionBudget,binaryLongDivisionBudget,Nat.size_eq_bits_len]
  ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
