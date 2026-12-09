import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerRound
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! A real source-scaling and Horner-rounding machine on a supplied integer
record and unsigned scale. Products are generated inside this run, not supplied.
The original record, scale and their encodings still have to be produced by a
full phase front end; these consumers do not implement that separate task. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Specifies canonical supplied source coordinates, divisor and scale.
No scaled numerators are part of the input configuration. -/
def hornerRoundMachineRun (F : ℕ) (z : IntegerHornerRecord) : BitStackConfig 864 22 :=
  bitStackRun binaryHornerRoundProgram
    (binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits z.den.bits F.bits)
    (binaryHornerRoundInput (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits F.bits)

/-- The same run physically scales both record coordinates and returns the
existing integer Horner rounding, with the complete restored source state. -/
theorem integer_horner_round_machine_execution (F : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    hornerRoundMachineRun F z = binaryHornerRoundOutput
      (decide (z.re<0)) (decide (z.im<0)) z.re.natAbs.bits z.im.natAbs.bits
      z.den.bits F.bits (integerHornerRound F z).1 (integerHornerRound F z).2 ∧
    (binarySignedTapeValue ((hornerRoundMachineRun F z).tapes 4),
      binarySignedTapeValue ((hornerRoundMachineRun F z).tapes 5)) = integerHornerRound F z := by
  have h := binary_stack_horner_round_execution.2 z.re z.im z.den.bits F.bits (by
    simpa only [binary_lsb_value_bits] using hd)
  simpa only [hornerRoundMachineRun,binary_lsb_value_bits,integerHornerRound] using h

/-- Rational decoding of that same actual run agrees with dyadic rounding of
the supplied Horner record; producing F=2^p is not performed by this decoder. -/
theorem integer_horner_round_machine_value (p : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    integerDyadicValue p
      (binarySignedTapeValue ((hornerRoundMachineRun (2^p) z).tapes 4),
       binarySignedTapeValue ((hornerRoundMachineRun (2^p) z).tapes 5)) =
      dyadicRound p (integerHornerValue z) := by
  rw [(integer_horner_round_machine_execution (2^p) z hd).2]
  exact integer_horner_round_eq p z

/-- Exact budget on the original, unscaled record encoding. All multiplication,
copy, sign and shared-division control costs are included. -/
theorem integer_horner_round_machine_budget (F : ℕ) (z : IntegerHornerRecord) :
    binaryHornerRoundBudget z.re.natAbs.bits z.im.natAbs.bits z.den.bits F.bits =
      80*((z.re.natAbs.size+F.size+1)^2+(z.im.natAbs.size+F.size+1)^2) +
      128*(z.re.natAbs.size+z.im.natAbs.size+2*F.size+2)*(z.den.size+1) +
      9*(z.re.natAbs.size+z.im.natAbs.size)+18*F.size+2*z.den.size+192 := by
  simp only [binaryHornerRoundBudget,Nat.size_eq_bits_len]

/-- A uniform quadratic bit bound for supplied physical inputs. This does not
bound the cost of generating those inputs from the original phase parameters. -/
theorem binary_horner_round_budget_of_width (xs ys ds fs : List Bool) (B : ℕ)
    (hx : xs.length ≤ B) (hy : ys.length ≤ B)
    (hd : ds.length ≤ B) (hf : fs.length ≤ B) :
    binaryHornerRoundBudget xs ys ds fs ≤ 2048*(B+1)^2 := by
  have ha : xs.length+fs.length+1 ≤ 2*B+1 := by omega
  have hb : ys.length+fs.length+1 ≤ 2*B+1 := by omega
  have ha2 : (xs.length+fs.length+1)^2 ≤ (2*B+1)^2 := by nlinarith
  have hb2 : (ys.length+fs.length+1)^2 ≤ (2*B+1)^2 := by nlinarith
  have hp : (xs.length+ys.length+2*fs.length+2)*(ds.length+1) ≤
      (4*B+2)*(B+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold binaryHornerRoundBudget
  nlinarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling
