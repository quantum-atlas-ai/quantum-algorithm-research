import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleInputModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompare
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleInputWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCanonical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
/-! Exact structural representation and framing lengths. These are input and
output identities; no conversion or runtime operation is assigned zero cost. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

theorem raw_schedule_signed_value (z : ℤ) :
    binarySignedValue (decide (z < 0)) z.natAbs.bits = z := by
  by_cases hz : z < 0
  · simp [binarySignedValue, binary_lsb_value_bits, hz,
      abs_of_neg hz]
  · simp [binarySignedValue, binary_lsb_value_bits, hz,
      abs_of_nonneg (le_of_not_gt hz)]

theorem raw_schedule_signed_tape_value (z : ℤ) :
    binarySignedTapeValue (rawScheduleSignedEncoding z) = z :=
  raw_schedule_signed_value z

theorem raw_schedule_posnum_encoding (p : PosNum) :
    posNumLSBBits p = (p : ℕ).bits := by
  induction p with
  | one => simp [posNumLSBBits]
  | bit0 p ih =>
    change false :: posNumLSBBits p = ((p : ℕ) + (p : ℕ)).bits
    rw [ih, ← two_mul, Nat.bit0_bits _ (ne_of_gt (PosNum.cast_pos p))]
  | bit1 p ih =>
    change true :: posNumLSBBits p = ((p : ℕ) + (p : ℕ) + 1).bits
    rw [ih, ← two_mul, Nat.bit1_bits]

theorem raw_schedule_znum_encoding (z : ZNum) :
    rawScheduleZNumEncoding z = rawScheduleSignedEncoding (z : ℤ) := by
  cases z with
  | zero => simp [rawScheduleZNumEncoding, rawScheduleSignedEncoding]
  | pos p =>
    have hp : 0 < (p : ℤ) := PosNum.cast_pos p
    have hn : (p : ℤ).natAbs = (p : ℕ) := by
      rw [← PosNum.to_nat_to_int p]
      rfl
    simp only [rawScheduleZNumEncoding, ZNum.cast_pos, rawScheduleSignedEncoding,
      show ¬ (p : ℤ) < 0 from not_lt_of_ge (le_of_lt hp), decide_false, hn,
      raw_schedule_posnum_encoding]
  | neg p =>
    have hp : 0 < (p : ℤ) := PosNum.cast_pos p
    have hn : (p : ℤ).natAbs = (p : ℕ) := by
      rw [← PosNum.to_nat_to_int p]
      rfl
    simp only [rawScheduleZNumEncoding, ZNum.cast_neg, rawScheduleSignedEncoding,
      neg_lt_zero.mpr hp, decide_true, Int.natAbs_neg, hn, raw_schedule_posnum_encoding]

theorem raw_schedule_znum_encoding_length (z : ZNum) :
    (rawScheduleZNumEncoding z).length = 1 + z.abs.natSize := by
  rw [raw_schedule_znum_encoding]
  simp [rawScheduleSignedEncoding, Num.natSize_to_nat, ZNum.abs_to_nat,
    Nat.size_eq_bits_len, Nat.add_comm]

theorem raw_schedule_frame_length (xs : List Bool) :
    (rawScheduleFrame xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [rawScheduleFrame, List.flatMap_cons] at *
    omega

theorem raw_schedule_input_stream_length (A Ω T E Z : BinaryRationalInput) :
    (rawScheduleInputStream A Ω T E Z).length =
      2*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+10 := by
  simp [rawScheduleInputStream, rawScheduleStructuralInputs, List.ofFn_succ,
    raw_schedule_frame_length, raw_schedule_znum_encoding_length,
    (binary_stack_comparison_execution.1.1 A.denominator).2,
    (binary_stack_comparison_execution.1.1 Ω.denominator).2,
    (binary_stack_comparison_execution.1.1 T.denominator).2,
    (binary_stack_comparison_execution.1.1 E.denominator).2,
    (binary_stack_comparison_execution.1.1 Z.denominator).2,
    BinaryRationalInput.bits]
  omega

theorem raw_schedule_integer_count (r : RawGeneratedSchedule) : r.integers.length = 22 := by
  simp [RawGeneratedSchedule.integers, RawGeneratedSchedule.fractions]

theorem raw_schedule_output_stream_length (r : RawGeneratedSchedule) :
    (rawScheduleOutputStream r).length =
      2 * (r.integers.map (fun z => z.natAbs.size)).sum + 66 := by
  have general (zs : List ℤ) :
      ((zs.map rawScheduleSignedEncoding).flatMap rawScheduleFrame).length =
        2*(zs.map (fun z => z.natAbs.size)).sum + 3*zs.length := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp [raw_schedule_frame_length, rawScheduleSignedEncoding, Nat.size_eq_bits_len] at *
      omega
  simpa [rawScheduleOutputStream, raw_schedule_integer_count] using general r.integers

end QuantumAlgorithmResearch.LCHSCommutatorScaling
