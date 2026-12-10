import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivision
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! Semantic handoff from actual unsigned quotient/remainder to signed Horner
rounding. The correction below is a mathematical specification, NOT a new
machine instruction. Its physical implementation is proved separately in
BitStackSignedDivision; numerator production and a shared two-call controller
remain separate obligations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Signed Euclidean correction specification, not a runtime instruction. -/
def signedQuotientFromUnsigned (x : ℤ) (q r : ℕ) : ℤ :=
  if x < 0 then -(q : ℤ) - (if r = 0 then 0 else 1) else q

theorem signed_floor_from_magnitude (x : ℤ) (d : ℕ) (hd : 0 < d) :
    signedQuotientFromUnsigned x (x.natAbs/d) (x.natAbs%d) = x/(d : ℤ) := by
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  by_cases hx : x < 0
  · have habs : (x.natAbs : ℤ) = -x := by
      simpa only [abs_of_neg hx] using Int.natCast_natAbs x
    have hid : x = -(x.natAbs : ℤ) := by omega
    have h := Int.neg_ediv (a := (x.natAbs : ℤ)) (b := (d : ℤ))
    rw [← hid,Int.sign_eq_one_of_pos hdZ] at h
    simpa only [signedQuotientFromUnsigned,if_pos hx,Int.natCast_ediv,
      Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero] using h.symm
  · have habs : (x.natAbs : ℤ) = x := by
      simpa only [abs_of_nonneg (le_of_not_gt hx)] using Int.natCast_natAbs x
    simp only [signedQuotientFromUnsigned,if_neg hx,Int.natCast_ediv,habs]

/-- Canonical supplied magnitude/denominator inputs; constructing them is not free. -/
def unsignedMagnitudeDivisionRun (x : ℤ) (d : ℕ) : BitStackConfig 104 14 :=
  bitStackRun binaryLongDivisionProgram (binaryLongDivisionBudget x.natAbs.bits d.bits)
    (binaryLongDivisionInput x.natAbs.bits d.bits)

/-- The actual two output tapes contain exactly the data needed for signed floor.
The signed correction is identified, not asserted to have been executed. -/
theorem actual_unsigned_division_signed_spec (x : ℤ) (d : ℕ) (hd : 0 < d) :
    signedQuotientFromUnsigned x
      (binaryLSBValue ((unsignedMagnitudeDivisionRun x d).tapes 3))
      (binaryLSBValue ((unsignedMagnitudeDivisionRun x d).tapes 2)) = x/(d : ℤ) := by
  unfold unsignedMagnitudeDivisionRun
  rw [(binary_stack_long_division_execution.2 x.natAbs d hd).1]
  change signedQuotientFromUnsigned x (binaryLSBValue (x.natAbs/d).bits)
    (binaryLSBValue (x.natAbs%d).bits) = _
  rw [binary_lsb_value_bits,binary_lsb_value_bits]
  exact signed_floor_from_magnitude x d hd

/-- Two independent unsigned runs supply Horner's signed quotient specification.
This is not a composed signed Horner machine or a paid correction theorem. -/
theorem integer_horner_unsigned_division_bridge (F : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    let x := z.re*(F : ℤ)
    let y := z.im*(F : ℤ)
    let ur := unsignedMagnitudeDivisionRun x z.den
    let ui := unsignedMagnitudeDivisionRun y z.den
    (signedQuotientFromUnsigned x (binaryLSBValue (ur.tapes 3)) (binaryLSBValue (ur.tapes 2)),
      signedQuotientFromUnsigned y (binaryLSBValue (ui.tapes 3)) (binaryLSBValue (ui.tapes 2))) =
        integerHornerRound F z := by
  dsimp only
  rw [actual_unsigned_division_signed_spec _ _ hd,
    actual_unsigned_division_signed_spec _ _ hd]
  rfl

/-- Budget sum for the two supplied-input unsigned calls only; correction,
source multiplication/encoding and the shared controller are not counted. -/
theorem unsigned_division_two_call_budget (x y : ℤ) (d : ℕ) :
    binaryLongDivisionBudget x.natAbs.bits d.bits +
      binaryLongDivisionBudget y.natAbs.bits d.bits =
        128*(x.natAbs.size+y.natAbs.size+2)*(d.size+1)+128 := by
  simp only [binaryLongDivisionBudget,Nat.size_eq_bits_len]
  ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
