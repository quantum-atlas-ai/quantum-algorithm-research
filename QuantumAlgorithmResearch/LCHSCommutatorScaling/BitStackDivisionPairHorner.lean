import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionPair
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! One shared-divisor execution supplies both Horner rounded coordinates.
The inputs are the already scaled numerator encodings and divisor. This file
does not manufacture the record, multiply by F, or create their encodings. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- A specified run on supplied canonical inputs; input production is separate. -/
def signedDivisionPairRun (x y : ℤ) (d : ℕ) : BitStackConfig 447 18 :=
  bitStackRun binaryDivisionPairProgram
    (binaryDivisionPairBudget x.natAbs.bits y.natAbs.bits d.bits)
    (binaryDivisionPairInput (decide (x<0)) (decide (y<0))
      x.natAbs.bits y.natAbs.bits d.bits)

theorem signed_division_pair_actual_run (x y : ℤ) (d : ℕ) (hd : 0 < d) :
    signedDivisionPairRun x y d = binaryDivisionPairOutput d.bits (x/(d : ℤ)) (y/(d : ℤ)) ∧
    (binarySignedTapeValue ((signedDivisionPairRun x y d).tapes 3),
      binarySignedTapeValue ((signedDivisionPairRun x y d).tapes 4)) =
      (x/(d : ℤ),y/(d : ℤ)) := by
  have h := binary_stack_division_pair_execution.2 x y d.bits (by
    simpa only [binary_lsb_value_bits] using hd)
  simpa only [signedDivisionPairRun,binary_lsb_value_bits] using h

/-- Both coordinates are returned by the same actual run, not separate runs. -/
theorem integer_horner_shared_divisor_execution (F : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    let run := signedDivisionPairRun (z.re*(F : ℤ)) (z.im*(F : ℤ)) z.den
    run = binaryDivisionPairOutput z.den.bits
      (integerHornerRound F z).1 (integerHornerRound F z).2 ∧
    run.tapes 2 = z.den.bits ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      integerHornerRound F z := by
  have h := signed_division_pair_actual_run (z.re*(F : ℤ)) (z.im*(F : ℤ)) z.den hd
  dsimp only at h ⊢
  refine ⟨h.1,?_,h.2⟩
  rw [h.1]
  rfl

/-- The same machine output, decoded at scale 2^p, equals rational rounding. -/
theorem integer_horner_shared_divisor_value (p : ℕ) (z : IntegerHornerRecord)
    (hd : 0 < z.den) :
    let run := signedDivisionPairRun (z.re*((2^p : ℕ) : ℤ))
      (z.im*((2^p : ℕ) : ℤ)) z.den
    integerDyadicValue p (binarySignedTapeValue (run.tapes 3),
      binarySignedTapeValue (run.tapes 4)) = dyadicRound p (integerHornerValue z) := by
  dsimp only
  rw [(integer_horner_shared_divisor_execution (2^p) z hd).2.2]
  exact integer_horner_round_eq p z

/-- Actual single-program budget, including both outer continuation pops. -/
theorem division_pair_budget_polynomial (xs ys ds : List Bool) :
    binaryDivisionPairBudget xs ys ds =
      128*(xs.length+ys.length+2)*(ds.length+1) +
        4*(xs.length+ys.length)+2*ds.length+154 := by
  simp only [binaryDivisionPairBudget,binarySignedDivisionBudget,binaryLongDivisionBudget]
  ring

/-- Full shared-call budget at supplied Horner inputs; record/scale production
and forming the two products are not runtime steps in this program. -/
theorem integer_horner_shared_divisor_budget (F : ℕ) (z : IntegerHornerRecord) :
    binaryDivisionPairBudget (z.re*(F : ℤ)).natAbs.bits
      (z.im*(F : ℤ)).natAbs.bits z.den.bits =
      128*((z.re*(F : ℤ)).natAbs.size+(z.im*(F : ℤ)).natAbs.size+2)*(z.den.size+1) +
        4*((z.re*(F : ℤ)).natAbs.size+(z.im*(F : ℤ)).natAbs.size)+2*z.den.size+154 := by
  rw [division_pair_budget_polynomial]
  simp only [Nat.size_eq_bits_len]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
