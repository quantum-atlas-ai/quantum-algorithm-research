import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadic
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! Actual dyadic-division calls for the existing rounded phase square.
These are two real executions on explicitly supplied numerator encodings and
clock tapes. They do not create the numerators/clock copies for free and do
not assert a composed phase machine or a general-denominator Horner divider. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Both signed floor calls return the same integers as the existing square.
Input arithmetic here identifies the supplied tape contents, not free runtime. -/
theorem integer_dyadic_square_actual_floor_calls (z : ℤ × ℤ) (clock : List Bool) :
    let a := z.1 * z.1 - z.2 * z.2
    let b := z.1 * z.2 + z.1 * z.2
    let reRun := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget a.natAbs.bits clock)
      (binarySignedDyadicInput (decide (a < 0)) a.natAbs.bits clock)
    let imRun := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget b.natAbs.bits clock)
      (binarySignedDyadicInput (decide (b < 0)) b.natAbs.bits clock)
    reRun = binarySignedDyadicOutput (integerDyadicSquare (2^clock.length) z).1 ∧
    imRun = binarySignedDyadicOutput (integerDyadicSquare (2^clock.length) z).2 ∧
    (binarySignedTapeValue (reRun.tapes 3), binarySignedTapeValue (imRun.tapes 3)) =
      integerDyadicSquare (2^clock.length) z := by
  have hr := binary_stack_signed_dyadic_execution.2 (z.1*z.1-z.2*z.2) clock
  have hi := binary_stack_signed_dyadic_execution.2 (z.1*z.2+z.1*z.2) clock
  dsimp only at hr hi ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [integerDyadicSquare, Nat.cast_pow, Nat.cast_ofNat] using hr.1
  · simpa only [integerDyadicSquare, Nat.cast_pow, Nat.cast_ofNat] using hi.1
  · apply Prod.ext
    · simpa only [integerDyadicSquare, Nat.cast_pow, Nat.cast_ofNat] using hr.2
    · simpa only [integerDyadicSquare, Nat.cast_pow, Nat.cast_ofNat] using hi.2

/-- At every actual automatic-phase prefix, the TWO supplied-input division
call budgets sum to a linear bound. This excludes numeral generation, clock
production/copying, multiplication/subtraction and phase-loop control. -/
theorem integer_phase_square_floor_call_budget (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) (clock : List Bool)
    (hclock : clock.length = phasePrecision θ r) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binarySignedDyadicBudget (z.1*z.1-z.2*z.2).natAbs.bits clock +
      binarySignedDyadicBudget (z.1*z.2+z.1*z.2).natAbs.bits clock ≤
        48*p+112 := by
  obtain ⟨_, _, _, hr, hi⟩ := integer_phase_square_size_bound θ r n hn
  dsimp only at hr hi ⊢
  simp only [binarySignedDyadicBudget, Nat.size_eq_bits_len, hclock]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
