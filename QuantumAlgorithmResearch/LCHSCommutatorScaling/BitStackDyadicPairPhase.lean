import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPair
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! One shared-clock machine returns the two rounded phase numerators.
Numerators and ONE source clock are supplied; the program itself performs
all preservation copies, both divisions, scratch reuse and paid transitions.
This does not compute the numerator products, generate the original clock,
or execute the whole phase loop. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- Unlike two separately initialized calls, this uses one actual run. -/
theorem integer_dyadic_square_shared_clock_run (z : ℤ × ℤ) (clock : List Bool) :
    let a := z.1*z.1-z.2*z.2
    let b := z.1*z.2+z.1*z.2
    let run := bitStackRun binaryDyadicPairProgram
      (binaryDyadicPairBudget a.natAbs.bits b.natAbs.bits clock)
      (binaryDyadicPairInput (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits clock)
    run = binaryDyadicPairOutput (decide (a<0)) (decide (b<0))
      a.natAbs.bits b.natAbs.bits clock
      (integerDyadicSquare (2^clock.length) z).1
      (integerDyadicSquare (2^clock.length) z).2 ∧
    run.tapes 2 = clock ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      integerDyadicSquare (2^clock.length) z := by
  have h := binary_stack_shared_clock_dyadic_execution.2
    (z.1*z.1-z.2*z.2) (z.1*z.2+z.1*z.2) clock
  dsimp only at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [integerDyadicSquare,Nat.cast_pow,Nat.cast_ofNat] using h.1
  · rw [h.1]; rfl
  · simpa only [integerDyadicSquare,Nat.cast_pow,Nat.cast_ofNat] using h.2

/-- Actual single-program budget, including all four physical preservation
copies and both outer exits, on a supplied canonical phase-prefix input.
Original clock generation and numerator arithmetic are not counted here. -/
theorem integer_phase_square_shared_clock_budget (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) (clock : List Bool)
    (hclock : clock.length = phasePrecision θ r) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryDyadicPairBudget (z.1*z.1-z.2*z.2).natAbs.bits
      (z.1*z.2+z.1*z.2).natAbs.bits clock ≤ 78*p+178 := by
  obtain ⟨_,_,_,hr,hi⟩ := integer_phase_square_size_bound θ r n hn
  dsimp only at hr hi ⊢
  simp only [binaryDyadicPairBudget,Nat.size_eq_bits_len,hclock]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
