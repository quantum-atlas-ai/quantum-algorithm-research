import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockedDyadic
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! Phase rounding with a generated, rather than supplied, unary clock.
One actual run copies binary precision, produces the clock, and executes
both quotients. Numerator products and the source binary precision are
still supplied encodings; this is not the whole phase or Horner machine. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- No unary clock is present in the input to this single executed program. -/
theorem integer_dyadic_square_generated_clock_run (z : ℤ × ℤ) (p : ℕ) :
    let a := z.1*z.1-z.2*z.2
    let b := z.1*z.2+z.1*z.2
    let run := bitStackRun binaryClockedDyadicProgram
      (binaryClockedDyadicBudget a.natAbs.bits b.natAbs.bits p.bits)
      (binaryClockedDyadicInput (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits p.bits)
    run = binaryClockedDyadicOutput (decide (a<0)) (decide (b<0))
      a.natAbs.bits b.natAbs.bits p.bits
      (integerDyadicSquare (2^p) z).1 (integerDyadicSquare (2^p) z).2 ∧
    run.tapes 3 = List.replicate p true ∧
    (binarySignedTapeValue (run.tapes 4),binarySignedTapeValue (run.tapes 5)) =
      integerDyadicSquare (2^p) z := by
  have h := binary_stack_clocked_dyadic_execution.2 (z.1*z.1-z.2*z.2) (z.1*z.2+z.1*z.2) p
  dsimp only at h ⊢
  refine ⟨?_,h.2.1,?_⟩
  · simpa only [integerDyadicSquare,Nat.cast_pow,Nat.cast_ofNat] using h.1
  · simpa only [integerDyadicSquare,Nat.cast_pow,Nat.cast_ofNat] using h.2.2

/-- Clock generation and its binary source preservation are now paid.
The output-sensitive term is explicit; numerator arithmetic, parameter
selection and the whole phase loop remain outside this machine. -/
theorem integer_phase_square_generated_clock_budget (θ : ℚ) (r n : ℕ)
    (hn : n ≤ phaseScale θ) :
    let p := phasePrecision θ r
    let z := integerDyadicSquares (2^p)
      (integerHornerRound (2^p)
        (integerTaylorRecord θ.num (θ.den * 2^(phaseScale θ)) p)) n
    binaryClockedDyadicBudget (z.1*z.1-z.2*z.2).natAbs.bits
      (z.1*z.2+z.1*z.2).natAbs.bits p.bits ≤
        8*(p+1)*(p.size+1)+5*p.size+78*p+191 := by
  obtain ⟨_,_,_,hr,hi⟩ := integer_phase_square_size_bound θ r n hn
  dsimp only at hr hi ⊢
  simp only [binaryClockedDyadicBudget,binaryClockBudget,binary_lsb_value_bits,
    Nat.size_eq_bits_len]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
