import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedule
set_option backward.isDefEq.respectTransparency false
/-! The actual unnormalized schedule fraction drives the integer phase backend.
The semantic decoder agrees at every squaring prefix; no canonical rational
representation or GCD is used by the computation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem raw_integer_phase_prefix (N : ℤ) (D s p j : ℕ) (hD : 0 < D) :
    integerDyadicValue p
      (integerDyadicSquares (2 ^ p)
        (integerHornerRound (2 ^ p) (integerTaylorRecord N (D * 2 ^ s) p)) j) =
      dyadicPhaseSquares p
        (rationalPhaseTaylor (((N : ℚ) / (D : ℚ)) / (2 : ℚ) ^ s) p) j := by
  rw [integer_dyadic_squares_eq, integer_taylor_record_eq,
    integer_taylor_eq N (D * 2 ^ s) p
      (Nat.mul_pos hD (Nat.pow_pos (by decide)))]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div]

/-- G56: every actual raw phase prefix and the final generated phase agree
with the existing rational phase algorithm. -/
theorem raw_generated_phase_prefix_and_final :
  ∀ (A Ω T E Z : BinaryRationalInput),
    let r := (computedRawSchedule A Ω T E Z).value
    let θ := rationalCoefficientFrequency A.value Ω.value T.value E.value * T.value
    let s := r.phaseScale
    let p := r.phasePrecision
    0 < r.phaseArgument.den ∧
    (∀ j : ℕ,
      QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
        (rawGeneratedPhasePrefix A Ω T E Z j) =
      QuantumAlgorithmResearch.DenseHistory.dyadicPhaseSquares p
        (QuantumAlgorithmResearch.DenseHistory.rationalPhaseTaylor
          (θ / (2 : ℚ)^s) p) j) ∧
    QuantumAlgorithmResearch.DenseHistory.integerDyadicValue p
      (rawGeneratedPhasePrefix A Ω T E Z s) =
        rationalGeneratedPhase A.value Ω.value T.value E.value := by
  intro A Ω T E Z
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let θ := rationalCoefficientFrequency A.value Ω.value T.value E.value * T.value
  obtain ⟨hvalid, _, _, _, _, _, _, harg, hs, hp, _⟩ :=
    raw_generated_schedule_semantics A Ω T E Z
  change ∀ x ∈ r.fractions, x.Valid at hvalid
  change r.phaseArgument.value = θ at harg
  change r.phaseScale = rationalCoefficientPhaseScale A.value Ω.value T.value E.value at hs
  change r.phasePrecision = rationalCoefficientPhasePrecision A.value Ω.value T.value E.value at hp
  have hden : 0 < r.phaseArgument.den :=
    hvalid r.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hD : 0 < r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr hden.ne'
  have hDint : (r.phaseArgument.den.natAbs : ℤ) = r.phaseArgument.den := by
    rw [Int.natCast_natAbs, abs_of_pos hden]
  have hDq : (r.phaseArgument.den.natAbs : ℚ) = (r.phaseArgument.den : ℚ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hDint
    simpa only [Int.cast_natCast] using hcast
  have harg' : (r.phaseArgument.num : ℚ) / (r.phaseArgument.den.natAbs : ℚ) = θ := by
    rw [hDq]
    exact harg
  have hprefix (j : ℕ) :
      integerDyadicValue r.phasePrecision (rawGeneratedPhasePrefix A Ω T E Z j) =
        dyadicPhaseSquares r.phasePrecision
          (rationalPhaseTaylor (θ / (2 : ℚ)^r.phaseScale) r.phasePrecision) j := by
    change integerDyadicValue r.phasePrecision
      (integerDyadicSquares (2 ^ r.phasePrecision)
        (integerHornerRound (2 ^ r.phasePrecision)
          (integerTaylorRecord r.phaseArgument.num
            (r.phaseArgument.den.natAbs * 2 ^ r.phaseScale) r.phasePrecision)) j) = _
    simpa only [harg'] using raw_integer_phase_prefix r.phaseArgument.num
      r.phaseArgument.den.natAbs r.phaseScale r.phasePrecision j hD
  refine ⟨hden, hprefix, ?_⟩
  rw [hprefix r.phaseScale]
  change rationalPhaseApprox θ r.phaseScale r.phasePrecision = _
  rw [hs, hp]
  rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling
