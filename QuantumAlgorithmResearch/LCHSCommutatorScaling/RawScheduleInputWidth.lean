import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
/-! Exact magnitude widths at the binary-input representation boundary.
These equalities count data bits; no parsing or conversion time is inferred. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

theorem binary_input_fraction_widths (x : BinaryRationalInput) :
    (binaryInputFraction x).num.natAbs.size = x.numerator.abs.natSize ∧
    (binaryInputFraction x).den.natAbs.size = x.denominator.natSize := by
  constructor
  · simp only [binaryInputFraction, Num.natSize_to_nat, ZNum.abs_to_nat]
  · simp only [binaryInputFraction, PosNum.natSize_to_nat]
    calc
      _ = (((x.denominator : ℕ) : ℤ).natAbs).size :=
        congrArg (fun z : ℤ => z.natAbs.size) (PosNum.to_nat_to_int x.denominator).symm
      _ = _ := rfl

theorem binary_input_fraction_width_le (x : BinaryRationalInput) :
    (binaryInputFraction x).width ≤ x.bits := by
  unfold RawScheduleFraction.width BinaryRationalInput.bits
  rw [(binary_input_fraction_widths x).1, (binary_input_fraction_widths x).2]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
