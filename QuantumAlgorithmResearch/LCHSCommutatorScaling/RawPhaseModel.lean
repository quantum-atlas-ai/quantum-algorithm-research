import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleModel
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
set_option backward.isDefEq.respectTransparency false
/-! The actual unnormalized phase fraction feeds the existing integer Horner
and rounded-squaring backend. No canonical numerator, denominator, or GCD is
computed at this boundary. Integer arithmetic and control costs remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

def rawGeneratedPhasePrefix (A Ω T E Z : BinaryRationalInput) (j : ℕ) : ℤ × ℤ :=
  let r := (computedRawSchedule A Ω T E Z).value
  integerDyadicSquares (2^r.phasePrecision)
    (integerHornerRound (2^r.phasePrecision)
      (integerTaylorRecord r.phaseArgument.num
        (r.phaseArgument.den.natAbs * 2^r.phaseScale) r.phasePrecision)) j

end QuantumAlgorithmResearch.LCHSCommutatorScaling
