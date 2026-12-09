import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
/-! A rational magnitude/gap envelope for every computed precision schedule.
Input encoding length remains separate: bounded magnitude does not bound the
numerator or denominator representation length of an arbitrary rational. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def rationalParameterEnvelope (a ω t ε ζ : ℚ) : ℚ :=
  2 + |a| + |ω| + |t| + 1 / ε + 1 / (ω ^ 2 - a ^ 2) + 1 / ζ

end QuantumAlgorithmResearch.LCHSCommutatorScaling
