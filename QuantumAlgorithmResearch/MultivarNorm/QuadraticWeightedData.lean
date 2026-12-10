module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialData
/-! # Physical attainer data for arbitrary complex mixed coefficients -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
noncomputable section

/-- The source's three-dimensional family, including a zero normalized row. -/
def quadraticWeightedFamily (r s : ℝ) (lam mu : ℂ) :
    Bool → Matrix (Fin 3) (Fin 3) ℂ
  | false => !![0, (r : ℂ) * star (quadraticUnitPhase lam), 0;
      0, 0, 0; ((Real.sqrt 3 / 2 : ℝ) : ℂ) * star (quadraticUnitPhase mu), 0, 0]
  | true => !![0, 0, ((s / 2 : ℝ) : ℂ); 1/2, 0, 0; 0, 0, 0]

/-- The two source branches share Fin 3; division at zero leaves a physical family. -/
def quadraticWeightedTuple (lam mu : ℂ) : Bool → Matrix (Fin 3) (Fin 3) ℂ :=
  if ‖mu‖ ≤ 2 * ‖lam‖ then
    let L := Real.sqrt (4 * ‖lam‖^2 + 3 * ‖mu‖^2)
    quadraticWeightedFamily (2 * ‖lam‖ / L) (Real.sqrt 3 * ‖mu‖ / L) lam mu
  else fun j => if j then !![0, 1/2, 0; 0, 0, 0; 0, 0, 0]
    else !![0, 0, 0; star (quadraticUnitPhase mu), 0, 0; 0, 0, 0]

end
end QuantumAlgorithmResearch.MultivarNorm
