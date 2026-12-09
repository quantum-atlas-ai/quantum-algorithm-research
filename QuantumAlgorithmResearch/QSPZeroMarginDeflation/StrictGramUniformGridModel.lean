module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A computed zero-floor grid for uniform canonical-factor approximation.
The additional coefficient bits pay the d+1 coefficient aggregation; neither
input rescaling nor a positive floor is part of the executing program. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def strictGramUniformGrid (d u t : ℕ) : ℕ :=
  strictGramDyadicGrid d u (t + (d + 1).size + 2)

noncomputable def strictGramUniformOutput {d : ℕ} (p : Fin (d + 1) → ℂ) (u t : ℕ) : Polynomial ℂ :=
  generalFloorOutput p 0 (strictGramUniformGrid d u t)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
