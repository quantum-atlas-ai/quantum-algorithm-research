module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Computed sampling for separate dyadic input margin and coefficient accuracy.
The grid uses only Nat arithmetic. The output remains the exact-arithmetic
original eta=0 Fourier program, not a finite-bit implementation or paid plan. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- u encodes a promised margin 2^-u; t independently encodes error 2^-t. -/
def strictGramDyadicGrid (d u t : ℕ) : ℕ :=
  18 + (d + 1).size + (u + 2) / 2 + (3 * (d + 1).size + u + t + 5).size

/-- No rescaling and no new floor: only the grid is supplied by the selector. -/
noncomputable def strictGramDyadicOutput {d : ℕ} (p : Fin (d + 1) → ℂ) (u t : ℕ) : Polynomial ℂ :=
  generalFloorOutput p 0 (strictGramDyadicGrid d u t)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
