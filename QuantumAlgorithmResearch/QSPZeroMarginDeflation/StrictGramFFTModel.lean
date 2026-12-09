module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFTModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Budgets for the unchanged original-input, ZERO-floor Fourier program.
The promised strict input margin δ and requested coefficient error ε are
independent. No rescaled input, supplied factor or tail oracle is introduced.
These real formulas describe sufficient sampling, not a bit-costed selector. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Envelope at the strict-margin annulus, for the actual eta=0 logarithm. -/
def strictGramFFTLogBound {d : ℕ} (p : Fin (d + 1) → ℂ) (δ : ℝ) : ℝ :=
  gramCauchyAnnulusLogBound p δ

/-- Actual signed Fourier coefficients of the original zero-floor profile. -/
def strictGramFFTFourier {d : ℕ} (p : Fin (d + 1) → ℂ) (n : ℤ) : ℂ :=
  gramCauchyAnnulusFourier p 0 n

/-- Same alias majorant; its radius uses promised margin, not added floor. -/
def strictGramFFTErrorBound (d : ℕ) (M δ : ℝ) (k : ℕ) : ℝ :=
  gramCauchyFFTErrorBound d M δ k

/-- Sufficient dyadic samples for a separate canonical coefficient target. -/
def strictGramFFTSampleBound (d : ℕ) (M δ ε : ℝ) : ℝ :=
  65536 * (d : ℝ) / Real.sqrt δ *
    (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / (δ * ε)))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
