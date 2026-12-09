module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulusModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianLogModel
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Quantitative budgets for the unchanged original-input Fourier producer.
These total real formulas are analysis budgets, not a new grid selector or a
finite numerical program. Later statements derive their hypotheses from the
literal input. No unknown outer factor or Fourier-tail oracle is an input. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The same actual-log alias majorant at the R68 radius and this dyadic grid. -/
def gramCauchyFFTErrorBound (d : ℕ) (M η : ℝ) (k : ℕ) : ℝ :=
  4 * (Real.log (2 / (η / M)) + Real.pi / 2) /
    ((gramCauchyAnnulusRadius d η - 1) * gramCauchyAnnulusRadius d η ^ (2 ^ k / 2))

/-- An explicit real sample bound; mass occurs only under the logarithm. -/
def gramCauchyFFTSampleBound (d : ℕ) (M η : ℝ) : ℝ :=
  65536 * (d : ℝ) / Real.sqrt η * (1 + Real.log ((d + 1 : ℕ) * M / η))

/-- Reparametrizing the floor as ε/2 gives the original residual tolerance. -/
def gramCauchyFFTTargetSampleBound (d : ℕ) (M ε : ℝ) : ℝ :=
  131072 * (d : ℝ) / Real.sqrt ε * (1 + Real.log (2 * (d + 1 : ℕ) * M / ε))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
