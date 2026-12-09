module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RegularizedModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Original-input regularized profile FFT output

The normalization mass and rational normalized coefficient vector are computed
from the actual DC-updated output, not supplied as a certificate. Their rational
operations are outside the already certified coefficient-preparation ledger.
The FFT and final square root remain exact analytic/complex primitives, so this
model makes no finite-bit or total-cost claim.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def regularizedProfileMass {n : ℕ} (p : Fin (n + 2) → ℚ) (η : ℚ) : ℚ :=
  let v := (regularizedConvexCoefficientsRun p η).value
  v 0 + 2 * ∑ l : Fin (n + 1), if l.val = 0 then 0 else v l

def regularizedNormalizedCoefficients {n : ℕ} (p : Fin (n + 2) → ℚ) (η : ℚ) :
    Fin (n + 1) → ℚ :=
  fun l => (regularizedConvexCoefficientsRun p η).value l / regularizedProfileMass p η

noncomputable section
open Polynomial

/-- One specified output: restore the computed mass scale, then preserve the
located root by multiplying by `1-X`. The original input polynomial is unchanged. -/
def regularizedFFTOutput {n : ℕ} (p : Fin (n + 2) → ℚ) (η : ℚ) (k : ℕ) : Polynomial ℂ :=
  (1 - X) * (C ((Real.sqrt (regularizedProfileMass p η : ℝ) : ℝ) : ℂ) *
    profileFourierOutput (fun l => (regularizedNormalizedCoefficients p η l : ℝ)) k)

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
