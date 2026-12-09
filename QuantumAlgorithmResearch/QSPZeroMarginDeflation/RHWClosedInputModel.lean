import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Target-dependent dyadic amplitude regularization of the original finite
real-even input. The original response remains the comparison target; this is
not an exact complementary-factor or root-preservation construction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def rhwClosedScaleWords {n : ℕ} (v : ℕ) (w : Vector ℤ n) : Vector ℤ n :=
  w.map (fun z => ((2:ℤ)^v-1)*z)

/-- Real observation of the same exact integer coefficient rescaling. -/
noncomputable def rhwClosedScaleValue (v : ℕ) : ℝ := 1-1/(2:ℝ)^v

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
