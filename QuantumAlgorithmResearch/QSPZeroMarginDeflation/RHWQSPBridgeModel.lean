import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceModel
set_option backward.isDefEq.respectTransparency false
/-! Problem-specific canonical-reference phases and target selection.
The source Eq1/2 model is in Papers; public FQNs and definitions are unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Qatlib Polynomial Matrix

noncomputable def rhwQSPBridgeActualPhases (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ) (k : ℕ) : ℝ :=
  (rhwActualNLFTAngles d β R).getD (d+k) 0

/-- Extra accuracy sufficient for all 2*d+1 phase factors in the operator. -/
def rhwQSPBridgeTarget (d s : ℕ) : ℕ := s+(2*d+1).size

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
