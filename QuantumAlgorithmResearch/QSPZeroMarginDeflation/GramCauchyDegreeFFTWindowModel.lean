import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprintModel
set_option backward.isDefEq.respectTransparency false
/-! Logical numeric residency during the declared FFT windows, not whole-run
heap/allocator/control/nonlinear-phase peak. One actual prior execution and all
its fields remain available; these observer sums do not replace its data. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GramCauchyDegreeFFTWindowView (α : Type) where
  previous : α
  contextResident : ℕ
  windowResident : ℕ
  selectedCharge : ℕ

/-- Wrap exactly one paid prepared run. Original encoded data is counted once;
context, active FFT primitive and seven setup words keep their declared scopes.
The selected fee still omits other retained counters and metric evaluation. -/
def gramCauchyDegreeFFTWindowRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let previous := gramCauchyDegreePreparedRun d t input
  let raw := previous.2.2
  let encoded := input.precision.size + gaussianVectorFootprint input.coefficients
  let stages := raw.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let fee := previous.1.charge + previous.2.1.charge + raw.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge
  (⟨previous, encoded + raw.previous.previous.fftContextPeak,
    encoded + raw.fftSetupWordPeak, fee⟩ : GramCauchyDegreeFFTWindowView _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
