import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpStageModel
set_option backward.isDefEq.respectTransparency false
/-! One paid degree plan supplies the full live-exp execution. The same fourth
array is extracted and sealed. All prepared fees and window observations are
retained, but the selected fee below counts only plan/source/setup/FFT plus
extraction and sealing, not every retained nonlinear or control fee. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gramCauchyDegreeExpPreparedRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let plan := gramCauchyDegreePlan d t
  let source := gaussianBinarySourceArray d plan.value.first input
  let run := generalFloorPreparedExpStageRun d plan.value source.values
  (plan, source, run)

/-- Structural view only: it does not run an older producer to recover fields. -/
def gramCauchyDegreeExpSetupView (d t : ℕ) (input : GaussianDyadicArray d) :=
  let r := gramCauchyDegreeExpPreparedRun d t input
  (r.1, r.2.1, r.2.2.previous.previous.previous.previous)

def gramCauchyDegreeExpStages (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianFFTControlStages d (gramCauchyDegreePlan d t).value.k :=
  let r := gramCauchyDegreeExpSetupView d t input
  r.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages

/-- The output is materialized from this execution's fourth array, not a
coefficient closure or an independently evaluated reference output. -/
def gramCauchyDegreeExpOutputRun (d t : ℕ) (input : GaussianDyadicArray d) :=
  let r := gramCauchyDegreeExpPreparedRun d t input
  let view := r.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  let out := gaussianBinaryExtract d r.1.value.k r.1.value.exponent stages.fourth.binary.run.values
  let sealed := gaussianBoundarySeal out.output
  (r, out, sealed)

/-- Plan, source, setup and four FFTs, then actual extraction and header fees.
The complete other fee fields remain available in the returned prepared record. -/
def gramCauchyDegreeExpSelectedCharge (d t : ℕ) (input : GaussianDyadicArray d) : ℕ :=
  let r := gramCauchyDegreeExpOutputRun d t input
  let prep := r.1
  let view := prep.2.2.previous.previous.previous.previous
  let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
  prep.1.charge + prep.2.1.charge + view.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge + r.2.1.charge + r.2.2.charge

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
