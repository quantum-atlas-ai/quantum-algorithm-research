module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicComplexLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwiseModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The non-FFT defect core consumes live radix products. Only scalar data,
radix frames and retained product records are measured; array context and
power/setup generation remain separate from this local primitive scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianDefectLivePeak (inputs re im sum scaled output p1 p2 p3 : ℕ) : ℕ :=
  max (inputs + p1) (max (inputs + re + p2)
    (max (inputs + re + im + sum + p3) (inputs + re + im + sum + scaled + output)))

def gaussianDefectCoreLive (scale dc : ℤ) (x : GaussianDyadicScalar) :
    GaussianPrimitiveLiveRun GaussianSourceScalarRun :=
  let re := gaussianSignedMulLive x.1 x.1
  let im := gaussianSignedMulLive x.2 x.2
  let sum := re.previous.value + im.previous.value
  let scaled := gaussianSignedMulLive scale sum
  let value := dc - scaled.previous.value
  let previous : GaussianSourceScalarRun := ⟨value,
    re.previous.charge + im.previous.charge + scaled.previous.charge +
      2 * (max re.previous.value.natAbs.size im.previous.value.natAbs.size + 1) +
      2 * (max dc.natAbs.size scaled.previous.value.natAbs.size + 1) + value.natAbs.size + 1⟩
  let inputs := scale.natAbs.size + dc.natAbs.size + x.1.natAbs.size + x.2.natAbs.size + 8
  ⟨previous, gaussianDefectLivePeak inputs (gaussianMulResultWords re.previous)
    (gaussianMulResultWords im.previous) (sum.natAbs.size + 1) (gaussianMulResultWords scaled.previous)
    (value.natAbs.size + 1) re.peak im.peak scaled.peak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
