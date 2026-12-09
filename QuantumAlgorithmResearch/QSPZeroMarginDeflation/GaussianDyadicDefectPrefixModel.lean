import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStageModel
set_option backward.isDefEq.respectTransparency false
/-! Proof-side partial numeric output slots of a sequential array map. The
allocated logical length header is retained; only initialized integer words
contribute data. This excludes uninitialized capacity and pointer metadata. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianIntPrefixFootprint {n : ℕ} (xs : Vector ℤ n) (limit : ℕ) : ℕ :=
  n.size + 1 + ∑ j : Fin n, if j.val < limit then xs[j.val].natAbs.size + 1 else 0

/-- Measurement of the same input and live defect calls as the R58 stage.
It is an audit specification, not an extra producer run at runtime. -/
def gaussianDefectStagePrefix (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) (limit : ℕ) : ℕ :=
  let w := (gaussianOuterSetupScan p).value
  let table := (gaussianScanFFTStorage p.first p.k).previous.previous
  let padded := (gaussianBoundaryPad d w.count source).values.cast w.count_eq
  let first := gaussianFFTPrimitiveLivePositive w.firstDen p.k table padded
  let setup := gaussianBinaryDefectSetup p.first p.s
  let runs := first.previous.previous.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
  gaussianIntPrefixFootprint (runs.map (fun r => r.previous.value)) limit

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
