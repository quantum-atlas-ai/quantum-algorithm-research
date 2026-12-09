import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupModel
set_option backward.isDefEq.respectTransparency false
/-! R60: eight actual paid calls return the complete old setup execution.
Numeric word slots retain the six read inputs, literal 2, every completed call
result including twice, and the seven-word record copy. The max of these
prefixes is a conservative numerical-generation envelope, not host memory.
Primitive internal scratch, the unread p.v/p.exponent and caller record,
fee/peak metadata, global pointers and allocator capacities are outside. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- A numeric word occupies its magnitude bits and one declared slot tag. -/
def gaussianOuterSetupWord (x : ℕ) : ℕ := x.size + 1

/-- Exactly the six input fields read by the R45 setup. -/
def gaussianOuterSetupInputWords (p : GaussianParameterValues) : ℕ :=
  gaussianOuterSetupWord p.k + gaussianOuterSetupWord p.s +
    gaussianOuterSetupWord p.first + gaussianOuterSetupWord p.log +
    gaussianOuterSetupWord p.half + gaussianOuterSetupWord p.last

/-- The seven copied output words; the shape proof is erased. -/
def gaussianOuterSetupOutputWords {k : ℕ} (w : GaussianOuterSetupValues k) : ℕ :=
  gaussianOuterSetupWord w.count + gaussianOuterSetupWord w.firstDen +
    gaussianOuterSetupWord w.logDen + gaussianOuterSetupWord w.halfDen +
    gaussianOuterSetupWord w.lastDen + gaussianOuterSetupWord w.logScale +
    gaussianOuterSetupWord w.splitBound

structure GaussianOuterSetupLifetimeRun (k : ℕ) where
  previous : GaussianScanResult (GaussianOuterSetupValues k)
  stages : List ℕ
  peak : ℕ

/-- Neither the old setup nor its reference supplies a value. The same eight
paid results determine all old fields and charges, as well as observed prefixes.
Retain locals through record construction; then release them on return. -/
def gaussianOuterSetupLifetime (p : GaussianParameterValues) : GaussianOuterSetupLifetimeRun p.k :=
  let n := gaussianScanNatPow2 p.k
  let first := gaussianScanNatPow2 p.first
  let log := gaussianScanNatPow2 p.log
  let half := gaussianScanNatPow2 p.half
  let last := gaussianScanNatPow2 p.last
  let twice := gaussianScanNatAdd p.first p.first
  let scale := gaussianScanNatAdd twice.value p.s
  let bound := gaussianScanNatAdd p.s 2
  let out : GaussianOuterSetupValues p.k :=
    ⟨n.value, first.value, log.value, half.value, last.value, scale.value, bound.value,
      gaussian_scan_pow2_value p.k⟩
  let old : GaussianScanResult (GaussianOuterSetupValues p.k) :=
    ⟨out, n.charge + first.charge + log.charge + half.charge + last.charge + twice.charge +
      scale.charge + bound.charge + 4 * 8 + 32 + gaussianOuterSetupCopyCharge p out⟩
  let base := gaussianOuterSetupInputWords p + gaussianOuterSetupWord 2
  let r1 := base + gaussianOuterSetupWord n.value
  let r2 := r1 + gaussianOuterSetupWord first.value
  let r3 := r2 + gaussianOuterSetupWord log.value
  let r4 := r3 + gaussianOuterSetupWord half.value
  let r5 := r4 + gaussianOuterSetupWord last.value
  let r6 := r5 + gaussianOuterSetupWord twice.value
  let r7 := r6 + gaussianOuterSetupWord scale.value
  let r8 := r7 + gaussianOuterSetupWord bound.value
  let copied := r8 + gaussianOuterSetupOutputWords out
  let stages := [base, r1, r2, r3, r4, r5, r6, r7, r8, copied]
  ⟨old, stages, stages.foldl max 0⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
