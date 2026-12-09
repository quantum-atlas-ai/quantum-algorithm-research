module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Paid clipping and split assembly. Comparisons use declared linear scans;
products and precision conversion execute the existing binary primitives.
No exp/pi is recomputed. Fee metadata and host storage are outside scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Two signed comparisons and copies, each charged at the operand widths. -/
def gaussianScanClip (lo hi n : ℤ) : GaussianScanResult ℤ :=
  let upper := min hi n
  let out := max lo upper
  ⟨out, 4 * (hi.natAbs.size + n.natAbs.size + 2) +
    4 * (lo.natAbs.size + upper.natAbs.size + 2)⟩

/-- One written clipping threshold shared by both components. -/
def gaussianScanClampPair (b : ℕ) (x : GaussianDyadicScalar) : GaussianScanResult GaussianDyadicScalar :=
  let power := gaussianScanNatPow2 b
  let hi := gaussianScanNatCast power.value
  let lo := gaussianScanIntNeg hi.value
  let re := gaussianScanClip lo.value hi.value x.1
  let im := gaussianScanClip lo.value hi.value x.2
  ⟨(re.value, im.value), power.charge + hi.charge + lo.charge + re.charge + im.charge +
    8 * (b.size + x.1.natAbs.size + x.2.natAbs.size + re.value.natAbs.size + im.value.natAbs.size + 8)⟩

/-- Both downward/upward conversions are real binary-source executions. -/
def gaussianScanPhaseFinish (e b : ℕ) (x : GaussianDyadicScalar) : GaussianScanResult GaussianDyadicScalar :=
  let re := gaussianBinarySourceScalar e b x.1
  let im := gaussianBinarySourceScalar e b x.2
  let clip := gaussianScanClampPair b (re.value, im.value)
  ⟨clip.value, re.charge + im.charge + clip.charge⟩

/-- Phase finishing, four binary products, and two final precision conversions.
The local p+3 and 2p parameters and returned pair copy are also paid. -/
def gaussianScanSplitAssembly (p b : ℕ) (real phase : GaussianDyadicScalar) :
    GaussianScanResult GaussianDyadicScalar :=
  let e := gaussianScanNatAdd p 3
  let twice := gaussianScanNatAdd p p
  let finished := gaussianScanPhaseFinish e.value p phase
  let product := gaussianScanComplexMul real finished.value
  let re := gaussianBinarySourceScalar twice.value b product.value.1
  let im := gaussianBinarySourceScalar twice.value b product.value.2
  ⟨(re.value, im.value), e.charge + twice.charge + finished.charge + product.charge + re.charge + im.charge +
    8 * (p.size + b.size + real.1.natAbs.size + real.2.natAbs.size +
      phase.1.natAbs.size + phase.2.natAbs.size + re.value.natAbs.size + im.value.natAbs.size + 8)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
