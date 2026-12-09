import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalPointModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel
set_option backward.isDefEq.respectTransparency false
/-! Prepare the original denominator once, but first put the query numerator
at a target-controlled precision. The short-shift source conversion reads the
encoded input exponent without writing its enormous power of two. The exact
original input continues to drive the denominator builder. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def compactRationalPointPrecision (d u t : ℕ) : GaussianScanResult ℕ :=
  let d1 := gaussianScanNatAdd d 1
  let m := gaussianScanNatSize d1.value
  let u1 := gaussianScanNatAdd u 1
  let g := gaussianScanNatHalf u1.value
  let tg := gaussianScanNatAdd t g.value
  let tgm := gaussianScanNatAdd tg.value m.value
  let b := gaussianScanNatAdd tgm.value 6
  ⟨b.value,d1.charge+m.charge+u1.charge+g.charge+tg.charge+tgm.charge+b.charge+
    32+4*(b.value.size+1)⟩

structure CompactRationalPointPrepared (d u : ℕ) where
  original : StrictRationalPointPrepared d u
  precisionPlan : GaussianScanResult ℕ
  source : GaussianScanResult (GaussianDyadicArray d)
  charge : ℕ

def compactRationalPointPrepare (d u t : ℕ) (input : GaussianDyadicArray d) :
    CompactRationalPointPrepared d u :=
  let original := strictRationalPointPrepare d u t input
  let precision := compactRationalPointPrecision d u t
  let r := gaussianBinarySourceArray d precision.value input
  let copy := 8*(precision.value.size+(d+1).size+4)
  let source : GaussianScanResult (GaussianDyadicArray d) :=
    ⟨⟨precision.value,r.values⟩,r.charge+copy⟩
  ⟨original,precision,source,original.charge+precision.charge+source.charge⟩

/-- Only the new finite numerator replaces the query input; the original
prepared denominator and all its execution records are reused. -/
def compactRationalPointQuery {d u : ℕ} (p : CompactRationalPointPrepared d u)
    (z : GaussianIntegerFraction) : StrictRationalPointQuery :=
  strictRationalPointQuery {p.original with input := p.source.value} z

structure CompactRationalPointBatch (d u : ℕ) where
  prepared : CompactRationalPointPrepared d u
  results : List StrictRationalPointQuery
  charge : ℕ

def compactRationalPointBatch (d u t : ℕ) (input : GaussianDyadicArray d)
    (points : List GaussianIntegerFraction) : CompactRationalPointBatch d u :=
  let p := compactRationalPointPrepare d u t input
  let rs := points.map (compactRationalPointQuery p)
  ⟨p,rs,p.charge+(rs.map (fun r => r.charge)).sum⟩

/-- Proof-side envelope of the original denominator call, not an executed oracle. -/
def compactRationalPointA (d u t : ℕ) : ℕ :=
  strictFiniteRetainedA d u (t+2+strictRootSafeGuard u+strictRootSafeGuard u)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
