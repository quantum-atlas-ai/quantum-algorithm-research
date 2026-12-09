import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointModel
set_option backward.isDefEq.respectTransparency false
/-! One paid precision increment reserves error for the supplied finite point.
The target complex point is a specification object, not an execution input
or an oracle. No acquisition of arbitrary real coordinates is claimed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure RationalPointSensitivePrepared (d u : ℕ) where
  target : GaussianScanResult ℕ
  prepared : CompactRationalPointPrepared d u
  charge : ℕ

def rationalPointSensitivePrepare (d u t : ℕ) (input : GaussianDyadicArray d) :
    RationalPointSensitivePrepared d u :=
  let target := gaussianScanNatAdd t 2
  let p := compactRationalPointPrepare d u target.value input
  ⟨target,p,target.charge+p.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
