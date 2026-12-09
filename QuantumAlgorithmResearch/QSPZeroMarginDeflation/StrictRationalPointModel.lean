import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioModel
set_option backward.isDefEq.respectTransparency false
/-! Prepare the finite denominator once, then evaluate any supplied finite
rational points. Neither an unknown Q nor complex/rational evaluation is an
execution input. Only integer kernels and declared scans execute. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure StrictRationalPointPrepared (d u : ℕ) where
  input : GaussianDyadicArray d
  precision : ℕ
  builder : StrictRationalRatioView d u
  charge : ℕ

def strictRationalPointPrepare (d u t : ℕ) (input : GaussianDyadicArray d) :
    StrictRationalPointPrepared d u :=
  let target := gaussianScanNatAdd t 2
  let precision := gaussianScanNatAdd t 3
  let r := strictRationalRatioRun d u target.value input
  ⟨input,precision.value,r,r.charge+target.charge+precision.charge+
    16+4*(target.value.size+precision.value.size+(d+1).size)⟩

structure StrictRationalPointQuery where
  numerator : GaussianScanResult GaussianIntegerFraction
  denominator : GaussianScanResult GaussianIntegerFraction
  quotient : GaussianPointQuotient
  charge : ℕ

def strictRationalPointQuery {d u : ℕ} (p : StrictRationalPointPrepared d u)
    (z : GaussianIntegerFraction) : StrictRationalPointQuery :=
  let a := gaussianPointArrayEval d p.input z
  let b := gaussianPointArrayEval d p.builder.denominator.previous.output z
  let v := gaussianPointDivide p.precision a.value b.value
  ⟨a,b,v,a.charge+b.charge+v.charge⟩

structure StrictRationalPointBatch (d u : ℕ) where
  prepared : StrictRationalPointPrepared d u
  results : List StrictRationalPointQuery
  charge : ℕ

def strictRationalPointBatch (d u t : ℕ) (input : GaussianDyadicArray d)
    (points : List GaussianIntegerFraction) : StrictRationalPointBatch d u :=
  let p := strictRationalPointPrepare d u t input
  let rs := points.map (strictRationalPointQuery p)
  ⟨p,rs,p.charge+(rs.map (fun r => r.charge)).sum⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
