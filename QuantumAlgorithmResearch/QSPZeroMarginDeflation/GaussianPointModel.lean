module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Integer-only point arithmetic. The Horner recurrence shares one denominator;
no GCD, rational normalization, real evaluation or unknown factor executes.
Charges describe the listed binary kernels and declared scans, not the host. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

noncomputable def gaussianPointValue (x : GaussianIntegerFraction) : ℂ :=
  (x.numerator.1 : ℂ) / (x.denominator : ℂ) +
    ((x.numerator.2 : ℂ) / (x.denominator : ℂ)) * Complex.I

def gaussianPointWords (x : GaussianIntegerFraction) : ℕ :=
  x.numerator.1.natAbs.size+x.numerator.2.natAbs.size+x.denominator.size+3

def gaussianPointHorner (z : GaussianDyadicScalar) (D : ℕ) :
    List GaussianDyadicScalar → GaussianScanResult GaussianIntegerFraction
  | [] => ⟨⟨(0,0),1⟩,z.1.natAbs.size+z.2.natAbs.size+D.size+8⟩
  | c::cs =>
    let r := gaussianPointHorner z D cs
    let scale := gaussianScanNatMul r.value.denominator D
    let sc := gaussianScanNatCast scale.value
    let mul := gaussianScanComplexMul r.value.numerator z
    let re := gaussianScanIntMul sc.value c.1
    let im := gaussianScanIntMul sc.value c.2
    let x := gaussianScanIntAdd re.value mul.value.1
    let y := gaussianScanIntAdd im.value mul.value.2
    let out : GaussianIntegerFraction := ⟨(x.value,y.value),scale.value⟩
    ⟨out,r.charge+scale.charge+sc.charge+mul.charge+re.charge+im.charge+x.charge+y.charge+
      8*(gaussianPointWords r.value+gaussianPointWords out+c.1.natAbs.size+c.2.natAbs.size+
        z.1.natAbs.size+z.2.natAbs.size+D.size+8)⟩

/-- Coefficients remain in their existing order; the shared input denominator
is written once after the fraction-free Horner evaluation. -/
def gaussianPointArrayEval (d : ℕ) (a : GaussianDyadicArray d) (z : GaussianIntegerFraction) :
    GaussianScanResult GaussianIntegerFraction :=
  let r := gaussianPointHorner z.numerator z.denominator
    (List.ofFn (fun i : Fin (d+1) => a.coefficients[i.val]))
  let scale := gaussianScanNatPow2 a.precision
  let D := gaussianScanNatMul scale.value r.value.denominator
  ⟨⟨r.value.numerator,D.value⟩,r.charge+scale.charge+D.charge+
    8*(a.precision.size+(d+1).size+gaussianPointWords r.value+D.value.size+8)⟩

structure GaussianPointQuotient where
  divisor : ℕ
  value : GaussianDyadicScalar
  charge : ℕ

/-- Cross-multiplication forms the true complex quotient, then two actual
binary divisions round it down. Total at zero; correctness derives positivity. -/
def gaussianPointDivide (b : ℕ) (x y : GaussianIntegerFraction) : GaussianPointQuotient :=
  let neg := gaussianScanIntNeg y.numerator.2
  let mul := gaussianScanComplexMul x.numerator (y.numerator.1,neg.value)
  let rr := gaussianScanIntMul y.numerator.1 y.numerator.1
  let ii := gaussianScanIntMul y.numerator.2 y.numerator.2
  let sq := gaussianScanIntAdd rr.value ii.value
  let nat := gaussianScanIntToNat sq.value
  let div := gaussianScanNatMul x.denominator nat.value
  let p := gaussianScanNatPow2 b
  let scale := gaussianScanNatMul p.value y.denominator
  let sc := gaussianScanNatCast scale.value
  let re := gaussianScanIntMul sc.value mul.value.1
  let im := gaussianScanIntMul sc.value mul.value.2
  let qr := gaussianScanIntDiv re.value div.value
  let qi := gaussianScanIntDiv im.value div.value
  ⟨div.value,(qr.value,qi.value),neg.charge+mul.charge+rr.charge+ii.charge+sq.charge+
    nat.charge+div.charge+p.charge+scale.charge+sc.charge+re.charge+im.charge+qr.charge+qi.charge+
    8*(b.size+gaussianPointWords x+gaussianPointWords y+div.value.size+
      qr.value.natAbs.size+qi.value.natAbs.size+8)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
