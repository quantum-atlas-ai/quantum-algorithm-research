import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprintModel
set_option backward.isDefEq.respectTransparency false
/-! Post-pi table generation: live angle arithmetic, the actual four-bit
precision drop, clipping, exp and completed numerical result slots. Prefixes
are conservatively bounded by the full returned data. Pi generation, observer
metadata, declared scan-internal scratch and host allocation are excluded. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def tableGenerationWord (x : ℤ) : ℕ := x.natAbs.size + 1

def tableGenerationPairWords (x : GaussianDyadicScalar) : ℕ :=
  tableGenerationWord x.1 + tableGenerationWord x.2

def tableGenerationAngle (pi : GaussianLogFraction) (p level j : ℕ) :
    GaussianPrimitiveLiveRun (GaussianScanResult ℤ) :=
  let index := gaussianScanNatAdd level 1
  let low := gaussianScanNatPow2 index.value
  let high := gaussianScanNatPow2 p
  let den := gaussianScanNatMulLive pi.denominator low.value
  let jc := gaussianScanNatCast j
  let hc := gaussianScanNatCast high.value
  let twice := gaussianScanIntMulLive (-2) pi.numerator
  let num := gaussianScanIntMulLive twice.previous.value jc.value
  let scaled := gaussianScanIntMulLive hc.value num.previous.value
  let quotient := gaussianScanIntDivLive scaled.previous.value den.previous.value
  let previous : GaussianScanResult ℤ :=
    ⟨quotient.previous.value, index.charge + low.charge + high.charge + den.previous.charge + jc.charge + hc.charge +
      twice.previous.charge + num.previous.charge + scaled.previous.charge + quotient.previous.charge +
      8 * (p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + quotient.previous.value.natAbs.size + 8)⟩
  let nodes := [(index.value.size + 1, index.value.size + 1),
    (low.value.size + 1, low.value.size + 1), (high.value.size + 1, high.value.size + 1),
    (den.previous.value.size + 1, den.peak),
    (tableGenerationWord jc.value, tableGenerationWord jc.value),
    (tableGenerationWord hc.value, tableGenerationWord hc.value),
    (tableGenerationWord twice.previous.value, twice.peak), (tableGenerationWord num.previous.value, num.peak),
    (tableGenerationWord scaled.previous.value, scaled.peak), (tableGenerationWord quotient.previous.value, quotient.peak)]
  let output := tableGenerationWord previous.value
  ⟨previous, p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + 8 +
    gaussianNumericSequencePeak (nodes ++ [(output, output)])⟩

/-- The exact table conversion e=b+4 never takes the upward branch. -/
def tableGenerationDropFour (b : ℕ) (n : ℤ) : GaussianPrimitiveLiveRun GaussianSourceScalarRun :=
  let base := 8 * (n.natAbs.size + (b + 4).size + b.size + b + 2)
  let inputs := n.natAbs.size + (b + 4).size + b.size + 16
  if n.natAbs.size ≤ 4 then
    let out : ℤ := if n < 0 then -1 else 0
    ⟨⟨out, base + 2⟩, inputs + tableGenerationWord out⟩
  else
    let r := gaussianSignedDivisionLive n 16
    let previous : GaussianSourceScalarRun := ⟨r.previous.value.quotient, base + 5 + r.previous.charge⟩
    ⟨previous, inputs + max r.peak (2 * tableGenerationWord previous.value + 8)⟩

def tableGenerationClip (lo hi n : ℤ) : GaussianPrimitiveLiveRun (GaussianScanResult ℤ) :=
  let upper := min hi n
  let out := max lo upper
  ⟨⟨out, 4 * (hi.natAbs.size + n.natAbs.size + 2) + 4 * (lo.natAbs.size + upper.natAbs.size + 2)⟩,
    tableGenerationWord lo + tableGenerationWord hi + tableGenerationWord n +
      tableGenerationWord upper + 2 * tableGenerationWord out + 4⟩

def tableGenerationClamp (b : ℕ) (x : GaussianDyadicScalar) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianDyadicScalar) :=
  let power := gaussianScanNatPow2 b
  let hi := gaussianScanNatCast power.value
  let lo := gaussianScanIntNeg hi.value
  let re := tableGenerationClip lo.value hi.value x.1
  let im := tableGenerationClip lo.value hi.value x.2
  let previous : GaussianScanResult GaussianDyadicScalar :=
    ⟨(re.previous.value, im.previous.value), power.charge + hi.charge + lo.charge + re.previous.charge + im.previous.charge +
      8 * (b.size + x.1.natAbs.size + x.2.natAbs.size + re.previous.value.natAbs.size + im.previous.value.natAbs.size + 8)⟩
  let out := tableGenerationPairWords previous.value
  ⟨previous, b.size + tableGenerationPairWords x + power.value.size +
    tableGenerationWord hi.value + tableGenerationWord lo.value + 8 +
      max re.peak (tableGenerationWord re.previous.value + max im.peak out)⟩

def tableGenerationFinish (b : ℕ) (x : GaussianDyadicScalar) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianDyadicScalar) :=
  let re := tableGenerationDropFour b x.1
  let im := tableGenerationDropFour b x.2
  let clip := tableGenerationClamp b (re.previous.value, im.previous.value)
  let previous : GaussianScanResult GaussianDyadicScalar :=
    ⟨clip.previous.value, re.previous.charge + im.previous.charge + clip.previous.charge⟩
  let out := tableGenerationPairWords previous.value
  ⟨previous, b.size + tableGenerationPairWords x + 8 +
    max re.peak (tableGenerationWord re.previous.value +
      max im.peak (tableGenerationWord im.previous.value +
        max clip.peak (2 * out)))⟩

/-- Same actual angle, exp and finish; completed results remain through copy. -/
def tableGenerationEntry (pi : GaussianLogFraction) (b level j : ℕ) :
    GaussianPrimitiveLiveRun (GaussianExpScalarExtension (GaussianScanResult GaussianDyadicScalar)) :=
  let p := gaussianScanNatAdd b 4
  let angle := tableGenerationAngle pi p.value level j
  let exp := gaussianTableFullExp p.value (0, angle.previous.value) 8 p.value
  let finish := tableGenerationFinish b exp.previous.value.value
  let old : GaussianScanResult GaussianDyadicScalar :=
    ⟨finish.previous.value, p.charge + angle.previous.charge + exp.previous.charge + finish.previous.charge +
      8 * (b.size + level.size + j.size + finish.previous.value.1.natAbs.size + finish.previous.value.2.natAbs.size + 8)⟩
  let inputs := b.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + p.value.size + 8
  let out := tableGenerationPairWords old.value
  ⟨⟨old, exp.peak⟩, inputs + max angle.peak (tableGenerationWord angle.previous.value +
    max exp.peak (gaussianExpResultWords exp.previous.value + max finish.peak out))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
