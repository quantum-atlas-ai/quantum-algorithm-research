module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCallModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Scanned direct phases and materialized tables. One Machin fraction is
shared by all entries, including the empty table's setup. Fees describe the
declared arithmetic and indexed array scans, not host time or peak memory. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

/-- Table-specific angle formation: every product, power, cast and quotient
executes through a paid primitive. The supplied fraction is arbitrary. -/
def gaussianScanTableAngle (pi : GaussianLogFraction) (p level j : ℕ) : GaussianScanResult ℤ :=
  let scale := gaussianScanNatPow2 p
  let sc := gaussianScanNatCast scale.value
  let next := gaussianScanNatAdd level 1
  let power := gaussianScanNatPow2 next.value
  let den := gaussianScanNatMul pi.denominator power.value
  let jc := gaussianScanNatCast j
  let twice := gaussianScanIntMul (-2) pi.numerator
  let num := gaussianScanIntMul twice.value jc.value
  let scaled := gaussianScanIntMul sc.value num.value
  let angle := gaussianScanIntDiv scaled.value den.value
  ⟨angle.value, scale.charge + sc.charge + next.charge + power.charge + den.charge +
    jc.charge + twice.charge + num.charge + scaled.charge + angle.charge +
    8 * (p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
      angle.value.natAbs.size + 8)⟩

/-- Two paid comparisons select existing integer words; eight scans cover
their reads and the selected word's copy as well as control. -/
def gaussianScanTableClamp (lo hi n : ℤ) : GaussianScanResult ℤ :=
  ⟨max lo (min hi n), 8 * (lo.natAbs.size + hi.natAbs.size + n.natAbs.size + 4)⟩

/-- Actual exp followed by exact four-bit precision drop and paid clamps.
The old reference phase is never executed alongside this producer. -/
def gaussianScanDirectTwiddle (pi : GaussianLogFraction) (b level j : ℕ) :
    GaussianScanResult GaussianDyadicScalar :=
  let p := gaussianScanNatAdd b 4
  let y := gaussianScanTableAngle pi p.value level j
  let e := gaussianScanIntegerExp p.value (0, y.value) 8 p.value
  let re := gaussianScanIntDiv e.value.value.1 16
  let im := gaussianScanIntDiv e.value.value.2 16
  let scale := gaussianScanNatPow2 b
  let hi := gaussianScanNatCast scale.value
  let lo := gaussianScanIntNeg hi.value
  let left := gaussianScanTableClamp lo.value hi.value re.value
  let right := gaussianScanTableClamp lo.value hi.value im.value
  ⟨(left.value, right.value), p.charge + y.charge + e.charge + re.charge + im.charge +
    scale.charge + hi.charge + lo.charge + left.charge + right.charge +
    8 * (b.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
      e.value.value.1.natAbs.size + e.value.value.2.natAbs.size +
      re.value.natAbs.size + im.value.natAbs.size + 8)⟩

/-- Each stored entry is computed once. Array construction pays index,
fraction reads, value copies and header/length materialization. -/
def gaussianScanDirectRow (pi : GaussianLogFraction) (b level : ℕ) :
    GaussianScanResult (Array GaussianDyadicScalar) :=
  let length := gaussianScanNatPow2 level
  let entries := Vector.ofFn (fun j : Fin length.value => gaussianScanDirectTwiddle pi b level j.val)
  ⟨(entries.map GaussianScanResult.value).toArray,
    length.charge + 64 * (b.size + level.size + length.value.size + 8) +
    ∑ j : Fin length.value, (entries[j.val].charge +
      8 * (j.val.size + level.size + pi.numerator.natAbs.size + pi.denominator.size +
        entries[j.val].value.1.natAbs.size + entries[j.val].value.2.natAbs.size + 8))⟩

structure GaussianScanStoredTable (k : ℕ) where
  table : GaussianFFTStoredTable k
  charge : ℕ

/-- The single pi call is outside the rows and remains paid when k=0. -/
def gaussianScanDirectStorage (b k : ℕ) : GaussianScanStoredTable k :=
  let p := gaussianScanNatAdd b 4
  let pi := gaussianScanIntegerPi p.value
  let rows := Vector.ofFn (fun l : Fin k => gaussianScanDirectRow pi.value b l.val)
  ⟨rows.map GaussianScanResult.value,
    p.charge + pi.charge + 64 * (b.size + k.size + 8) +
    ∑ l : Fin k, (rows[l.val].charge + 8 * (l.val.size + k.size + rows[l.val].value.size.size + 8))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
