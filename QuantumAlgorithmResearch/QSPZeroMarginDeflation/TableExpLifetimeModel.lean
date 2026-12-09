import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpSplitLifetimeModel
set_option backward.isDefEq.respectTransparency false
/-! Actual full live exponentials supply every stored twiddle. The observed
maximum covers exp child calls only, not pi/angle/finish or table-wide heap.
The same children supply every numerical value and the entire old scan ledger. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianTableFullExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianPrimitiveLiveRun (GaussianScanResult GaussianCountedExpResult) :=
  let r := gaussianIntegerExpLive a x B b
  ⟨⟨r.previous.previous.value, r.previous.previous.charge + r.previous.extraCharge⟩, r.peak⟩

def gaussianTableExpEntry (pi : GaussianLogFraction) (b level j : ℕ) :
    GaussianExpScalarExtension (GaussianScanResult GaussianDyadicScalar) :=
  let p := gaussianScanNatAdd b 4
  let angle := gaussianScanPhaseAngle pi p.value level j
  let exp := gaussianTableFullExp p.value (0, angle.value) 8 p.value
  let finish := gaussianScanPhaseFinish p.value b exp.previous.value.value
  let previous : GaussianScanResult GaussianDyadicScalar :=
    ⟨finish.value, p.charge + angle.charge + exp.previous.charge + finish.charge +
      8 * (b.size + level.size + j.size + finish.value.1.natAbs.size + finish.value.2.natAbs.size + 8)⟩
  ⟨previous, exp.peak⟩

/-- The paid count controls the actual vector, whose entries are live results. -/
def gaussianTableExpRow (pi : GaussianLogFraction) (b level : ℕ) :
    GaussianExpScalarExtension (GaussianScanResult (Array GaussianDyadicScalar)) :=
  let count := gaussianScanNatPow2 level
  let entries := Vector.ofFn (fun j : Fin count.value => gaussianTableExpEntry pi b level j.val)
  let previous : GaussianScanResult (Array GaussianDyadicScalar) :=
    ⟨(entries.map (fun r => r.previous.value)).toArray,
      count.charge + 8 * (b.size + level.size + count.value.size + 8) +
      ∑ j : Fin count.value, (entries[j.val].previous.charge +
        8 * (j.val.size + entries[j.val].previous.value.1.natAbs.size +
          entries[j.val].previous.value.2.natAbs.size + 8))⟩
  ⟨previous, Finset.univ.sup (fun j : Fin count.value => entries[j.val].expScalarPeak)⟩

/-- One shared pi feeds all rows, even though the zero-level table has no exp. -/
def gaussianTableExpStorage (b k : ℕ) :
    GaussianExpScalarExtension (GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k))) :=
  let p := gaussianScanNatAdd b 4
  let pi := gaussianScanPi p.value
  let rows := Vector.ofFn (fun l : Fin k => gaussianTableExpRow pi.value.value b l.val)
  let previous : GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k)) :=
    ⟨⟨rows.map (fun r => r.previous.value), pi.charge⟩,
      p.charge + 8 * (b.size + k.size + k + 8) +
      ∑ l : Fin k, (rows[l.val].previous.charge + 8 * (k.size + l.val.size + 8))⟩
  ⟨previous, Finset.univ.sup (fun l : Fin k => rows[l.val].expScalarPeak)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
