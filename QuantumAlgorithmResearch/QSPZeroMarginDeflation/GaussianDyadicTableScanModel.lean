import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableEntryScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlPipelineModel
set_option backward.isDefEq.respectTransparency false
/-! Materialized paid entries use the same shared pi as the prior table.
Array headers, routing and scalar-pair copies use the declared indexed scan model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- The paid length word controls the actual entry vector. -/
def gaussianScanTwiddleRow (pi : GaussianLogFraction) (b level : ℕ) : GaussianScanResult (Array GaussianDyadicScalar) :=
  let count := gaussianScanNatPow2 level
  let entries := Vector.ofFn (fun j : Fin count.value => gaussianScanDirectTwiddle pi b level j.val)
  ⟨(entries.map (fun r => r.value)).toArray,
    count.charge + 8 * (b.size + level.size + count.value.size + 8) +
    ∑ j : Fin count.value, (entries[j.val].charge +
      8 * (j.val.size + entries[j.val].value.1.natAbs.size + entries[j.val].value.2.natAbs.size + 8))⟩

structure GaussianTableScanExtension (α : Type) where
  previous : α
  tableCharge : ℕ

/-- One paid pi, all actual row runs, and a retained array of their values.
The previous pi fee and table record are reconstructed only from these calls. -/
def gaussianScanFFTStorage (b k : ℕ) : GaussianTableScanExtension (GaussianPiExtension (GaussianFFTStoredTable k)) :=
  let p := gaussianScanNatAdd b 4
  let pi := gaussianScanPi p.value
  let rows := Vector.ofFn (fun l : Fin k => gaussianScanTwiddleRow pi.value.value b l.val)
  ⟨⟨rows.map (fun r => r.value), pi.charge⟩,
    p.charge + 8 * (b.size + k.size + k + 8) +
    ∑ l : Fin k, (rows[l.val].charge + 8 * (k.size + l.val.size + 8))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
