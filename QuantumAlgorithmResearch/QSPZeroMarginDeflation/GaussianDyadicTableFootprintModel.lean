import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipelineModel
set_option backward.isDefEq.respectTransparency false
/-! Proof-side measurements of the actual returned table arrays. Magnitude
and sign bits are counted; length headers use size(length)+1 units. These
are logical stored-data bounds, not peak memory, allocator capacity, global
pointer widths, host bytes, or the storage of transient pi/entry executions. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianStoredRowBits (row : Array GaussianDyadicScalar) : ℕ :=
  ∑ j : Fin row.size, (row[j.val].1.natAbs.size + 1 + row[j.val].2.natAbs.size + 1)

def gaussianStoredTableCells {k : ℕ} (table : GaussianFFTStoredTable k) : ℕ :=
  ∑ l : Fin k, table[l.val].size

def gaussianStoredTableBits {k : ℕ} (table : GaussianFFTStoredTable k) : ℕ :=
  ∑ l : Fin k, gaussianStoredRowBits table[l.val]

def gaussianStoredTableFootprint {k : ℕ} (table : GaussianFFTStoredTable k) : ℕ :=
  k.size + 1 + ∑ l : Fin k, (table[l.val].size.size + 1 + gaussianStoredRowBits table[l.val])

def gaussianFourStoredTableFootprint (p : GaussianParameterValues) : ℕ :=
  gaussianStoredTableFootprint (gaussianScanFFTStorage p.first p.k).previous.previous +
  gaussianStoredTableFootprint (gaussianScanFFTStorage p.log p.k).previous.previous +
  gaussianStoredTableFootprint (gaussianScanFFTStorage p.half p.k).previous.previous +
  gaussianStoredTableFootprint (gaussianScanFFTStorage p.last p.k).previous.previous

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
