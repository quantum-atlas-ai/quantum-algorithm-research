import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableFootprintRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- G312: independent literal expected type.
example : ∀ (b k : ℕ),
  let table := (gaussianScanFFTStorage b k).previous.previous
  GaussianFFTTableShaped table ∧ gaussianStoredTableCells table + 1 = 2 ^ k ∧
  gaussianStoredTableBits table ≤ (2 ^ k - 1) * (2 * b + 4) :=
  gaussian_stored_table_payload_certificate
#print axioms gaussian_stored_table_payload_certificate

-- G313: independent literal expected type.
example : ∀ (b k : ℕ),
  gaussianStoredTableFootprint (gaussianScanFFTStorage b k).previous.previous ≤
    2 ^ k * (2 * b + k + 8) :=
  gaussian_stored_table_footprint_bound
#print axioms gaussian_stored_table_footprint_bound

-- G314: independent literal expected type.
example : ∀ (d t : ℕ),
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  gaussianFourStoredTableFootprint (gaussianParameterScan d t).value ≤
    512 * 2 ^ k * (k + s + v + 16) :=
  gaussian_four_stored_table_footprint_bound
#print axioms gaussian_four_stored_table_footprint_bound

-- Empty retained tables have no cells or data, but one logical outer header.
example (table : GaussianFFTStoredTable 0) : gaussianStoredTableCells table = 0 := by
  simp only [gaussianStoredTableCells, Fin.sum_univ_zero]
example (table : GaussianFFTStoredTable 0) : gaussianStoredTableBits table = 0 := by
  simp only [gaussianStoredTableBits, Fin.sum_univ_zero]
example (table : GaussianFFTStoredTable 0) : gaussianStoredTableFootprint table = 1 := by
  simp only [gaussianStoredTableFootprint, Fin.sum_univ_zero, Nat.size_zero, Nat.zero_add, Nat.add_zero]
example (b : ℕ) : gaussianStoredTableCells (gaussianScanFFTStorage b 0).previous.previous = 0 := by
  have h := (gaussian_stored_table_payload_certificate b 0).2.1
  norm_num at h
  exact h

-- The measurement reads the exact retained arrays, not an older table family.
example (p : GaussianParameterValues) : gaussianFourStoredTableFootprint p =
    gaussianStoredTableFootprint (gaussianScanFFTStorage p.first p.k).previous.previous +
    gaussianStoredTableFootprint (gaussianScanFFTStorage p.log p.k).previous.previous +
    gaussianStoredTableFootprint (gaussianScanFFTStorage p.half p.k).previous.previous +
    gaussianStoredTableFootprint (gaussianScanFFTStorage p.last p.k).previous.previous := rfl

end Qatlib.Tests.QSPTableFootprintRegression
