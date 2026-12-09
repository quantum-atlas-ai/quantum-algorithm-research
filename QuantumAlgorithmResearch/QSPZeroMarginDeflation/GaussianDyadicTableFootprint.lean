import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprintModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScans
set_option backward.isDefEq.respectTransparency false
/-! Static logical size of the actual paid tables. No lifecycle/peak or
allocator claim follows from these measurements. The production code is unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem footprint_geometric (k : ℕ) : (∑ l : Fin k, (2 : ℕ) ^ l.val) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

private theorem footprint_table_value (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem footprint_row_bits (row : Array GaussianDyadicScalar) (b : ℕ)
    (h : ∀ j : Fin row.size, GaussianScalarBits row[j.val] (b + 1)) :
    gaussianStoredRowBits row ≤ row.size * (2 * b + 4) := by
  dsimp only [gaussianStoredRowBits]
  calc
    _ ≤ ∑ _j : Fin row.size, (2 * b + 4) := by
      apply Finset.sum_le_sum
      intro j _
      have hr := (h j).1
      have hi := (h j).2
      omega
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem footprint_row_bound (b k : ℕ) (l : Fin k) :
    gaussianStoredRowBits (gaussianFFTDirectStorage b k)[l.val] ≤ 2 ^ l.val * (2 * b + 4) := by
  rw [← (gaussian_fft_direct_storage_correct b k).1 l]
  apply footprint_row_bits
  intro j
  simp only [gaussianFFTDirectStorage, Vector.getElem_ofFn, Vector.getElem_toArray]
  have h := (gaussian_scan_direct_twiddle_records (gaussianIntegerPi (b + 4)) b l.val j.val).2
  rw [gaussian_scan_direct_twiddle_value] at h
  exact h

/-- G312: exact cell count and data-bit bound for the actual stored arrays. -/
theorem gaussian_stored_table_payload_certificate (b k : ℕ) :
    let table := (gaussianScanFFTStorage b k).previous.previous
    GaussianFFTTableShaped table ∧ gaussianStoredTableCells table + 1 = 2 ^ k ∧
    gaussianStoredTableBits table ≤ (2 ^ k - 1) * (2 * b + 4) := by
  dsimp only
  rw [footprint_table_value]
  refine ⟨(gaussian_fft_direct_storage_correct b k).1, ?_, ?_⟩
  · simpa only [gaussianStoredTableCells, gaussianFFTDirectStorage,
      Vector.getElem_ofFn, Vector.size_toArray] using footprint_geometric k
  · dsimp only [gaussianStoredTableBits]
    calc
      _ ≤ ∑ l : Fin k, 2 ^ l.val * (2 * b + 4) :=
        Finset.sum_le_sum (fun l _ => footprint_row_bound b k l)
      _ = (2 ^ k - 1) * (2 * b + 4) := by
        rw [← Finset.sum_mul]
        have hg := footprint_geometric k
        rw [show (∑ l : Fin k, (2 : ℕ) ^ l.val) = 2 ^ k - 1 by omega]


/-- G313: logical length headers plus the actual returned integer data. -/
theorem gaussian_stored_table_footprint_bound (b k : ℕ) :
    gaussianStoredTableFootprint (gaussianScanFFTStorage b k).previous.previous ≤
      2 ^ k * (2 * b + k + 8) := by
  let table := (gaussianScanFFTStorage b k).previous.previous
  let N := 2 ^ k
  have cert := gaussian_stored_table_payload_certificate b k
  have shape : GaussianFFTTableShaped table := cert.1
  have hbits : gaussianStoredTableBits table ≤ N * (2 * b + 4) :=
    cert.2.2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hkN : k ≤ N := (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hN : 1 ≤ N := Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) k)
  have hks : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have htop : k.size + 1 ≤ 2 * N := by omega
  have row (l : Fin k) : table[l.val].size.size + 1 ≤ k + 1 := by
    rw [shape l, Nat.size_pow]
    omega
  have hrows : (∑ l : Fin k, (table[l.val].size.size + 1)) ≤ N * (k + 1) := by
    calc
      _ ≤ ∑ _l : Fin k, (k + 1) := Finset.sum_le_sum (fun l _ => row l)
      _ = k * (k + 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ N * (k + 1) := Nat.mul_le_mul_right _ hkN
  change k.size + 1 + (∑ l : Fin k, (table[l.val].size.size + 1 + gaussianStoredRowBits table[l.val])) ≤ _
  rw [Finset.sum_add_distrib]
  change k.size + 1 + ((∑ l : Fin k, (table[l.val].size.size + 1)) + gaussianStoredTableBits table) ≤ N * (2 * b + k + 8)
  nlinarith only [htop, hrows, hbits, Nat.zero_le N]

private theorem footprint_one_envelope (b k A : ℕ) (hb : b ≤ 32 * A)
    (hk : k + 8 ≤ A) :
    gaussianStoredTableFootprint (gaussianScanFFTStorage b k).previous.previous ≤ 128 * 2 ^ k * A := by
  calc
    _ ≤ 2 ^ k * (2 * b + k + 8) := gaussian_stored_table_footprint_bound b k
    _ ≤ 2 ^ k * (128 * A) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem footprint_four_envelope (p : GaussianParameterValues) (A : ℕ)
    (hk : p.k + 8 ≤ A) (hfirst : p.first ≤ 32 * A) (hlog : p.log ≤ 32 * A)
    (hhalf : p.half ≤ 32 * A) (hlast : p.last ≤ 32 * A) :
    gaussianFourStoredTableFootprint p ≤ 512 * 2 ^ p.k * A := by
  have h1 := footprint_one_envelope p.first p.k A hfirst hk
  have h2 := footprint_one_envelope p.log p.k A hlog hk
  have h3 := footprint_one_envelope p.half p.k A hhalf hk
  have h4 := footprint_one_envelope p.last p.k A hlast hk
  unfold gaussianFourStoredTableFootprint
  calc
    _ ≤ (128 * 2 ^ p.k * A + 128 * 2 ^ p.k * A) + 128 * 2 ^ p.k * A + 128 * 2 ^ p.k * A :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
    _ = 512 * 2 ^ p.k * A := by ring

/-- G314: static four-table footprint under the actual eight-word plan. -/
theorem gaussian_four_stored_table_footprint_bound (d t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    gaussianFourStoredTableFootprint (gaussianParameterScan d t).value ≤
      512 * 2 ^ k * (k + s + v + 16) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let P := gaussianOptimizedPrecisions k s v
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have hk : k + 8 ≤ A := by dsimp only [A]; omega
  dsimp only
  rw [gaussian_parameter_scan_value]
  exact footprint_four_envelope (gaussianParameterReference d t) A hk he.1 he.2.1 he.2.2.1 he.2.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
