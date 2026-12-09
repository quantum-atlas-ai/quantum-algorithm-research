import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeEntry
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeStorageModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableFootprint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem table_generation_row_previous (pi : GaussianLogFraction) (b level : ℕ) :
    (tableGenerationRow pi b level).previous = gaussianTableExpRow pi b level := by
  simp only [tableGenerationRow,gaussianTableExpRow,Vector.map_ofFn,Function.comp_def,
    Vector.getElem_ofFn,table_generation_entry_previous]

theorem table_generation_storage_previous (b k : ℕ) :
    (tableGenerationStorage b k).previous = gaussianTableExpStorage b k := by
  simp only [tableGenerationStorage,gaussianTableExpStorage,Vector.map_ofFn,Function.comp_def,
    Vector.getElem_ofFn,table_generation_row_previous]

private theorem vector_sup_projection {α : Type} (n : ℕ) (f : Fin n → α) (g : α → ℕ) :
    Finset.univ.sup (fun j : Fin n => g ((Vector.ofFn f)[j.val])) =
      Finset.univ.sup (fun j : Fin n => g (f j)) := by
  simp only [Vector.getElem_ofFn]

private theorem vector_map_projection {α β : Type} (n : ℕ) (f : Fin n → α)
    (g : α → β) (j : Fin n) : ((Vector.ofFn f).map g)[j.val] = g (f j) := by
  simp only [Vector.getElem_map, Vector.getElem_ofFn]

theorem table_generation_row_peak_eq (pi : GaussianLogFraction) (b l : ℕ) :
    (tableGenerationRow pi b l).peak = b.size+l.size+pi.numerator.natAbs.size+pi.denominator.size+(2^l).size+16+
      2*tableGenerationRowWords (tableGenerationRow pi b l).previous.previous.value +
      Finset.univ.sup (fun j : Fin (2^l) => (tableGenerationEntry pi b l j.val).peak) := by
  have hv := vector_sup_projection (gaussianScanNatPow2 l).value
    (fun j => tableGenerationEntry pi b l j.val) (fun r => r.peak)
  have hn := congrArg (fun n : ℕ => Finset.univ.sup
    (fun j : Fin n => (tableGenerationEntry pi b l j.val).peak)) (gaussian_scan_pow2_value l)
  have hb := congrArg (fun n : ℕ => b.size+l.size+pi.numerator.natAbs.size+pi.denominator.size+n.size+16)
    (gaussian_scan_pow2_value l)
  exact congrArg₂ Nat.add
    (congrArg (fun n => n+2*tableGenerationRowWords (tableGenerationRow pi b l).previous.previous.value) hb)
    (hv.trans hn)

theorem table_generation_pi_value (b : ℕ) : (gaussianScanPi (b+4)).value.value = gaussianIntegerPi (b+4) := by
  rw [gaussian_scan_pi_value]; exact (gaussian_counted_pi_correct (b+4)).1

theorem table_generation_storage_peak_eq (b k : ℕ) :
    (tableGenerationStorage b k).peak = b.size+k.size+(b+4).size+
      tableGenerationPiWords (gaussianCountedPi (b+4))+16+
      2*gaussianStoredTableFootprint (tableGenerationStorage b k).previous.previous.previous.previous+
      Finset.univ.sup (fun l : Fin k => (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).peak) := by
  let measure := fun pi : GaussianLogFraction => Finset.univ.sup (fun l : Fin k => (tableGenerationRow pi b l.val).peak)
  have hv := vector_sup_projection k
    (fun l => tableGenerationRow (gaussianScanPi (b+4)).value.value b l.val) (fun r => r.peak)
  have hm := congrArg measure (table_generation_pi_value b)
  have hb := congrArg (fun r : GaussianCountedPi => b.size+k.size+(b+4).size+tableGenerationPiWords r+16)
    (gaussian_scan_pi_value (b+4))
  exact congrArg₂ Nat.add (congrArg (fun n => n+2*gaussianStoredTableFootprint
    (tableGenerationStorage b k).previous.previous.previous.previous) hb) (hv.trans hm)

theorem table_generation_row_in_table {k : ℕ} (rows : GaussianFFTStoredTable k) (l : Fin k) :
    tableGenerationRowWords rows[l.val] ≤ gaussianStoredTableFootprint rows := by
  have h := Finset.single_le_sum (f := fun i : Fin k => tableGenerationRowWords rows[i.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  exact h.trans (Nat.le_add_left _ _)

theorem table_generation_actual_row_le (b k : ℕ) (l : Fin k) :
    tableGenerationRowWords (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).previous.previous.value ≤
      gaussianStoredTableFootprint (tableGenerationStorage b k).previous.previous.previous.previous := by
  have h := table_generation_row_in_table (tableGenerationStorage b k).previous.previous.previous.previous l
  have hv := vector_map_projection k
    (fun l => tableGenerationRow (gaussianScanPi (b+4)).value.value b l.val)
    (fun r => r.previous.previous.value) l
  have hp := congrArg (fun pi : GaussianLogFraction => (tableGenerationRow pi b l.val).previous.previous.value)
    (table_generation_pi_value b)
  exact (congrArg tableGenerationRowWords (hv.trans hp)).symm.le.trans h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
