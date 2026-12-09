import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableEntryScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiPipeline
set_option backward.isDefEq.respectTransparency false
/-! Paid row/table materialization, with one shared pi and every old field. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem gaussian_scan_twiddle_row_value (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianScanTwiddleRow pi b level).value =
      (Vector.ofFn (fun j : Fin (2 ^ level) => gaussianDirectTwiddle pi b level j.val)).toArray := by
  dsimp only [gaussianScanTwiddleRow]
  rw [gaussian_scan_pow2_value]
  simp only [Vector.map_ofFn, Function.comp_def, gaussian_scan_direct_twiddle_value]

/-- G297: the written length word controls all actual row entries. -/
theorem gaussian_scan_twiddle_row_certificate (b level : ℕ) :
    let pi := gaussianIntegerPi (b + 4)
    let r := gaussianScanTwiddleRow pi b level
    r.value = (Vector.ofFn (fun j : Fin (2 ^ level) => gaussianDirectTwiddle pi b level j.val)).toArray ∧
    r.charge ≤ (2 : ℕ) ^ 49 * 2 ^ level * (b + level + 88) ^ 5 := by
  refine ⟨gaussian_scan_twiddle_row_value _ _ _, ?_⟩
  let pi := gaussianIntegerPi (b + 4)
  let S := b + level + 88
  have hS : 88 ≤ S := by dsimp only [S]; omega
  have h15 : S ≤ S ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide : 1 ≤ 5)
  have hbs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hls : level.size ≤ level := Nat.size_le.mpr Nat.lt_two_pow_self
  have point (j : Fin (2 ^ level)) :
      (gaussianScanDirectTwiddle pi b level j.val).charge +
        8 * (j.val.size + (gaussianScanDirectTwiddle pi b level j.val).value.1.natAbs.size +
          (gaussianScanDirectTwiddle pi b level j.val).value.2.natAbs.size + 8) ≤ (2 : ℕ) ^ 47 * S ^ 5 := by
    have h := gaussian_scan_direct_twiddle_certificate b level j
    have hf := h.2.2
    change (gaussianScanDirectTwiddle pi b level j.val).charge ≤ (2 : ℕ) ^ 46 * S ^ 5 at hf
    have hb := (gaussian_scan_direct_twiddle_records pi b level j.val).2
    have h1 := hb.1
    have h2 := hb.2
    have hj : j.val.size ≤ level := Nat.size_le.mpr j.isLt
    have hmove : 8 * (j.val.size + (gaussianScanDirectTwiddle pi b level j.val).value.1.natAbs.size +
        (gaussianScanDirectTwiddle pi b level j.val).value.2.natAbs.size + 8) ≤ 64 * S := by
      dsimp only [S]; omega
    norm_num at hf ⊢
    nlinarith only [hf, hmove, h15, Nat.zero_le (S ^ 5)]
  have hhead : (gaussianScanNatPow2 level).charge + 8 * (b.size + level.size + (2 ^ level).size + 8) ≤ 64 * S := by
    dsimp only [gaussianScanNatPow2]
    simp only [Nat.size_pow]
    dsimp only [S]; omega
  have hN : S ^ 5 ≤ 2 ^ level * S ^ 5 := Nat.le_mul_of_pos_left _ (by positivity)
  dsimp only [gaussianScanTwiddleRow]
  simp only [Vector.getElem_ofFn]
  rw [gaussian_scan_pow2_value]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change (gaussianScanNatPow2 level).charge + 8 * (b.size + level.size + (2 ^ level).size + 8) + _ ≤
    (2 : ℕ) ^ 49 * 2 ^ level * S ^ 5
  dsimp only [pi] at hsum
  calc
    _ ≤ 64 * S + 2 ^ level * ((2 : ℕ) ^ 47 * S ^ 5) := Nat.add_le_add hhead hsum
    _ ≤ (2 : ℕ) ^ 49 * 2 ^ level * S ^ 5 := by
      norm_num
      nlinarith only [hN, h15, Nat.zero_le (2 ^ level * S ^ 5)]

theorem gaussian_scan_fft_storage_previous (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous = gaussianPiFFTStorage b k := by
  simp only [gaussianScanFFTStorage, gaussianPiFFTStorage, gaussianScanNatAdd,
    Vector.map_ofFn, Function.comp_def, gaussian_scan_twiddle_row_value]

private theorem table_geometric_sum (k : ℕ) : (∑ l : Fin k, (2 : ℕ) ^ l.val) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- G298: the pi fee is unchanged; every materialized entry is newly paid. -/
theorem gaussian_scan_fft_storage_certificate (b k : ℕ) :
    let r := gaussianScanFFTStorage b k
    r.previous = gaussianPiFFTStorage b k ∧
    r.tableCharge ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 := by
  refine ⟨gaussian_scan_fft_storage_previous b k, ?_⟩
  let S := b + k + 88
  let pi := gaussianIntegerPi (b + 4)
  have hS : 88 ≤ S := by dsimp only [S]; omega
  have h15 : S ≤ S ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide : 1 ≤ 5)
  have hN : S ^ 5 ≤ 2 ^ k * S ^ 5 := Nat.le_mul_of_pos_left _ (by positivity)
  have hkN : k ≤ 2 ^ k := (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hks : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbs : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have row (l : Fin k) : (gaussianScanTwiddleRow pi b l.val).charge ≤ (2 : ℕ) ^ 49 * 2 ^ l.val * S ^ 5 := by
    apply (gaussian_scan_twiddle_row_certificate b l.val).2.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 5)
  have hgeo : (∑ l : Fin k, (2 : ℕ) ^ l.val) ≤ 2 ^ k := by have h := table_geometric_sum k; omega
  have hrows : (∑ l : Fin k, (gaussianScanTwiddleRow pi b l.val).charge) ≤ (2 : ℕ) ^ 49 * 2 ^ k * S ^ 5 := by
    calc
      _ ≤ ∑ l : Fin k, (2 : ℕ) ^ 49 * 2 ^ l.val * S ^ 5 := Finset.sum_le_sum (fun l _ => row l)
      _ = (2 : ℕ) ^ 49 * (∑ l : Fin k, (2 : ℕ) ^ l.val) * S ^ 5 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgeo)
  have routing (l : Fin k) : 8 * (k.size + l.val.size + 8) ≤ 32 * S := by
    have hl : l.val.size ≤ l.val := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [S]; omega
  have hrouting : (∑ l : Fin k, 8 * (k.size + l.val.size + 8)) ≤ 32 * (2 ^ k * S ^ 5) := by
    calc
      _ ≤ ∑ _l : Fin k, 32 * S := Finset.sum_le_sum (fun l _ => routing l)
      _ = 32 * (k * S) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hkN h15)
  have hhead : (gaussianScanNatAdd b 4).charge + 8 * (b.size + k.size + k + 8) ≤ 64 * S := by
    dsimp only [gaussianScanNatAdd]
    rw [show (4 : ℕ).size = 3 by decide]
    dsimp only [S]; omega
  dsimp only [gaussianScanFFTStorage]
  simp only [Vector.getElem_ofFn]
  change (gaussianScanNatAdd b 4).charge + 8 * (b.size + k.size + k + 8) +
    (∑ l : Fin k, ((gaussianScanTwiddleRow (gaussianScanPi (b + 4)).value.value b l.val).charge + 8 * (k.size + l.val.size + 8))) ≤ _
  rw [gaussian_scan_pi_value, (gaussian_counted_pi_correct (b + 4)).1]
  change (gaussianScanNatAdd b 4).charge + 8 * (b.size + k.size + k + 8) +
    (∑ l : Fin k, ((gaussianScanTwiddleRow pi b l.val).charge + 8 * (k.size + l.val.size + 8))) ≤
    (2 : ℕ) ^ 52 * 2 ^ k * S ^ 5
  rw [Finset.sum_add_distrib]
  norm_num at hrows ⊢
  nlinarith only [hrows, hrouting, hhead, h15, hN, Nat.zero_le (2 ^ k * S ^ 5)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
