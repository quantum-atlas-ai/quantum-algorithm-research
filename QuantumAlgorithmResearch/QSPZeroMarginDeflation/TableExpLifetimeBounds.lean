import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetime
set_option backward.isDefEq.respectTransparency false
/-! Legal table indices remove internal-width premises; child peaks take maxima. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G456: legal indices supply all work bounds, without any unknown pi oracle. -/
theorem table_exp_entry_certificate (b level : ℕ) (j : Fin (2 ^ level)) :
    let r := gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b level j.val
    r.previous = gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val ∧
    GaussianScalarBits r.previous.value (b + 1) ∧
    r.previous.charge ≤ (2 : ℕ) ^ 46 * (b + level + 88) ^ 5 ∧
    r.expScalarPeak ≤ (2 : ℕ) ^ 44 * (b + level + 88) ^ 4 := by
  have he := table_exp_entry_previous (gaussianIntegerPi (b + 4)) b level j.val
  have hc := gaussian_scan_direct_twiddle_certificate b level j
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he]; exact hc.2.1
  · rw [he]; exact hc.2.2
  · let S := b + level + 88
    have hS : 88 ≤ S := by dsimp only [S]; omega
    have hw := gaussian_direct_phase_work_bits b level j
    have hp := table_exp_entry_work_peak b level j.val (gaussianDirectPhaseBits b level) hw
    have hW : gaussianDirectPhaseBits b level + 32 ≤ 1024 * S ^ 2 := by
      have hs : (b + level + 80) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
      dsimp only [gaussianDirectPhaseBits]
      nlinarith only [hs, hS]
    have hQ : b + 85 ≤ S := by dsimp only [S]; omega
    have h34 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hQ) hW
    have hs := Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hW 2)
    apply hp.trans
    change _ ≤ (2 : ℕ) ^ 44 * S ^ 4
    nlinarith only [hm, hs, h34, Nat.zero_le (S ^ 4)]

theorem table_exp_row_peak_eq (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianTableExpRow pi b level).expScalarPeak =
      Finset.univ.sup (fun j : Fin (2 ^ level) => (gaussianTableExpEntry pi b level j.val).expScalarPeak) := by
  dsimp only [gaussianTableExpRow]
  simp only [Vector.getElem_ofFn]
  rw [gaussian_scan_pow2_value]

private theorem vector_sup_projection {α : Type} (n : ℕ) (f : Fin n → α) (g : α → ℕ) :
    (Finset.univ.sup (fun j : Fin n => g ((Vector.ofFn f)[j.val]))) =
      Finset.univ.sup (fun j : Fin n => g (f j)) := by
  simp only [Vector.getElem_ofFn]

theorem table_exp_storage_peak_eq (b k : ℕ) :
    (gaussianTableExpStorage b k).expScalarPeak =
      Finset.univ.sup (fun l : Fin k =>
        (gaussianTableExpRow (gaussianIntegerPi (b + 4)) b l.val).expScalarPeak) := by
  let measure := fun pi : GaussianLogFraction => Finset.univ.sup (fun l : Fin k =>
    (gaussianTableExpRow pi b l.val).expScalarPeak)
  have hpi : (gaussianScanPi (b + 4)).value.value = gaussianIntegerPi (b + 4) := by
    rw [gaussian_scan_pi_value]
    exact (gaussian_counted_pi_correct (b + 4)).1
  have hv := vector_sup_projection k
    (fun l : Fin k => gaussianTableExpRow (gaussianScanPi (b + 4)).value.value b l.val)
    (fun r => r.expScalarPeak)
  exact hv.trans (congrArg measure hpi)

theorem table_exp_row_peak (b level : ℕ) :
    (gaussianTableExpRow (gaussianIntegerPi (b + 4)) b level).expScalarPeak ≤
      (2 : ℕ) ^ 44 * (b + level + 88) ^ 4 := by
  rw [table_exp_row_peak_eq]
  exact Finset.sup_le (fun j _ => (table_exp_entry_certificate b level j).2.2.2)

theorem table_exp_storage_peak (b k : ℕ) :
    (gaussianTableExpStorage b k).expScalarPeak ≤ (2 : ℕ) ^ 44 * (b + k + 88) ^ 4 := by
  rw [table_exp_storage_peak_eq]
  apply Finset.sup_le
  intro l _
  exact (table_exp_row_peak b l.val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

theorem table_exp_entry_covered (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
    (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b l.val j.val).expScalarPeak ≤
      (gaussianTableExpStorage b k).expScalarPeak := by
  rw [table_exp_storage_peak_eq]
  apply le_trans ?_ (Finset.le_sup (f := fun l : Fin k =>
    (gaussianTableExpRow (gaussianIntegerPi (b + 4)) b l.val).expScalarPeak) (Finset.mem_univ l))
  change _ ≤ (gaussianTableExpRow (gaussianIntegerPi (b + 4)) b l.val).expScalarPeak
  rw [table_exp_row_peak_eq]
  exact Finset.le_sup (f := fun j : Fin (2 ^ l.val) =>
    (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b l.val j.val).expScalarPeak) (Finset.mem_univ j)

/-- G457: shared pi/old fees, maximal child bound, and non-vacuous coverage. -/
theorem table_exp_storage_certificate (b k : ℕ) :
    let r := gaussianTableExpStorage b k
    r.previous = gaussianScanFFTStorage b k ∧
    r.previous.tableCharge ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 ∧
    r.expScalarPeak ≤ (2 : ℕ) ^ 44 * (b + k + 88) ^ 4 ∧
    (k = 0 → r.expScalarPeak = 0) ∧
    (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
      (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b l.val j.val).expScalarPeak ≤ r.expScalarPeak) := by
  refine ⟨table_exp_storage_previous b k, ?_, table_exp_storage_peak b k, ?_, table_exp_entry_covered b k⟩
  · rw [table_exp_storage_previous]
    exact (gaussian_scan_fft_storage_certificate b k).2
  · intro hk
    subst k
    simp only [table_exp_storage_peak_eq, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
