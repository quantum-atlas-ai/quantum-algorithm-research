import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeCertificate
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScans
set_option backward.isDefEq.respectTransparency false
/-! Complete numerical and fee identities for actual live table generation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem table_full_exp_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianTableFullExp a x B b).previous = gaussianScanIntegerExp a x B b :=
  (gaussian_exp_lifetime_records a B b x).2

theorem table_exp_entry_previous (pi : GaussianLogFraction) (b level j : ℕ) :
    (gaussianTableExpEntry pi b level j).previous = gaussianScanDirectTwiddle pi b level j := by
  simp only [gaussianTableExpEntry, gaussianScanDirectTwiddle, table_full_exp_previous]

theorem table_exp_row_previous (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianTableExpRow pi b level).previous = gaussianScanTwiddleRow pi b level := by
  simp only [gaussianTableExpRow, gaussianScanTwiddleRow, Vector.map_ofFn,
    Function.comp_def, Vector.getElem_ofFn, table_exp_entry_previous]

theorem table_exp_storage_previous (b k : ℕ) :
    (gaussianTableExpStorage b k).previous = gaussianScanFFTStorage b k := by
  simp only [gaussianTableExpStorage, gaussianScanFFTStorage, Vector.map_ofFn,
    Function.comp_def, Vector.getElem_ofFn, table_exp_row_previous]

/-- G454: preserve every old field at the scalar, entry, row and table levels. -/
theorem table_exp_lifetime_records :
    (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
      (gaussianTableFullExp a x B b).previous = gaussianScanIntegerExp a x B b) ∧
    (∀ (pi : GaussianLogFraction) (b level j : ℕ),
      (gaussianTableExpEntry pi b level j).previous = gaussianScanDirectTwiddle pi b level j) ∧
    (∀ (pi : GaussianLogFraction) (b level : ℕ),
      (gaussianTableExpRow pi b level).previous = gaussianScanTwiddleRow pi b level) ∧
    (∀ (b k : ℕ), (gaussianTableExpStorage b k).previous = gaussianScanFFTStorage b k) :=
  ⟨table_full_exp_previous, table_exp_entry_previous, table_exp_row_previous, table_exp_storage_previous⟩

/-- G455: the existing complete table-entry work audit controls the real child. -/
theorem table_exp_entry_work_peak (b level j W : ℕ)
    (hw : GaussianDirectPhaseWorkBounded b level j W) :
    (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b level j).expScalarPeak ≤
      128 * (b + 85) * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  rcases hw with ⟨_, _, _, _, ht, hs, hf, _, _⟩
  have h := (gaussian_exp_lifetime_work_certificate (b + 4) 8 (b + 4) W
    (0, gaussianIntegerPhaseAngle (gaussianIntegerPi (b + 4)) (b + 4) level j) ⟨ht, hs, hf⟩).2
  have hn : gaussianExpTerms 8 (b + 4 + 2) + gaussianExpScale 8 + 2 = b + 85 := by
    simp only [gaussianExpTerms, show gaussianExpScale 8 = 5 by decide]
    omega
  rw [hn] at h
  simpa only [gaussianTableExpEntry, gaussianTableFullExp, gaussianScanNatAdd,
    gaussian_scan_phase_angle_value] using h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
