import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpSplitLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeCertificate
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlIntegration
set_option backward.isDefEq.respectTransparency false
/-! Preserve full split records and bound the two actual exp child invocations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_exp_live_split_previous (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianExpLiveSplitCore a x B b).previous = gaussianControlledSplitCore a x B b := by
  simp only [gaussianExpLiveSplitCore, gaussianControlledSplitCore, gaussian_exp_lifetime_previous]

theorem gaussian_exp_live_split_array_previous (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous = gaussianControlledSplitArray a B b xs := by
  simp only [gaussianExpLiveSplitArray, gaussianControlledSplitArray, Vector.map_map,
    Function.comp_def, Vector.getElem_map, gaussian_exp_live_split_previous]

/-- G413: every original numerical, counter and fee field survives. -/
theorem gaussian_exp_split_lifetime_records :
    (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
      (gaussianExpLiveSplitCore a x B b).previous = gaussianControlledSplitCore a x B b) ∧
    (∀ (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m),
      (gaussianExpLiveSplitArray a B b xs).previous = gaussianControlledSplitArray a B b xs) :=
  ⟨gaussian_exp_live_split_previous, gaussian_exp_live_split_array_previous⟩

theorem gaussian_exp_live_split_peak_eq (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    (gaussianExpLiveSplitCore a x B b).expScalarPeak =
      max (gaussianIntegerExpLive a (x.1, 0) B p).peak
        (gaussianIntegerExpLive (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)).peak := by
  simp only [gaussianExpLiveSplitCore, gaussian_scan_split_setup_value,
    (gaussian_extended_reduced_angle_records a (gaussianSplitPrecision B b) x.2).2.2.1]

/-- G414: a maximum, not a sum of simultaneous or independently generated runs. -/
theorem gaussian_exp_split_lifetime_peak (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianSplitAllWorkBounded a x B b W) :
    (gaussianExpLiveSplitCore a x B b).expScalarPeak ≤
      128 * gaussianSplitExpLoopSteps B b * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  let p := gaussianSplitPrecision B b
  obtain ⟨hr, _h5, _h239, _hpi, _hred, _hang, hq, _hfin, _hprod⟩ := hw
  have h1 := gaussian_exp_lifetime_peak a B p W (x.1, 0) hr
  have h2 := gaussian_exp_lifetime_peak (p + 3) 8 (p + 3) W (0, gaussianReducedAngle a x.2 p) hq
  dsimp only at h1 h2
  rw [gaussian_exp_live_split_peak_eq]
  have hc1 : gaussianExpTerms B (p + 2) + gaussianExpScale B + 2 ≤ gaussianSplitExpLoopSteps B b := by
    change gaussianExpTerms B (p + 2) + gaussianExpScale B + 2 ≤
      gaussianExpTerms B (p + 2) + gaussianExpScale B + gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 4
    omega
  have hc2 : gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 2 ≤ gaussianSplitExpLoopSteps B b := by
    change gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 2 ≤
      gaussianExpTerms B (p + 2) + gaussianExpScale B + gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 4
    omega
  apply max_le
  · exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hc1)) _)
  · exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hc2)) _)

theorem gaussian_exp_live_split_array_peak_eq (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).expScalarPeak =
      Finset.univ.sup (fun j : Fin m => (gaussianExpLiveSplitCore a xs[j.val] B b).expScalarPeak) := by
  simp only [gaussianExpLiveSplitArray, Vector.getElem_map]

/-- G415: an empty array has no exp child; nonempty arrays still do not multiply scratch by m. -/
theorem gaussian_exp_split_array_lifetime_peak (a B b m W : ℕ) (xs : Vector GaussianDyadicScalar m)
    (hw : ∀ j : Fin m, GaussianSplitAllWorkBounded a xs[j.val] B b W) :
    (gaussianExpLiveSplitArray a B b xs).expScalarPeak ≤
      128 * gaussianSplitExpLoopSteps B b * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  rw [gaussian_exp_live_split_array_peak_eq]
  apply Finset.sup_le
  intro j _
  exact gaussian_exp_split_lifetime_peak a B b W xs[j.val] (hw j)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
