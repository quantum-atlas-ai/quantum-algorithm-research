module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullPlainKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapEigenvalue
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighMinimum

@[expose] public section

/-! # Exact full-space TFIM parent gaps and their comparison

Both gaps are the attained Rayleigh minima on the same complete complex
Gibbs-orthogonal unit sphere. The actual plain kernel comes from the complete
comparison theorem; positive Schur transport then gives the damped kernel
and the lower gap comparison. The upper comparison is evaluated at an actual
minimizing vector of the plain parent, retaining all sixteen matrix-unit directions.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- A literal off-diagonal matrix unit witnesses the nonempty full Gibbs
orthogonal unit sphere, for all real parameters. -/
theorem tfim2FullUnitOrthogonal_nonempty (J h β : ℝ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (tfim2FullGibbsVector J h β)).Nonempty := by
  classical
  refine ⟨Pi.single ((0 : Fin 4), (1 : Fin 4)) (1 : ℂ), ?_, ?_⟩
  · simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, Pi.single_apply]
  · simp [dotProduct, tfim2FullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullVec,
      Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Matrix.diagonal_apply, Pi.single_apply]

noncomputable def tfim2FullPlainGap (J h β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (tfim2FullPlainMatrix J h β) (tfim2FullGibbsVector J h β)

noncomputable def tfim2FullDampedGap (J h β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (tfim2FullDampedMatrix J h β) (tfim2FullGibbsVector J h β)

theorem tfim2FullPlainGap_pos (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    0 < tfim2FullPlainGap J h β := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_pos (tfim2FullPlainMatrix_posSemidef J h hβ)
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (fun z hz => (tfim2FullPlainMatrix_kernel J h β hJ hh hβ z).mp hz)
    (tfim2FullUnitOrthogonal_nonempty J h β)

/-- The best plain gap is a genuine full matrix lower bound. -/
theorem tfim2FullPlainMatrix_gap_lowerBound (J h β : ℝ) (hβ : 0 < β) :
    (tfim2FullPlainMatrix J h β - (tfim2FullPlainGap J h β : ℂ) •
      Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)).PosSemidef := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_lowerBound (tfim2FullPlainMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (tfim2FullMatrices_gibbs J h β).2.1

/-- Actual damping preserves this optimal plain lower bound. -/
theorem tfim2FullDampedMatrix_plainGap_lowerBound (J h β : ℝ) (hβ : 0 < β) :
    (tfim2FullDampedMatrix J h β - (tfim2FullPlainGap J h β : ℂ) •
      Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsComplement (tfim2FullGibbsVector J h β)).PosSemidef :=
  tfim2FullDampedMatrix_lowerBound J h β (tfim2FullPlainGap J h β)
    (tfim2FullPlainMatrix_gap_lowerBound J h β hβ)

/-- The damped parent also has exactly the same complex Gibbs line as its kernel. -/
theorem tfim2FullDampedMatrix_kernel (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) :
    tfim2FullDampedMatrix J h β *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • tfim2FullGibbsVector J h β := by
  constructor
  · intro hz
    have hb := (Qatlib.Concepts.GibbsSource.SourceForms.fullLowerBound_iff_variance
      (tfim2FullDampedMatrix_posSemidef J h hβ).isHermitian
      (tfim2FullGibbsVector J h β) (tfim2FullPlainGap J h β)).mp
        (tfim2FullDampedMatrix_plainGap_lowerBound J h β hβ) z
    have hq : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullDampedMatrix J h β) z = 0 := by
      simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, hz]
    rw [hq] at hb
    have hδ := tfim2FullPlainGap_pos J h β hJ hh hβ
    have hv := Qatlib.Concepts.GibbsSource.SourceForms.fullVariance_nonneg (tfim2FullGibbsVector J h β) z
      (tfim2FullGibbsVector_ne_zero J h β)
    have hv0 : Qatlib.Concepts.GibbsSource.SourceForms.fullVariance (tfim2FullGibbsVector J h β) z = 0 := by nlinarith
    exact (Qatlib.Concepts.GibbsSource.SourceForms.fullVariance_eq_zero_iff (tfim2FullGibbsVector J h β) z
      (tfim2FullGibbsVector_ne_zero J h β)).mp hv0
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, (tfim2FullMatrices_gibbs J h β).2.2, smul_zero]

theorem tfim2FullGap_lower (J h β : ℝ) (hβ : 0 < β) :
    tfim2FullPlainGap J h β ≤ tfim2FullDampedGap J h β := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullLowerBound_le_gap (tfim2FullDampedMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullPlainGap J h β)
    (tfim2FullUnitOrthogonal_nonempty J h β)
    (tfim2FullDampedMatrix_plainGap_lowerBound J h β hβ)

theorem tfim2FullGap_upper (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    tfim2FullDampedGap J h β ≤ (3 / 2 : ℝ) * tfim2FullPlainGap J h β := by
  obtain ⟨z, hz, he, _⟩ := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_attained (tfim2FullPlainMatrix J h β)
    (tfim2FullGibbsVector J h β) (tfim2FullUnitOrthogonal_nonempty J h β)
  calc
    tfim2FullDampedGap J h β ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullDampedMatrix J h β) z :=
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le _ _ _ hz
    _ ≤ (3 / 2 : ℝ) * Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (tfim2FullPlainMatrix J h β) z :=
      tfim2FullDampedMatrix_rayleigh_le J h β hJ hh hβ z
    _ = (3 / 2 : ℝ) * tfim2FullPlainGap J h β := by rw [← he]; rfl

/-- Strict complete-space gaps and the two-sided comparison for the actual
positive-parameter interacting TFIM/CKG family. -/
theorem tfim2FullGap_comparison (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    0 < tfim2FullPlainGap J h β ∧
      tfim2FullPlainGap J h β ≤ tfim2FullDampedGap J h β ∧
      tfim2FullDampedGap J h β ≤ (3 / 2 : ℝ) * tfim2FullPlainGap J h β :=
  ⟨tfim2FullPlainGap_pos J h β hJ hh hβ,
    tfim2FullGap_lower J h β hβ, tfim2FullGap_upper J h β hJ hh hβ⟩

theorem tfim2FullDampedGap_pos (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    0 < tfim2FullDampedGap J h β :=
  lt_of_lt_of_le (tfim2FullPlainGap_pos J h β hJ hh hβ) (tfim2FullGap_lower J h β hβ)

/-- The ratio is well-defined because the actual plain gap is strictly positive. -/
theorem tfim2FullGap_ratio (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    1 ≤ tfim2FullDampedGap J h β / tfim2FullPlainGap J h β ∧
      tfim2FullDampedGap J h β / tfim2FullPlainGap J h β ≤ (3 / 2 : ℝ) := by
  have hc := tfim2FullGap_comparison J h β hJ hh hβ
  constructor
  · exact (le_div_iff₀ hc.1).mpr (by simpa only [one_mul] using hc.2.1)
  · exact (div_le_iff₀ hc.1).mpr hc.2.2

theorem tfim2FullPlainGap_eigenvector (J h β : ℝ) (hβ : 0 < β) :
    ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (tfim2FullGibbsVector J h β),
      tfim2FullPlainMatrix J h β *ᵥ z = (tfim2FullPlainGap J h β : ℂ) • z :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_eigenvector (tfim2FullPlainMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (tfim2FullMatrices_gibbs J h β).2.1 (tfim2FullUnitOrthogonal_nonempty J h β)

theorem tfim2FullDampedGap_eigenvector (J h β : ℝ) (hβ : 0 < β) :
    ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (tfim2FullGibbsVector J h β),
      tfim2FullDampedMatrix J h β *ᵥ z = (tfim2FullDampedGap J h β : ℂ) • z :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_eigenvector (tfim2FullDampedMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) (tfim2FullGibbsVector_ne_zero J h β)
    (tfim2FullMatrices_gibbs J h β).2.2 (tfim2FullUnitOrthogonal_nonempty J h β)

/-- The attained plain gap is no larger than any other nonzero real eigenvalue. -/
theorem tfim2FullPlainGap_le_eigenvalue (J h β : ℝ) (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) (hz : z ≠ 0) (r : ℝ) (hr : r ≠ 0)
    (he : tfim2FullPlainMatrix J h β *ᵥ z = (r : ℂ) • z) :
    tfim2FullPlainGap J h β ≤ r := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le_nonzero_eigenvalue
    (tfim2FullPlainMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) z (tfim2FullMatrices_gibbs J h β).2.1 hz r hr he

/-- The attained damped gap is no larger than any other nonzero real eigenvalue. -/
theorem tfim2FullDampedGap_le_eigenvalue (J h β : ℝ) (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) (hz : z ≠ 0) (r : ℝ) (hr : r ≠ 0)
    (he : tfim2FullDampedMatrix J h β *ᵥ z = (r : ℂ) • z) :
    tfim2FullDampedGap J h β ≤ r := by
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le_nonzero_eigenvalue
    (tfim2FullDampedMatrix_posSemidef J h hβ).isHermitian
    (tfim2FullGibbsVector J h β) z (tfim2FullMatrices_gibbs J h β).2.2 hz r hr he

end QuantumAlgorithmResearch.GibbsParentHamiltonian
