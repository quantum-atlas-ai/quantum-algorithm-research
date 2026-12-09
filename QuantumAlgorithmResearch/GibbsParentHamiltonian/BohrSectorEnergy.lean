import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCommutatorLipschitz
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodes
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Complete physical energies on a homogeneous Bohr input

A single input frequency is specified by the original-coordinate commutator,
not by a choice of basis within a degenerate eigenspace. Covariance moves the
time phase onto the input; the two sides of a Gram entry cancel this phase.
The resulting coercivity is restricted to one Bohr sector: no bound on the
cross terms between different input sectors is asserted.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Only entries with the specified energy difference can be nonzero. -/
theorem hermEnergyCoordinates_eq_zero_off_bohr (H : Operator D) (hH : H.IsHermitian)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X)
    (i j : Fin D) (hij : hH.eigenvalues i - hH.eigenvalues j ≠ ω) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X i j = 0 := by
  have h := hermEnergyCoordinates_commutator_entry H hH X i j
  rw [hX, hermEnergyCoordinates_smul, Matrix.smul_apply, smul_eq_mul] at h
  by_contra hne
  exact hij (Complex.ofReal_injective (mul_right_cancel₀ hne h).symm)

/-- Exact orbit phase for any complex input satisfying the physical commutator equation. -/
theorem physicalRealTimeEvolution_eq_bohrPhase_smul (H : Operator D) (hH : H.IsHermitian)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) (t : ℝ) :
    physicalRealTimeEvolution H hH t X = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X := by
  have he : bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X) =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X := by
    ext i j
    by_cases hij : hH.eigenvalues i - hH.eigenvalues j = ω
    · simp only [bohrEvolution, hij, Matrix.smul_apply, smul_eq_mul]
    · simp only [bohrEvolution, hermEnergyCoordinates_eq_zero_off_bohr H hH X hX i j hij,
        Matrix.smul_apply, smul_eq_mul, mul_zero]
  rw [physicalRealTimeEvolution, he, hermPhysicalCoordinates_smul, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse]

/-- Common input phase cancels in every entry, before taking a real part. -/
theorem wplainForm_bohrPhase_input {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (ρ : Operator D) (A : ι → Operator D) (X : Operator D) (ω t : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X := by
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, map_smul, hsInner_bohrPhase, sub_self,
    bohrPhase_zero_frequency, one_mul]

section Energies

variable [NeZero D] {P : Type*} [Fintype P]

theorem physicalDllTimePlainEnergy_eq_plain_of_bohr
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : P → Operator D)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalDllTimePlainEnergy H hH β t A X = physicalDllPlainEnergy H hH β A X := by
  rw [physicalDllTimePlainEnergy_eq_evolved, physicalRealTimeEvolution_eq_bohrPhase_smul H hH X hX]
  simp only [physicalDllPlainEnergy, dllGaussianPlainForm, wplainForm_bohrPhase_input]

theorem physicalCkgTimePlainEnergy_eq_plain_of_bohr
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : P → Operator D)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalCkgTimePlainEnergy H hH β t A X = physicalCkgPlainEnergy H hH β A X := by
  rw [physicalCkgTimePlainEnergy_eq_evolved, physicalRealTimeEvolution_eq_bohrPhase_smul H hH X hX]
  simp only [physicalCkgPlainEnergy, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, wplainForm_bohrPhase_input]

/-- Any real node weights of total mass one, without a sampling or nonaliasing condition. -/
theorem physicalDllNodeEnergy_eq_plain_of_bohr {ι : Type*} [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (w ts : ι → ℝ) (hw : ∑ i, w i = 1) {ω : ℝ} (X : Operator D)
    (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalDllNodeEnergy H hH β A w ts X = physicalDllPlainEnergy H hH β A X := by
  simp only [physicalDllNodeEnergy, physicalDllTimePlainEnergy_eq_plain_of_bohr H hH β _ A X hX,
    ← Finset.sum_mul, hw, one_mul]

theorem physicalDllDampedEnergy_eq_plain_of_bohr
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (A : P → Operator D)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalDllDampedEnergy H hH β A X = physicalDllPlainEnergy H hH β A X := by
  rw [physicalDllDampedEnergy_eq_sechAverage hβ]
  simp_rw [physicalDllTimePlainEnergy_eq_plain_of_bohr H hH β _ A X hX]
  rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

theorem physicalCkgDampedEnergy_eq_plain_of_bohr
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (A : P → Operator D)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalCkgDampedEnergy H hH β A X = physicalCkgPlainEnergy H hH β A X := by
  rw [physicalCkgDampedEnergy_eq_sechAverage hβ]
  change (∫ t : ℝ, (2 * sechTimeDensity β t) * physicalCkgTimePlainEnergy H hH β t A X) = _
  simp_rw [physicalCkgTimePlainEnergy_eq_plain_of_bohr H hH β _ A X hX]
  rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

/-- On a homogeneous input the Gaussian probability average contributes only
the existing CKG source normalization, with no comparison loss. -/
theorem physicalCkgPlainEnergy_eq_ckgC_mul_dll_of_bohr
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    {ω : ℝ} (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalCkgPlainEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X := by
  unfold physicalCkgPlainEnergy physicalDllPlainEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [ckgSourcePlainForm_eq_gaussianAverage]
  simp_rw [dllGaussianPlainForm_phased_hermPhysicalBohrFamily,
    physicalRealTimeEvolution_eq_bohrPhase_smul H hH X hX, dllGaussianPlainForm,
    wplainForm_bohrPhase_input]
  simp only [integral_const, probReal_univ, one_smul, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re]

end Energies

/-- Every nonzero-frequency input is orthogonal to the Gibbs root:
the time π/ω fixes the root but negates the input. -/
theorem hsInner_gibbsRoot_eq_zero_of_ne_zero_bohr
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (X : Operator D) (hX : H * X - X * H = (ω : ℂ) • X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 := by
  have hp : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω (Real.pi / ω) = -1 := by
    rw [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, show ω * (Real.pi / ω) = Real.pi by field_simp]
    exact Complex.exp_pi_mul_I
  have h := hsInner_physicalRealTimeEvolution H hH (Real.pi / ω)
    (CFC.sqrt (hermGibbs H hH β)) X
  rw [physicalRealTimeEvolution_gibbsRoot_nodes, physicalRealTimeEvolution_eq_bohrPhase_smul H hH X hX,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, hp, neg_one_mul] at h
  linear_combination (norm := ring) (-1 / 2 : ℂ) * h


/-- The only plain zero in a homogeneous sector lies on the Gibbs square-root line. -/
theorem physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_bohr {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    {ω : ℝ} (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  rw [← physicalDllDampedEnergy_eq_plain_of_bohr H hH hβ _ X hX]
  exact physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X

/-- The actual positive damped gap is a plain form bound on each homogeneous sector. -/
theorem physicalLocalPauliDllPlainEnergy_ge_dampedGap_of_bohr {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    {ω : ℝ} (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  rw [← physicalDllDampedEnergy_eq_plain_of_bohr H hH hβ _ X hX]
  exact physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ X

/-- In a nonzero-frequency sector the gap bound controls the full HS norm squared. -/
theorem physicalLocalPauliDllPlainEnergy_ge_dampedGap_hs_of_ne_zero_bohr
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {ω : ℝ} (hω : ω ≠ 0) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : H * X - X * H = (ω : ℂ) • X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, hsInner_gibbsRoot_eq_zero_of_ne_zero_bohr H hH β hω X hX,
    map_zero, zero_div, sub_zero] using
    physicalLocalPauliDllPlainEnergy_ge_dampedGap_of_bohr hn H hH hβ X hX

section NearBohr

/-- Scalar Lipschitz continuity of the phase, applied to each actual matrix entry. -/
private theorem bohrOrbitResidual_entry_le (H : Operator D) (hH : H.IsHermitian)
    (ω t : ℝ) (X : Operator D) (i j : Fin D) :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) i j‖ ≤
      |t| * ‖Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * X - X * H - (ω : ℂ) • X) i j‖ := by
  simp only [hermEnergyCoordinates_sub H hH (physicalRealTimeEvolution H hH t X),
    hermEnergyCoordinates_sub H hH (H * X - X * H), hermEnergyCoordinates_physicalRealTimeEvolution,
    hermEnergyCoordinates_smul, Matrix.sub_apply, bohrEvolution, Matrix.smul_apply,
    smul_eq_mul, hermEnergyCoordinates_commutator_entry, ← sub_mul, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_bohrPhase_sub_le _ ω t) (norm_nonneg _)

/-- A dimension-free near-sector estimate in the same weighted physical Gibbs norm. -/
theorem physicalRealTimeEvolution_bohrResidual_kmsNorm_le
    (H : Operator D) (hH : H.IsHermitian) (β ω t : ℝ) (X : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) ≤
      |t| * kmsNorm (hermGibbs H hH β) (H * X - X * H - (ω : ℂ) • X) :=
  physical_kmsNorm_le_of_energy_entry_norm_le H hH β _ _ |t| (abs_nonneg _)
    (bohrOrbitResidual_entry_le H hH ω t X)

/-- The same quantitative defect estimate in the ordinary Hilbert--Schmidt norm. -/
theorem physicalRealTimeEvolution_bohrResidual_hsNorm_le
    (H : Operator D) (hH : H.IsHermitian) (ω t : ℝ) (X : Operator D) :
    sourceHSNorm (physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X) ≤
      |t| * sourceHSNorm (H * X - X * H - (ω : ℂ) • X) := by
  let Y := physicalRealTimeEvolution H hH t X - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω t • X
  let R := H * X - X * H - (ω : ℂ) • X
  have he := entryWeightedEnergy_le_of_entry_norm_le (fun _ _ : Fin D => (1 : ℝ))
    (fun _ _ => zero_le_one) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH R)
    |t| (abs_nonneg _) (bohrOrbitResidual_entry_le H hH ω t X)
  have hn (B : Operator D) : entryWeightedEnergy (fun _ _ : Fin D => (1 : ℝ)) B =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B B).re := by
    simp only [entryWeightedEnergy, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, one_mul, Complex.normSq_eq_norm_sq]
  rw [hn, hn] at he
  have hs := Real.sqrt_le_sqrt he
  change sourceHSNorm Y ≤ |t| * sourceHSNorm R
  rw [← sourceHSNorm_hermEnergyCoordinates H hH Y, ← sourceHSNorm_hermEnergyCoordinates H hH R]
  simpa only [sourceHSNorm, Real.sqrt_mul (sq_nonneg |t|), Real.sqrt_sq (abs_nonneg t)] using hs

end NearBohr

end QuantumAlgorithmResearch.GibbsParentHamiltonian
