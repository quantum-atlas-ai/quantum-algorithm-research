import QuantumAlgorithmResearch.GibbsParentHamiltonian.ComplexGaussianClock
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ResolvedClockCutoff
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! The two thermally conjugated Gaussian-filtered proposals in induced operator norm. -/
open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} [NeZero D]

private theorem physicalTime_norm_le (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) (A : Operator D) : ‖physicalRealTimeEvolution H hH t A‖ ≤ ‖A‖ := by
  have hunit (u : ℝ) : ‖NormedSpace.exp (((u : ℂ) * Complex.I) • H)‖ ≤ 1 := by
    rw [matrixExp_it_smul_hermSpectral H hH u,
      opNorm_unitary_conj _ _ (hermUnitary_star_mul H hH), Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      (fun i => (norm_bohrPhase _ _).le)
  rw [physicalRealTimeEvolution_eq_matrixExp_conj]
  calc
    _ ≤ (‖NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ * ‖A‖) *
        ‖NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖A‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hunit t) (norm_nonneg _))
      (hunit (-t)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A frequency shift only modulates the real-time average by a phase. -/
theorem frequencyShiftedGaussianProposal_opNorm_le (H : Operator D) (hH : H.IsHermitian)
    (β a : ℝ) (A : Operator D) : ‖frequencyShiftedGaussianProposal H hH β a A‖ ≤ ‖A‖ := by
  -- Use the Bochner integral for the induced norm. The existing entrywise-norm
  -- representation has the same finite spectral expansion.
  have hphase (s ν : ℝ) : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν s = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν+a) s := by
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, ←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint : frequencyShiftedGaussianProposal H hH β a A =
      ∫ s, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s • physicalRealTimeEvolution H hH s A ∂dllProposalMeasure β := by
    classical
    simp_rw [physicalRealTimeEvolution_eq_bohrSum, Finset.smul_sum, smul_smul, hphase]
    rw [integral_finsetSum _ fun i _ =>
      (dllProposal_bohrPhase_integrable β (hermPhysicalBohrFrequencies H hH i+a)).smul_const
        (hermPhysicalBohrFamily H hH A i)]
    simp_rw [integral_smul_const, integral_dllProposal_bohrPhase]
    simp only [frequencyShiftedGaussianProposal, bohrMultiplier_eq_sum, hermPhysicalCoordinates_sum,
      hermPhysicalCoordinates_smul, hermPhysicalBohrFamily, hermPhysicalBohrFrequencies, matrixUnitBohrFrequencies]
  rw [hint]
  have hb (s : ℝ) : ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s • physicalRealTimeEvolution H hH s A‖ ≤ ‖A‖ := by
    rw [norm_smul, norm_bohrPhase, one_mul]
    exact physicalTime_norm_le _ _ _ _
  simpa using (norm_integral_le_of_norm_le_const (μ := dllProposalMeasure β) (ae_of_all _ hb))


omit [NeZero D] in
/-- Completing the proposal-filter square for the sharp thermal factor. -/
theorem sharp_physicalFilteredProposal_eq_shift (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (A : Operator D) :
    sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A) =
      (Real.exp (1/8) : ℂ) • frequencyShiftedGaussianProposal H hH β (1/β) A := by
  let B := bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ)) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)
  have hu := sharp_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β) B
    (hermUnitary_star_mul H hH) (gibbsDiag_nonneg _ _) (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  rw [physicalFilteredProposal_eq_spectralMultiplier]
  change sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) = _
  change sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) =
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (sharp _ B) at hu
  rw [hu]
  unfold frequencyShiftedGaussianProposal
  rw [← hermPhysicalCoordinates_smul]
  apply congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH)
  ext i j
  rw [sharp_gibbsDiag_eq_exponential_conj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hscalar (x y : ℝ) : Real.exp ((-β / 4)*x) * dllGaussianFilter β (x-y) * Real.exp ((β / 4)*y) =
      Real.exp (1/8) * dllGaussianFilter β (x-y + (1/β)) := by
    simp only [dllGaussianFilter, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hc := congrArg Complex.ofReal (hscalar (hH.eigenvalues i) (hH.eigenvalues j))
  simp only [Complex.ofReal_mul] at hc
  simp only [B, bohrMultiplier, Matrix.smul_apply, smul_eq_mul]
  linear_combination (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) * hc

theorem sharp_physicalFilteredProposal_opNorm_le (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (A : Operator D) :
    ‖sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A)‖ ≤ Real.exp (1/8) * ‖A‖ := by
  rw [sharp_physicalFilteredProposal_eq_shift _ _ hb, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (frequencyShiftedGaussianProposal_opNorm_le _ _ _ _ _) (Real.exp_pos _).le

omit [NeZero D] in
/-- Completing the proposal-filter square for the flat thermal factor. -/
theorem flat_physicalFilteredProposal_eq_shift (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (A : Operator D) :
    flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A) =
      (Real.exp (1/8) : ℂ) • frequencyShiftedGaussianProposal H hH β (-(1/β)) A := by
  let B := bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ)) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)
  have hu := flat_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β) B
    (hermUnitary_star_mul H hH) (gibbsDiag_nonneg _ _) (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  rw [physicalFilteredProposal_eq_spectralMultiplier]
  change flat (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) = _
  change flat (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH B) =
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (flat _ B) at hu
  rw [hu]
  unfold frequencyShiftedGaussianProposal
  rw [← hermPhysicalCoordinates_smul]
  apply congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH)
  ext i j
  rw [flat_gibbsDiag_eq_exponential_conj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hscalar (x y : ℝ) : Real.exp ((β / 4)*x) * dllGaussianFilter β (x-y) * Real.exp ((-β / 4)*y) =
      Real.exp (1/8) * dllGaussianFilter β (x-y + (-(1/β))) := by
    simp only [dllGaussianFilter, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hc := congrArg Complex.ofReal (hscalar (hH.eigenvalues i) (hH.eigenvalues j))
  simp only [Complex.ofReal_mul] at hc
  simp only [B, bohrMultiplier, Matrix.smul_apply, smul_eq_mul]
  linear_combination (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) * hc

theorem flat_physicalFilteredProposal_opNorm_le (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (A : Operator D) :
    ‖flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A)‖ ≤ Real.exp (1/8) * ‖A‖ := by
  rw [flat_physicalFilteredProposal_eq_shift _ _ hb, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (frequencyShiftedGaussianProposal_opNorm_le _ _ _ _ _) (Real.exp_pos _).le

/-- Complete original normalized DLL parent with its physical time mass 1/2. -/
theorem physicalDllPlainEnergy_le_fusedCap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hb : β ≠ 0)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      2 * Real.exp (1/4) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let ρ := hermGibbs H hH β
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) X
  let m := Real.exp (1/8)
  have hm : m*m = Real.exp (1/4) := by rw [← Real.exp_add]; norm_num
  have hrow (p : Fin n × Fin 3) :=
    kmsNorm_commutator_le_sharp_flat (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
      (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
  have hnorm (p : Fin n × Fin 3) : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p‖ = 1 :=
    opNorm_eq_one_of_hermitian_involution _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p)
  have hg : physicalPauliFilteredGradient n H hH β Y ≤
      ∑ _p : Fin n × Fin 3, (2*m*kmsNorm ρ Y)^2 := by
    apply Finset.sum_le_sum
    intro p _
    rw [← kmsNorm_sq_eq_kmsInner_re_source]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ 2
    apply (hrow p).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hs := sharp_physicalFilteredProposal_opNorm_le H hH hb (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    have hf := flat_physicalFilteredProposal_opNorm_le H hH hb (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    rw [hnorm, mul_one] at hs hf
    change _ ≤ 2 * Real.exp (1/8)
    linarith
  rw [physicalDllPlainEnergy_eq_filteredGradient hn, hsInner_thermalSandwich,
    ← kmsNorm_sq_eq_kmsInner_re_source]
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1/(6*(n:ℝ)))).trans
  simp only [Finset.sum_const, Finset.card_univ, Qatlib.Concepts.GibbsSource.SourceForms.card_localPauliLabels, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  change _ ≤ 2 * Real.exp (1/4) * kmsNorm ρ Y ^ 2
  rw [← hm]
  field_simp
  ring_nf
  exact le_rfl

/-- Normalized complete Gaussian frame cap, with its original CKG prefactor. -/
theorem physicalCkgPlainEnergy_le_fusedCap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1/Real.sqrt 2) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let B := 2 * Real.exp (1/4) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re
  have hc : Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 * Real.exp (1/4)) = 1 / Real.sqrt 2 := by
    unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgC
    rw [show -(1:ℝ)/4 = -(1/4) by ring, Real.exp_neg]
    field_simp
  rw [physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved, ← hc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
  calc
    _ ≤ ∫ _t : ℝ, B ∂ckgPhaseMeasure β := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => physicalDllPlainEnergy_nonneg _ _ _ _ _)
        (integrable_const B)
      apply ae_of_all
      intro t
      exact (physicalDllPlainEnergy_le_fusedCap hn H hH hβ.ne' _).trans_eq (by rw [hsInner_physicalRealTimeEvolution])
    _ = _ := by simp [B]

theorem physicalCkgDampedEnergy_le_fusedCap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1/Real.sqrt 2) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let B := (1/Real.sqrt 2) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re
  rw [physicalCkgDampedEnergy_eq_timePlainAverage hβ]
  calc
    _ ≤ ∫ t : ℝ, (2*sechTimeDensity β t)*B := by
      apply integral_mono (physicalCkgTimePlainEnergy_sech_integrable hβ _ _ _ _)
        (((sechTimeDensity_integrable hβ).const_mul 2).mul_const B)
      intro t
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
      rw [physicalCkgTimePlainEnergy_eq_evolved]
      exact (physicalCkgPlainEnergy_le_fusedCap hn H hH hβ _).trans_eq (by rw [hsInner_physicalRealTimeEvolution])
    _ = _ := by rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

/-- A gap-floor transfer for the normalized physical parents with no Hamiltonian norm input. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_fusedCutoff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β g : ℝ}
    (hβ : 0 < β) (hg : 0 < g)
    (hfloor : g ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β) :
    g / (2 * Real.exp (Real.pi^2/4) * (Real.sqrt Real.pi *
      Real.exp (4 * (Real.log (1 + 16 * Real.exp (Real.pi^2/4) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC *
        (2 * Real.exp (1/4)) / (Real.pi*g)) / Real.pi)^2))) ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  let B := 2 * Real.exp (1/4)
  let R := ckgHalfGapRadius β B g
  let M := Real.exp (Real.pi^2/4)
  have hcmp := physicalCkgGaps_le_affine_of_energy hn H hH hβ
    (M * clockCutoffRatio β R) (M * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * B)) (by
      intro X
      apply (physicalCkgDampedEnergy_le_clockCutoff_of_bound H hH hβ R
        (B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ?_).trans_eq
      · dsimp [M]; ring
      · intro t
        rw [physicalDllTimePlainEnergy_eq_evolved]
        exact (physicalDllPlainEnergy_le_fusedCap hn H hH hβ.ne' _).trans_eq
          (by rw [hsInner_physicalRealTimeEvolution]))
  have ht := ckgHalfGapRadius_tail hβ (show 0 ≤ B by dsimp [B]; positivity) hg
  have hcut : g / (2 * M * clockCutoffRatio β R) ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β := by
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (clockCutoffRatio_pos hβ R))).mpr
    change M * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * B) ≤ g/2 at ht
    linarith only [hfloor,hcmp,ht]
  dsimp only [R, ckgHalfGapRadius] at hcut
  rw [div_mul_eq_mul_div, mul_div_assoc, clockCutoffRatio_scaled hβ] at hcut
  exact hcut

end QuantumAlgorithmResearch.GibbsParentHamiltonian
