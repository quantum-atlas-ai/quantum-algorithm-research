import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExponentialMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedCrossFamilyComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-!
# Physical Gaussian/sech cutoff conversion

The cutoff is applied to a common complete DLL orbit energy. On the window
the Gaussian density has an explicit positive minimum; outside it one pays
only the actual sech tail and the top of the plain DLL parent. There are no
locality, gap, temperature-scale or spacing assumptions. This bound uses the
existing upper comparison for the damped clocks; it is not the sharp
rearrangement envelope.
-/

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def phasePDF (β : ℝ) : ℝ → ℝ :=
  gaussianPDFReal 0 (NNReal.mk (β^2/8) (by positivity))

noncomputable def clockCutoffRatio (β R : ℝ) : ℝ := (2/β) / phasePDF β R
noncomputable def clockSechTail (β R : ℝ) : ℝ := ∫ t in (Set.Icc (-R) R)ᶜ, 2*sechTimeDensity β t

private theorem phaseVariance_ne_zero {β : ℝ} (hβ : 0 < β) :
    (NNReal.mk (β^2/8) (by positivity)) ≠ 0 := by
  intro h
  have hp : 0 < β^2/8 := by positivity
  exact hp.ne' (congrArg NNReal.toReal h)

theorem phasePDF_pos {β : ℝ} (hβ : 0 < β) (t : ℝ) : 0 < phasePDF β t :=
  gaussianPDFReal_pos _ _ _ (phaseVariance_ne_zero hβ)

theorem clockCutoffRatio_pos {β : ℝ} (hβ : 0 < β) (R : ℝ) : 0 < clockCutoffRatio β R :=
  div_pos (div_pos (by norm_num) hβ) (phasePDF_pos hβ R)

theorem clockCutoff_densities {β R t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Icc (-R) R) :
    2*sechTimeDensity β t ≤ clockCutoffRatio β R * phasePDF β t := by
  have hg : phasePDF β R ≤ phasePDF β t := by
    unfold phasePDF gaussianPDFReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    simp only [sub_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 := ht.1
    have h2 := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ t+R by linarith)]
  calc
    _ ≤ 2 / β := by
      unfold sechTimeDensity
      have hc := Real.one_le_cosh (2*Real.pi*t/β)
      have hp := Real.cosh_pos (2*Real.pi*t/β)
      field_simp
      linarith
    _ = clockCutoffRatio β R * phasePDF β R := by
      unfold clockCutoffRatio
      field_simp [(phasePDF_pos hβ R).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (clockCutoffRatio_pos hβ R).le

variable {D : ℕ} {P : Type*} [Fintype P]

/-- Exact fused top scale: spectral operator norm of the actual complete plain DLL parent. -/
noncomputable def dllClockTop (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) : ℝ := ‖Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A)‖

theorem physicalDllPlainEnergy_le_clockTop (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllPlainEnergy H hH β A X ≤ dllClockTop H hH β A * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let L := physicalDllPlainParentOp H hH β A
  let V := fun T : Operator D => WithLp.toLp 2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector T)
  have hv (S T : Operator D) : inner ℂ (V S) (V T) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner S T := by
    simp [V, PiLp.inner_apply, RCLike.inner_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector, Fintype.sum_prod_type, mul_comm]
  have hn : ‖V X‖^2 = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by rw [← hv]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  have hm := Matrix.l2_opNorm_mulVec (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L) (V X)
  change ‖WithLp.toLp 2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L *ᵥ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector X)‖ ≤ _ at hm
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_mulVec] at hm
  rw [physicalDllPlainEnergy_eq_parentOp]
  change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re ≤ dllClockTop H hH β A * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re
  calc
    _ ≤ ‖Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)‖ := Complex.re_le_norm _
    _ ≤ ‖V X‖ * ‖V (L X)‖ := by rw [← hv]; exact norm_inner_le_norm _ _
    _ ≤ ‖V X‖ * (dllClockTop H hH β A * ‖V X‖) :=
      mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by rw [← hn]; ring

section Physical
variable [NeZero D]

omit [NeZero D] in
private theorem timeEnergy_continuous (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    Continuous (fun t => physicalDllTimePlainEnergy H hH β t A X) := by
  unfold physicalDllTimePlainEnergy dllGaussianPlainForm
  exact continuous_finsetSum _ fun p _ => Complex.continuous_re.comp
    (continuous_wplainForm_bohrPhased _ _ _ _ _)

/-- Cutoff in the actual physical form. B is only a numerical upper bound on
the instantaneous DLL energy for this X; the unconditional specialization
below supplies it from the actual operator. -/
theorem physicalCkgDampedEnergy_le_clockCutoff_of_bound
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (R B : ℝ)
    (A : P → Operator D) (X : Operator D)
    (hB : ∀ t, physicalDllTimePlainEnergy H hH β t A X ≤ B) :
    physicalCkgDampedEnergy H hH β A X ≤ Real.exp (Real.pi^2/4) *
      (clockCutoffRatio β R * physicalCkgPlainEnergy H hH β A X +
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * B) := by
  let f := fun t => physicalDllTimePlainEnergy H hH β t A X
  let g := phasePDF β
  let p := fun t => 2*sechTimeDensity β t
  let S := Set.Icc (-R) R
  have hf := timeEnergy_continuous H hH β A X
  have hf0 (t : ℝ) : 0 ≤ f t := by
    dsimp only [f]
    rw [physicalDllTimePlainEnergy_eq_evolved]
    exact physicalDllPlainEnergy_nonneg _ _ _ _ _
  have hgi : Integrable g := integrable_gaussianPDFReal _ _
  have hg0 (t : ℝ) : 0 ≤ g t := (phasePDF_pos hβ t).le
  have hp0 (t : ℝ) : 0 ≤ p t := mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le
  have hpi : Integrable p := (sechTimeDensity_integrable hβ).const_mul 2
  have hgf : Integrable (fun t => g t * f t) := by
    refine (hgi.mul_const B).mono' ((measurable_gaussianPDFReal _ _).mul hf.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (hg0 t) (hf0 t))]
      exact mul_le_mul_of_nonneg_left (hB t) (hg0 t)
  have hpf : Integrable (fun t => p t * f t) := physicalDllTimePlainEnergy_sech_integrable hβ H hH A X
  have hwin : (∫ t in S, p t * f t) ≤ clockCutoffRatio β R * ∫ t, g t * f t := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hpf.integrableOn (hgf.const_mul (clockCutoffRatio β R)).integrableOn measurableSet_Icc ?_).trans ?_
    · intro t ht
      exact (mul_le_mul_of_nonneg_right (clockCutoff_densities hβ ht) (hf0 t)).trans_eq (mul_assoc ..)
    · exact setIntegral_le_integral (hgf.const_mul (clockCutoffRatio β R)) (Filter.Eventually.of_forall fun t =>
        mul_nonneg (clockCutoffRatio_pos hβ R).le (mul_nonneg (hg0 t) (hf0 t)))
  have htail : (∫ t in Sᶜ, p t * f t) ≤ clockSechTail β R * B := by
    refine (setIntegral_mono_on hpf.integrableOn (hpi.mul_const B).integrableOn measurableSet_Icc.compl ?_).trans_eq ?_
    · exact fun t _ => mul_le_mul_of_nonneg_left (hB t) (hp0 t)
    · exact integral_mul_const B _
  have hsplit := add_le_add hwin htail
  rw [integral_add_compl measurableSet_Icc hpf] at hsplit
  have hplain : physicalCkgPlainEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, g t * f t := by
    rw [physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved]
    unfold ckgPhaseMeasure
    rw [integral_gaussianReal_eq_integral_smul (phaseVariance_ne_zero hβ)]
    simp only [f, g, phasePDF, smul_eq_mul, physicalDllTimePlainEnergy_eq_evolved]
  apply (physicalCkgDampedEnergy_le_dllDampedEnergy H hH hβ A X).trans
  rw [physicalDllDampedEnergy_eq_sechAverage hβ, hplain]
  calc
    _ ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * _ :=
      mul_le_mul_of_nonneg_left hsplit (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (Real.exp_nonneg _))
    _ = _ := by ring

theorem physicalCkgDampedEnergy_le_clockCutoff
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (R : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ Real.exp (Real.pi^2/4) *
      (clockCutoffRatio β R * physicalCkgPlainEnergy H hH β A X +
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * (dllClockTop H hH β A * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)) := by
  apply physicalCkgDampedEnergy_le_clockCutoff_of_bound H hH hβ R _ A X
  intro t
  rw [physicalDllTimePlainEnergy_eq_evolved]
  exact (physicalDllPlainEnergy_le_clockTop H hH β A _).trans_eq
    (by rw [hsInner_physicalRealTimeEvolution])

end Physical

/-- Evaluate the affine form inequality on a genuine least-positive plain
eigenoperator. Its variance equals its whole HS norm, so the additive error
is paid once and no minimizing vector is selected inside a time integral. -/
theorem physicalCkgGaps_le_affine_of_energy {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (a b : ℝ) (hc : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      a * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X + b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      a * physicalLocalPauliCkgPlainPositiveGap n H hH β + b := by
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let L := physicalCkgPlainParentOp H hH β A
  let hL := physicalCkgPlainParentOp_selfAdjoint H hH β A
  obtain ⟨i, hi, he⟩ := physicalLocalPauliCkgPlainPositiveGap_attained hn H hH hβ
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i
  have hX : L X = (physicalLocalPauliCkgPlainPositiveGap n H hH β : ℂ) • X := by
    have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i
    change L X = (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i : ℂ) • X at h
    rw [← he]
    exact h
  have hX0 : X ≠ 0 := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i
  have horth := physicalCkgPlainParent_eigenvector_orthogonal H hH β A X
    (Complex.ofReal_ne_zero.mpr (physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ).ne') hX
  have hplain : physicalCkgPlainEnergy H hH β A X =
      physicalLocalPauliCkgPlainPositiveGap n H hH β * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
    rw [physicalCkgPlainEnergy_eq_parentOp]
    change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re = _
    rw [hX, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re]
  have hspec := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ X
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, horth] at hspec
  simp only [map_zero, zero_div, sub_zero] at hspec
  have hcut := hc X
  change _ ≤ a * physicalCkgPlainEnergy H hH β A X + _ at hcut
  rw [hplain] at hcut
  apply le_of_mul_le_mul_right _ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hX0)
  calc
    _ ≤ _ := hspec
    _ ≤ _ := hcut
    _ = _ := by ring

theorem physicalCkgGaps_le_clockCutoff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (R : ℝ) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤ Real.exp (Real.pi^2/4) *
      (clockCutoffRatio β R * physicalLocalPauliCkgPlainPositiveGap n H hH β +
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * clockSechTail β R * dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) := by
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  apply physicalCkgGaps_le_affine_of_energy hn H hH hβ
  intro X
  apply (physicalCkgDampedEnergy_le_clockCutoff H hH hβ R (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X).trans_eq
  ring
/-- Exponential Markov tail for the normalized physical sech clock. -/
theorem clockSechTail_le_exponential {β c R : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    (hbc : β*c < 2*Real.pi) :
    clockSechTail β R ≤ Real.exp (-c*R) * (8/(2*Real.pi-β*c)) := by
  let S : Set ℝ := (Set.Icc (-R) R)ᶜ
  let f : ℝ → ℝ := fun t => 2 * sechTimeDensity β t * Real.exp (c*|t|)
  have hi : Integrable f := sechTime_expMoment_integrable hβ hbc
  have hnon : ∀ t, 0 ≤ f t := fun t => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le) (Real.exp_nonneg _)
  have hp := (sechTimeDensity_integrable hβ).const_mul 2
  have hwin : (∫ t in S, 2*sechTimeDensity β t) ≤ ∫ t in S, Real.exp (-c*R)*f t := by
    apply setIntegral_mono_on hp.integrableOn (hi.const_mul _).integrableOn measurableSet_Icc.compl
    intro t ht
    have hR : R ≤ |t| := by
      by_contra! hn
      have hx := abs_lt.mp hn
      exact ht ⟨hx.1.le, hx.2.le⟩
    have he : 1 ≤ Real.exp (-c*R) * Real.exp (c*|t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [mul_nonneg hc (sub_nonneg.mpr hR)])
    simpa [f, mul_left_comm, mul_assoc, mul_comm] using
      (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le))
  change (∫ t in S, 2*sechTimeDensity β t) ≤ _
  refine hwin.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi (Filter.Eventually.of_forall hnon)).trans
    (integral_sechTime_expMoment_le hβ hbc)) (Real.exp_nonneg _)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
