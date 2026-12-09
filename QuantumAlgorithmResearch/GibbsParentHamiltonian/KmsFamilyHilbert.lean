module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSymmetricTimeError
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliCoercivity
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Complete finite KMS families as actual Hilbert vectors

The Euclidean vector contains every proposal label and every entry of the
same quarter-Gibbs sandwich. Its squared norm is exactly the complete sum
of squared KMS norms. Linear transport commutes with actual Gaussian
proposal averaging and preserves the original time covariance. No family
member, physical input or frequency component is projected out.
The domain's elementwise norm is used only for the existing Bochner
integral topology; all quantitative Hilbert norms are the stated exact
KMS sums, not entry-maximum or induced-norm replacements.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*} [Fintype P]

noncomputable def kmsFamilyVector (ρ : Operator D) (X : P → Operator D) :
    EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  WithLp.toLp 2 (fun a => thermalSandwich ρ (X a.1) a.2.1 a.2.2)

theorem kmsFamilyVector_norm_sq (ρ : Operator D) (X : P → Operator D) :
    ‖kmsFamilyVector ρ X‖ ^ 2 = ∑ p, kmsNorm ρ (X p) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [kmsFamilyVector, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [kmsNorm_sq_eq_kmsInner_re_source, ← hsInner_thermalSandwich, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
  simp only [Complex.normSq_eq_norm_sq]

omit [Fintype P] in
theorem kmsFamilyVector_add (ρ : Operator D) (X Y : P → Operator D) :
    kmsFamilyVector ρ (X + Y) = kmsFamilyVector ρ X + kmsFamilyVector ρ Y := by
  ext a
  simp [kmsFamilyVector, thermalSandwich, Matrix.mul_add, Matrix.add_mul]

omit [Fintype P] in
theorem kmsFamilyVector_smul (ρ : Operator D) (z : ℂ) (X : P → Operator D) :
    kmsFamilyVector ρ (z • X) = z • kmsFamilyVector ρ X := by
  ext a
  simp [kmsFamilyVector, thermalSandwich]

noncomputable def kmsFamilyVectorLinear (ρ : Operator D) :
    (P → Operator D) →ₗ[ℂ] EuclideanSpace ℂ (P × (Fin D × Fin D)) where
  toFun := kmsFamilyVector ρ
  map_add' := kmsFamilyVector_add ρ
  map_smul' := kmsFamilyVector_smul ρ

noncomputable def kmsFamilyVectorCLM (ρ : Operator D) :
    (P → Operator D) →L[ℂ] EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  (kmsFamilyVectorLinear ρ).toContinuousLinearMap

theorem kmsFamilyVectorCLM_apply (ρ : Operator D) (X : P → Operator D) :
    kmsFamilyVectorCLM ρ X = kmsFamilyVector ρ X := rfl

@[reducible] private noncomputable def gradientFamilyContinuousENorm : ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] gradientFamilyContinuousENorm

/-- Integrating an actual finite KMS family commutes with its Hilbert-space
vector realization. This is a linear transport, not a norm contraction. -/
theorem kmsFamilyVector_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ρ : Operator D) (X : α → P → Operator D)
    (hX : Integrable (ε := P → Fin D → Fin D → ℂ) X μ) :
    kmsFamilyVector ρ (∫ t, X t ∂μ) = ∫ t, kmsFamilyVector ρ (X t) ∂μ := by
  exact (kmsFamilyVectorCLM (P := P) ρ).integral_comp_comm hX |>.symm


noncomputable def kmsCommutatorVector (ρ : Operator D) (A : P → Operator D) (Y : Operator D) :
    EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  kmsFamilyVector ρ (fun p => A p * Y - Y * A p)

theorem kmsCommutatorVector_norm_sq (ρ : Operator D) (A : P → Operator D) (Y : Operator D) :
    ‖kmsCommutatorVector ρ A Y‖ ^ 2 =
      ∑ p, kmsNorm ρ (A p * Y - Y * A p) ^ 2 :=
  kmsFamilyVector_norm_sq ρ _

noncomputable def commutatorFamilyLinear (Y : Operator D) :
    (P → Operator D) →ₗ[ℂ] (P → Operator D) where
  toFun := fun A p => A p * Y - Y * A p
  map_add' := by
    intro A B
    funext p
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' := by
    intro z A
    funext p
    simp [smul_sub]

noncomputable def kmsCommutatorVectorCLM (ρ Y : Operator D) :
    (P → Operator D) →L[ℂ] EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  ((kmsFamilyVectorLinear ρ).comp (commutatorFamilyLinear Y)).toContinuousLinearMap

theorem kmsCommutatorVectorCLM_apply (ρ Y : Operator D) (A : P → Operator D) :
    kmsCommutatorVectorCLM ρ Y A = kmsCommutatorVector ρ A Y := rfl

omit [Fintype P] in
theorem kmsCommutatorVector_sub (ρ : Operator D) (A B : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector ρ (A - B) Y = kmsCommutatorVector ρ A Y - kmsCommutatorVector ρ B Y := by
  ext a
  simp [kmsCommutatorVector, kmsFamilyVector, thermalSandwich, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem integrable_kmsCommutatorVector {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ρ Y : Operator D) (A : α → P → Operator D)
    (hA : Integrable (ε := P → Fin D → Fin D → ℂ) A μ) :
    Integrable (fun t => kmsCommutatorVector ρ (A t) Y) μ :=
  (kmsCommutatorVectorCLM (P := P) ρ Y).integrable_comp hA

theorem continuous_kmsCommutatorVector {α : Type*} [TopologicalSpace α]
    (ρ Y : Operator D) {A : α → P → Operator D} (hA : Continuous A) :
    Continuous (fun s => kmsCommutatorVector ρ (A s) Y) :=
  (kmsCommutatorVectorCLM (P := P) ρ Y).continuous.comp hA

theorem hasDerivAt_kmsCommutatorVector {A : ℝ → P → Operator D} {A' : P → Operator D} {t : ℝ}
    (ρ Y : Operator D) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => kmsCommutatorVector ρ (A s) Y)
      (kmsCommutatorVector ρ A' Y) t := by
  let L := (kmsCommutatorVectorCLM (P := P) ρ Y).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt t hA
  exact h


theorem kmsCommutatorVector_smul_family (ρ : Operator D) (A : P → Operator D)
    (Y : Operator D) (z : ℂ) :
    kmsCommutatorVector ρ (z • A) Y = z • kmsCommutatorVector ρ A Y :=
  (kmsCommutatorVectorCLM (P := P) ρ Y).map_smul z A

/-- Time covariance is an equality of complete family Hilbert norms,
with the adjoint sign on the physical input time. -/
theorem kmsCommutatorVector_norm_evolved_family
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (Y : Operator D) :
    ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p)) Y‖ =
      ‖kmsCommutatorVector (hermGibbs H hH β) A (physicalRealTimeEvolution H hH (-t) Y)‖ := by
  have hs : ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p)) Y‖ ^ 2 =
      ‖kmsCommutatorVector (hermGibbs H hH β) A (physicalRealTimeEvolution H hH (-t) Y)‖ ^ 2 := by
    rw [kmsCommutatorVector_norm_sq, kmsCommutatorVector_norm_sq]
    apply Finset.sum_congr rfl
    intro p _
    rw [kmsNorm_commutator_evolved_input]
  nlinarith [norm_nonneg (kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (A p)) Y),
    norm_nonneg (kmsCommutatorVector (hermGibbs H hH β) A (physicalRealTimeEvolution H hH (-t) Y))]

/-- Exact Gaussian averaging of the complete family commutator vector,
without replacing the original filtered proposals or dropping labels. -/
theorem kmsCommutatorVector_physicalFilteredProposal_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p)) Y =
      ∫ t, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p)) Y ∂dllProposalMeasure β := by
  have hi : Integrable (fun t p => physicalRealTimeEvolution H hH t (A p)) (dllProposalMeasure β) := by
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β (A p)
  have heq : (fun p => physicalFilteredProposal H hH β (A p)) =
      ∫ t, (fun p => physicalRealTimeEvolution H hH t (A p)) ∂dllProposalMeasure β := by
    funext p
    rw [eval_integral (fun p => physicalRealTimeEvolution_dllProposal_integrable H hH β (A p))]
    exact physicalFilteredProposal_eq_gaussianIntegral H hH β (A p)
  rw [heq]
  exact ((kmsCommutatorVectorCLM (P := P) (hermGibbs H hH β) Y).integral_comp_comm hi).symm

/-- Scalar second-moment control under an actual probability measure. -/
theorem integral_sq_ge_sq_integral_source {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (r : α → ℝ)
    (hr : Integrable r μ) (hr2 : Integrable (fun t => r t ^ 2) μ) :
    (∫ t, r t ∂μ) ^ 2 ≤ ∫ t, r t ^ 2 ∂μ := by
  let m := ∫ t, r t ∂μ
  have hlin : Integrable (fun t => (2 * m) * r t) μ := hr.const_mul _
  have hc : Integrable (fun _t : α => m ^ 2) μ := integrable_const _
  have hnonneg : 0 ≤ ∫ t, (r t - m) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have heq : (∫ t, (r t - m) ^ 2 ∂μ) = (∫ t, r t ^ 2 ∂μ) - m ^ 2 := by
    have hf : (fun t => (r t - m) ^ 2) = (fun t => (r t ^ 2 - (2 * m) * r t) + m ^ 2) := by
      funext t
      ring
    rw [hf, integral_add (f := fun t => r t ^ 2 - (2 * m) * r t)
      (g := fun _ : α => m ^ 2) (hr2.sub hlin) hc,
      integral_sub (f := fun t => r t ^ 2) (g := fun t => (2 * m) * r t) hr2 hlin,
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change (∫ t, r t ^ 2 ∂μ) - (2 * m) * m + m ^ 2 = _
    ring
  rw [heq] at hnonneg
  dsimp only [m] at hnonneg
  linarith

/-- A complete Hilbert-vector average inherits a genuine relative second
moment bound. No componentwise maximum or dimension factor is introduced. -/
theorem norm_integral_sq_le_scalar_second_moment_source
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (V : α → E) (hV : Integrable V μ) (r : α → ℝ) (hr0 : ∀ t, 0 ≤ r t)
    (hr : Integrable r μ) (hr2 : Integrable (fun t => r t ^ 2) μ)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ t, ‖V t‖ ≤ B * r t) :
    ‖∫ t, V t ∂μ‖ ^ 2 ≤ B ^ 2 * ∫ t, r t ^ 2 ∂μ := by
  have hm0 : 0 ≤ ∫ t, r t ∂μ := integral_nonneg hr0
  have hn : ‖∫ t, V t ∂μ‖ ≤ B * ∫ t, r t ∂μ := by
    calc
      _ ≤ ∫ t, ‖V t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, B * r t ∂μ := integral_mono hV.norm (hr.const_mul B) hbound
      _ = _ := integral_const_mul B r
  calc
    _ ≤ (B * ∫ t, r t ∂μ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hm0)).mpr hn
    _ = B ^ 2 * (∫ t, r t ∂μ) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_sq_ge_sq_integral_source r hr hr2) (sq_nonneg _)

section ActualDuhamel
open scoped Matrix.Norms.Frobenius
theorem continuous_physicalRealTimeEvolution_source
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    Continuous (fun t : ℝ => physicalRealTimeEvolution H hH t A) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_physicalRealTimeEvolution H hH t A).continuousAt

/-- Exact Duhamel integral for the actual full matrix-exponential orbit.
The oriented interval formulation covers both positive and negative times. -/
theorem physicalRealTimeEvolution_sub_eq_commutator_integral
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH t A - A =
      ∫ s in (0 : ℝ)..t, Complex.I •
        (H * physicalRealTimeEvolution H hH s A -
          physicalRealTimeEvolution H hH s A * H) := by
  have hc := continuous_physicalRealTimeEvolution_source H hH A
  have hd : Continuous (fun s : ℝ => Complex.I •
      (H * physicalRealTimeEvolution H hH s A - physicalRealTimeEvolution H hH s A * H)) := by
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ Set.uIcc (0 : ℝ) t) => hasDerivAt_physicalRealTimeEvolution H hH s A)
    (hd.intervalIntegrable 0 t)
  simpa only [physicalRealTimeEvolution_zero] using h.symm


/-- Actual real-time evolution commutes with the same-H commutator. -/
theorem physicalRealTimeEvolution_commutator_hamiltonian
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH t (H * A - A * H) =
      H * physicalRealTimeEvolution H hH t A - physicalRealTimeEvolution H hH t A * H := by
  apply hermEnergyCoordinates_injective H hH
  ext i j
  rw [hermEnergyCoordinates_physicalRealTimeEvolution, hermEnergyCoordinates_commutator_entry]
  change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H * A - A * H) i j = _
  rw [hermEnergyCoordinates_commutator_entry, hermEnergyCoordinates_physicalRealTimeEvolution]
  change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
      (↑(hH.eigenvalues i - hH.eigenvalues j) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) =
    ↑(hH.eigenvalues i - hH.eigenvalues j) *
      (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j)
  ring

/-- Equivalent Duhamel form with the original first commutator transported
by the same unitary orbit; no proposal-commutation hypothesis. -/
theorem physicalRealTimeEvolution_sub_eq_evolved_commutator_integral
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH t A - A =
      ∫ s in (0 : ℝ)..t, Complex.I •
        physicalRealTimeEvolution H hH s (H * A - A * H) := by
  rw [physicalRealTimeEvolution_sub_eq_commutator_integral]
  simp_rw [physicalRealTimeEvolution_commutator_hamiltonian]

end ActualDuhamel

end QuantumAlgorithmResearch.GibbsParentHamiltonian
