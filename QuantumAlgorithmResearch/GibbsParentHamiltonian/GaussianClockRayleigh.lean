import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockTrace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-!
# Gibbs-centered Rayleigh trials for every physical probability clock

The complete centered matrix-unit frame has total squared mass D² - 1.
Its actual energies retain the complete parent trace. A finite weighted
average therefore produces a nonzero Gibbs-orthogonal trial, without a
unique-kernel assumption. The original normalized two-qubit Pauli sources
give the uniform quotient cap 16 / 15.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh

open GaussianClockTrace GaussianThermalContraction

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section
variable {D : ℕ}

/-- Orthogonal centering in the full complex operator space. -/
def center (G X : Operator D) : Operator D :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection LinearMap.id G X

theorem center_formula (G X : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re = 1) :
    center G X = X - Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X • G := by
  rw [center, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection_apply]
  simp only [LinearMap.id_apply, hG, Complex.ofReal_one, div_one]

theorem center_properties (G X : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re = 1) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G (center G X) = 0 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (center G X) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (center G X) (center G X) := by
  have hp : 0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re := by
    simpa only [LinearMap.id_apply, hG] using (zero_lt_one : (0 : ℝ) < 1)
  exact (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection_properties LinearMap.id (fun _ _ => rfl)
    (fun _ => rfl) G hp X).2

theorem sourceTrace_identity :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (LinearMap.id : Operator D →ₗ[ℂ] Operator D) = (D : ℝ)^2 := by
  simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Matrix.trace, matUnit,
    Fintype.card_prod, pow_two]

theorem sum_center_matrixUnit_normSq (G : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re = 1) :
    (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (center G (matUnit i j 1))
      (center G (matUnit i j 1))).re) = (D : ℝ)^2 - 1 := by
  simp_rw [← (center_properties G _ hG).2]
  change (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit i j 1)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection LinearMap.id G (matUnit i j 1))).re) = _
  rw [← sourceTrace_eq_matrixUnit_sum, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_centered, sourceTrace_identity]
  simpa only [LinearMap.id_apply, hG] using (zero_lt_one : (0 : ℝ) < 1)

theorem selfAdjoint_energy_center (L : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (G X : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re = 1)
    (hLG : L G = 0) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (center G X) (L (center G X)) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X) := by
  rw [center_formula G X hG]
  simp only [map_sub, map_smul, hLG, smul_zero, sub_zero, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left]
  rw [← hL G X, hLG]
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- Weighted averaging allows zero weights and requires only nonnegative energies. -/
theorem exists_weighted_trial {ι : Type*} [Fintype ι]
    (weight energy : ι → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (he : ∀ i, 0 ≤ energy i)
    (hwpos : 0 < ∑ i, weight i) (hbound : ∑ i, energy i ≤ B) :
    ∃ i, 0 < weight i ∧ energy i ≤ (B / ∑ j, weight j) * weight i := by
  classical
  by_contra hn
  have hstrict (i : ι) (hi : 0 < weight i) :
      (B / ∑ j, weight j) * weight i < energy i :=
    lt_of_not_ge (fun h => hn ⟨i, hi, h⟩)
  have hle (i : ι) : (B / ∑ j, weight j) * weight i ≤ energy i := by
    by_cases hi : 0 < weight i
    · exact (hstrict i hi).le
    · have hz : weight i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
      simpa [hz] using he i
  have hex : ∃ i, 0 < weight i := by
    by_contra! hn
    have hh : ∑ i, weight i ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨i, hi⟩ := hex
  have hh := Finset.sum_lt_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hle i)
    ⟨i, Finset.mem_univ i, hstrict i hi⟩
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hwpos.ne'] at hh
  exact (not_lt_of_ge hbound) hh

variable [NeZero D]
variable {P : Type*} [Fintype P]

/-- The genuine Gibbs kernel removes both cross terms at every physical time. -/
theorem physicalDllTimePlainEnergy_center
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A (center (CFC.sqrt (hermGibbs H hH β)) X) =
      physicalDllTimePlainEnergy H hH β t A X := by
  let G := CFC.sqrt (hermGibbs H hH β)
  let e := sourceClockTimeEquiv H hH (-t)
  have he : e (center G X) = center G (e X) := by
    rw [center_formula G X (sourceGibbsRoot_normSq H hH β),
      center_formula G (e X) (sourceGibbsRoot_normSq H hH β), map_sub, map_smul]
    have hg : e G = G := physicalRealTimeEvolution_gibbsRoot_nodes H hH β (-t)
    have hi : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G (e X) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X := by
      conv_lhs => arg 1; rw [← hg]
      exact hsInner_physicalRealTimeEvolution H hH (-t) G X
    rw [hg, hi]
  rw [physicalDllTimePlainEnergy_eq_evolved, physicalDllTimePlainEnergy_eq_evolved,
    physicalDllPlainEnergy_eq_parentOp, physicalDllPlainEnergy_eq_parentOp]
  change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e (center G X)) (physicalDllPlainParentOp H hH β A
    (e (center G X)))).re = _
  rw [he, selfAdjoint_energy_center _ (physicalDllPlainParentOp_selfAdjoint H hH β A)
    G (e X) (sourceGibbsRoot_normSq H hH β)
    (physicalDllPlainParentOp_gibbsRoot H hH β A)]
  rfl

/-- A nonzero centered matrix unit has averaged Rayleigh quotient at most
the actual full parent trace divided by the complement dimension. -/
theorem exists_centered_matrixUnit_trial
    (hD : 1 < D) (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : ℝ → ℝ) (hτ : Continuous τ) :
    ∃ i j : Fin D,
      let X := center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1)
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (τ t) A X ∂μ) ≤
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) / ((D : ℝ)^2 - 1)) *
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let G := CFC.sqrt (hermGibbs H hH β)
  let X := fun a : Fin D × Fin D => center G (matUnit a.1 a.2 1)
  let weight := fun a => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X a) (X a)).re
  let energy := fun a => ∫ t, physicalDllTimePlainEnergy H hH β (τ t) A (X a) ∂μ
  have hdim : 0 < (D : ℝ)^2 - 1 := by
    have hh : (1 : ℝ) < D := by exact_mod_cast hD
    nlinarith
  have hw : ∑ a, weight a = (D : ℝ)^2 - 1 := by
    simpa only [weight, X, Fintype.sum_prod_type] using
      sum_center_matrixUnit_normSq G (sourceGibbsRoot_normSq H hH β)
  have he : ∑ a, energy a = Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) := by
    dsimp only [energy, X, G]
    simp_rw [physicalDllTimePlainEnergy_center]
    rw [Fintype.sum_prod_type, sum_reparam_probabilityClockEnergy_matrixUnits
      H hH β A μ τ hτ]
  obtain ⟨a, hapos, habound⟩ := exists_weighted_trial weight energy
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A))
    (fun a => Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg _)
    (fun a => integral_nonneg (fun t => physicalDllTimePlainEnergy_nonneg
      H hH β (τ t) A (X a)))
    (by rw [hw]; exact hdim) he.le
  rw [hw] at habound
  exact ⟨a.1, a.2, (center_properties G _ (sourceGibbsRoot_normSq H hH β)).1,
    hapos, habound⟩

/-- A probability-clock trial for every normalized Hermitian source frame.
This statement does not require uniqueness of the Gibbs kernel. -/
theorem normalized_probabilityClock_trial
    (hD : 1 < D) (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (hA : ∀ p, (A p).IsHermitian)
    (hframe : ∑ p, (A p)ᴴ * A p = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ → ℝ) (hτ : Continuous τ) :
    ∃ X : Operator D,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (τ t) A X ∂μ) ≤
        ((D : ℝ)^2 / ((D : ℝ)^2 - 1)) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  obtain ⟨i, j, ho, hp, he⟩ := exists_centered_matrixUnit_trial hD H hH β A μ τ hτ
  refine ⟨center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1), ho, hp,
    he.trans ?_⟩
  have hdim : 0 ≤ (D : ℝ)^2 - 1 := by
    have hh : (1 : ℝ) < D := by exact_mod_cast hD
    nlinarith
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (physicalDllPlainParent_trace_le_dimension_sq H hH β A hA hframe) hdim) hp.le

/-- The literal original six Pauli sources supply an actual full complex
Gibbs-orthogonal trial with Rayleigh quotient at most sixteen fifteenths. -/
theorem literalTwoQubit_probabilityClock_trial
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ → ℝ) (hτ : Continuous τ) :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (τ t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) ≤
        (16 / 15 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  have h := normalized_probabilityClock_trial (by norm_num : 1 < 4) H hH β
    (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
    normalized_literal_source_isHermitian normalized_literal_source_frame μ τ hτ
  norm_num at h
  exact h


theorem literalTwoQubit_probabilityClock_quotient_le
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ → ℝ) (hτ : Continuous τ) :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (τ t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) /
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (16 / 15 : ℝ) := by
  obtain ⟨X, ho, hp, he⟩ := literalTwoQubit_probabilityClock_trial H hH β μ τ hτ
  exact ⟨X, ho, hp, (div_le_iff₀ hp).mpr he⟩

theorem physicalLocalPauli_probabilityClock_trial {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ → ℝ) (hτ : Continuous τ) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (τ t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∂μ) ≤
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 / ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 - 1)) *
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  normalized_probabilityClock_trial (one_lt_localPauliDimension hn) H hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_isHermitian n)
    (Qatlib.Concepts.GibbsSource.SourceForms.sum_normalizedLocalPauli_adjoint_mul hn) μ τ hτ

theorem literalTwoQubit_probabilityClock_formGap_le
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ → ℝ) (hτ : Continuous τ)
    (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => ∫ t, physicalDllTimePlainEnergy H hH β (τ t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ)
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ (16 / 15 : ℝ) := by
  obtain ⟨X, ho, hp, he⟩ := literalTwoQubit_probabilityClock_trial H hH β μ τ hτ
  have hh := hgap X
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, ho, Complex.normSq_zero, zero_div, sub_zero] at hh
  exact le_of_mul_le_mul_right (hh.trans he) hp

/-- The actual three-level clock form has a nonzero trial perpendicular to
its literal Gibbs root, with the same physical sixteen-fifteenths cap. -/
theorem threeLevel_clockEnergy_trial
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X ≤ (16 / 15 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  let E := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s
  obtain ⟨X, ho, hp, he⟩ := literalTwoQubit_probabilityClock_trial
    (ThreeLevelPhysicalBridge.spectralHamiltonian σ E)
    (ThreeLevelPhysicalBridge.spectralHamiltonian_isHermitian σ E) β μ
    (fun t => -t) (by fun_prop)
  have hroot := ThreeLevelThermalBridge.sqrt_hermGibbs_eq_gibbsRoot σ E β
  have hE : (fun i => β * E i) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s :=
    funext (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies_dimensionless β S s hβ)
  rw [hE] at hroot
  rw [hroot, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left] at ho
  have hz := ThreeLevelThermalBridge.quarterPartition_inv_sq_ne_zero σ E β
  have horth := (mul_eq_zero.mp ho).resolve_left (star_ne_zero.mpr hz)
  refine ⟨X, horth, hp, ?_⟩
  rw [ThreeLevelInvariant.clockEnergy_eq_physicalTimeAverage σ β S s hβ]
  exact he

theorem threeLevel_clockEnergy_formGap_le
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) r) :
    r ≤ (16 / 15 : ℝ) := by
  obtain ⟨X, ho, hp, he⟩ := threeLevel_clockEnergy_trial σ β S s hβ μ
  have hh := hgap X
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, ho, Complex.normSq_zero, zero_div, sub_zero] at hh
  exact le_of_mul_le_mul_right (hh.trans he) hp

#print axioms exists_centered_matrixUnit_trial
#print axioms literalTwoQubit_probabilityClock_trial
#print axioms literalTwoQubit_probabilityClock_quotient_le
#print axioms physicalLocalPauli_probabilityClock_trial
#print axioms literalTwoQubit_probabilityClock_formGap_le
#print axioms threeLevel_clockEnergy_trial
#print axioms threeLevel_clockEnergy_formGap_le

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh
