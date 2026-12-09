import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh


/-!
# Actual normalized physical Rayleigh infima

The unit inputs are defined using the square root of the original normalized
Gibbs matrix. The energies use the original normalized six Pauli sources and
physical time argument -t. A nonzero partition scalar identifies the actual
Gibbs-orthogonal sphere with the exact spectral-coordinate sphere.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open ThreeLevelPhysicalBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

def physicalGibbsRoot (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) : Operator 4 :=
  CFC.sqrt (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
    (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β)

def physicalUnitInputs (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) : Set (Operator 4) :=
  {X | Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X = 1 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (physicalGibbsRoot σ β S s) X = 0}

def physicalPlainEnergy (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (X : Operator 4) : ℝ :=
  physicalDllPlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
    (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β
    (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X

def physicalClockEnergy (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (μ : Measure ℝ)
    (X : Operator 4) : ℝ :=
  ∫ t : ℝ, physicalDllTimePlainEnergy
    (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
    (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
    (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ

def physicalPlainGap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) : ℝ :=
  sInf (physicalPlainEnergy σ β S s '' physicalUnitInputs σ β S s)

def physicalClockGap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf (physicalClockEnergy σ β S s μ '' physicalUnitInputs σ β S s)

theorem physicalGibbsRoot_eq_scaled (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalGibbsRoot σ β S s =
      (((ThreeLevelThermalBridge.quarterPartition σ
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β)⁻¹ : ℂ)^2) •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) := by
  unfold physicalGibbsRoot
  rw [ThreeLevelThermalBridge.sqrt_hermGibbs_eq_gibbsRoot]
  have hE : (fun i => β * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s i) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s :=
    funext (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies_dimensionless β S s hβ)
  rw [hE]

/-- The actual Gibbs square root differs by a nonzero scalar, so its entire
complex Hilbert--Schmidt orthogonal complement is exactly the same. -/
theorem physicalGibbsRoot_inner_eq_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (X : Operator 4) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (physicalGibbsRoot σ β S s) X = 0 ↔
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0 := by
  let z : ℂ := (((ThreeLevelThermalBridge.quarterPartition σ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β)⁻¹ : ℂ)^2)
  have hz : z ≠ 0 := ThreeLevelThermalBridge.quarterPartition_inv_sq_ne_zero
    σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β
  have hroot : physicalGibbsRoot σ β S s =
      z • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) :=
    physicalGibbsRoot_eq_scaled σ β S s hβ
  have hzstar : star z ≠ 0 := by
    intro he
    apply hz
    simpa only [star_star, star_zero] using congrArg star he
  rw [hroot, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left]
  exact mul_eq_zero_iff_left hzstar

theorem physicalPlainEnergy_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (X : Operator 4) :
    physicalPlainEnergy σ β S s X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X :=
  (plainEnergy_eq_physicalDllPlainEnergy σ β S s hβ X).symm

theorem physicalClockEnergy_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X :=
  (clockEnergy_eq_physicalTimeAverage σ β S s hβ μ X).symm


theorem physicalUnitInputs_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalUnitInputs σ β S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s := by
  ext X
  simp only [physicalUnitInputs, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs,
    Set.mem_ofPred_eq, physicalGibbsRoot_inner_eq_zero σ β S s hβ]

theorem physicalUnitInputs_nonempty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    (physicalUnitInputs σ β S s).Nonempty := by
  rw [physicalUnitInputs_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs_nonempty σ S s

theorem physicalUnitInputs_isCompact (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    IsCompact (physicalUnitInputs σ β S s) := by
  rw [physicalUnitInputs_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs_isCompact σ S s

/-- The actual physical plain Rayleigh infimum is exactly the spectral one. -/
theorem physicalPlainGap_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalPlainGap σ β S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := by
  have he : physicalPlainEnergy σ β S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s :=
    funext (physicalPlainEnergy_eq σ β S s hβ)
  rw [physicalPlainGap, physicalUnitInputs_eq σ β S s hβ, he]
  rfl

/-- The actual probability-clock Rayleigh infimum uses the original -t energy. -/
theorem physicalClockGap_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) :
    physicalClockGap σ β S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ := by
  have he : physicalClockEnergy σ β S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ :=
    funext (physicalClockEnergy_eq σ β S s hβ μ)
  rw [physicalClockGap, physicalUnitInputs_eq σ β S s hβ, he]
  rfl

theorem physicalPlainGap_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalPlainGap σ β S s = physicalPlainEnergy σ β S s X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalPlainEnergy σ β S s X ≤ physicalPlainEnergy σ β S s Y := by
  simpa only [physicalUnitInputs_eq σ β S s hβ, physicalPlainGap_eq σ β S s hβ,
    physicalPlainEnergy_eq σ β S s hβ] using
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_attained σ S s

theorem physicalClockGap_nonneg (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) :
    0 ≤ physicalClockGap σ β S s μ := by
  rw [physicalClockGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_nonneg σ β S s μ

theorem physicalClockGap_dirac_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalClockGap σ β S s (Measure.dirac 0) = physicalPlainGap σ β S s := by
  rw [physicalClockGap_eq σ β S s hβ, physicalPlainGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_dirac_zero σ β S s

/-- A positive actual scaled-stack certificate gives an attained positive plain
minimum and the same quantitative comparison for the original physical infima. -/
theorem physicalGap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ (B/m) * physicalPlainGap σ β S s := by
  rw [physicalPlainGap_eq σ β S s hβ, physicalClockGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_comparison σ β S s m B hm hB hcert μ

theorem physicalClockGap_pairwise_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ (B/m) * physicalClockGap σ β S s μ := by
  rw [physicalClockGap_eq σ β S s hβ, physicalClockGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_pairwise_comparison σ β S s m B hm hB hcert μ ν

theorem physicalPlainGap_le_sixteen_fifteenths (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) :
    physicalPlainGap σ β S s ≤ (16/15 : ℝ) := by
  rw [physicalPlainGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_le_sixteen_fifteenths σ S s

theorem physicalClockGap_le_sixteen_fifteenths (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    physicalClockGap σ β S s μ ≤ (16/15 : ℝ) := by
  rw [physicalClockGap_eq σ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths σ β S s μ

private theorem sqrt_hermGibbs_congr (H K : Operator 4)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (β : ℝ) (h : H = K) :
    CFC.sqrt (hermGibbs H hH β) = CFC.sqrt (hermGibbs K hK β) := by
  cases h
  rfl

theorem physicalGibbsRoot_eq_of_spectralHamiltonian_eq
    (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t)) :
    physicalGibbsRoot σ β S s = physicalGibbsRoot τ β T t :=
  sqrt_hermGibbs_congr _ _ _ _ β hH

/-- Identical actual Hamiltonians define the same Gibbs-orthogonal unit set.
This statement needs no nonzero-beta hypothesis. -/
theorem physicalUnitInputs_eq_of_spectralHamiltonian_eq
    (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t)) :
    physicalUnitInputs σ β S s = physicalUnitInputs τ β T t := by
  unfold physicalUnitInputs
  rw [physicalGibbsRoot_eq_of_spectralHamiltonian_eq σ τ β S s T t hH]

theorem physicalPlainGap_eq_of_spectralHamiltonian_eq
    (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t)) :
    physicalPlainGap σ β S s = physicalPlainGap τ β T t := by
  have he : physicalPlainEnergy σ β S s = physicalPlainEnergy τ β T t := by
    funext X
    unfold physicalPlainEnergy
    simp only [hH]
  rw [physicalPlainGap, physicalPlainGap, he,
    physicalUnitInputs_eq_of_spectralHamiltonian_eq σ τ β S s T t hH]

theorem physicalClockGap_eq_of_spectralHamiltonian_eq
    (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t))
    (μ : Measure ℝ) :
    physicalClockGap σ β S s μ = physicalClockGap τ β T t μ := by
  have he : physicalClockEnergy σ β S s μ = physicalClockEnergy τ β T t μ := by
    funext X
    unfold physicalClockEnergy
    simp only [hH]
  rw [physicalClockGap, physicalClockGap, he,
    physicalUnitInputs_eq_of_spectralHamiltonian_eq σ τ β S s T t hH]

#print axioms physicalGibbsRoot_inner_eq_zero
#print axioms physicalUnitInputs_eq
#print axioms physicalPlainGap_eq
#print axioms physicalClockGap_eq
#print axioms physicalPlainGap_attained
#print axioms physicalGap_comparison
#print axioms physicalClockGap_pairwise_comparison
#print axioms physicalClockGap_le_sixteen_fifteenths
#print axioms physicalUnitInputs_eq_of_spectralHamiltonian_eq
#print axioms physicalPlainGap_eq_of_spectralHamiltonian_eq
#print axioms physicalClockGap_eq_of_spectralHamiltonian_eq

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
