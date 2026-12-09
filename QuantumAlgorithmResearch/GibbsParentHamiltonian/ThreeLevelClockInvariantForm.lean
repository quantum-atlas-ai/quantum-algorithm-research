import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm


/-!
# Actual population coordinates and clock-invariant source forms

All operators use the fixed complex three-projector model and the complete
six original Pauli sources. The finite scaled-stack certificate remains an
explicit hypothesis. No all-temperature Bernstein floor is postulated as an
axiom and no arbitrary external gap is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

open ThreeLevelPhysicalBridge

theorem timeConjugation_eq_physicalRealTimeEvolution (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (t : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation σ E t X =
      physicalRealTimeEvolution (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) t X := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeUnitary] using
    (physicalRealTimeEvolution_eq_populationConjugation σ E t X).symm

theorem invariantMass_physicalRealTimeEvolution (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (E : Fin 3 → ℝ) (t : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s
      (physicalRealTimeEvolution (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) t X) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X := by
  rw [← timeConjugation_eq_physicalRealTimeEvolution]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass_timeConjugation σ S s E t X

theorem plainEnergy_eq_physicalDllPlainEnergy (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X =
      physicalDllPlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X := by
  rw [ThreeLevelThermalBridge.physicalDllPlainEnergy_eq_actualGradient_mass]
  have hE : (fun i => β * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s i) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s :=
    funext (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies_dimensionless β S s hβ)
  rw [hE]
  rfl

theorem clockEnergy_eq_physicalTimeAverage (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (μ : Measure ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X =
      ∫ t : ℝ,
        physicalDllTimePlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
          (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
          (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ := by
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [physicalDllTimePlainEnergy_eq_evolved, neg_neg,
      ← timeConjugation_eq_physicalRealTimeEvolution]
    exact plainEnergy_eq_physicalDllPlainEnergy σ β S s hβ _

/-- Conditional comparison for the canonical physical DLL source-time forms.
The only model estimate is the explicit finite actual-scaled-stack certificate. -/
theorem physicalTimeAverage_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    (B/m) * (∫ t : ℝ,
      physicalDllTimePlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  rw [← clockEnergy_eq_physicalTimeAverage σ β S s hβ ν X,
    ← clockEnergy_eq_physicalTimeAverage σ β S s hβ μ X]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison σ β S s m B hm hB hcert μ ν X

theorem gibbsLine_eq_actual (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (X : Operator 4) :
    (∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) ↔
    (∃ c : ℂ, X = c • CFC.sqrt
      (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β)) := by
  let z : ℂ := (((ThreeLevelThermalBridge.quarterPartition σ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β)⁻¹ : ℂ)^2)
  have hz : z ≠ 0 := ThreeLevelThermalBridge.quarterPartition_inv_sq_ne_zero
    σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β
  have hroot := ThreeLevelThermalBridge.sqrt_hermGibbs_eq_gibbsRoot
    σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) β
  have hE : (fun i => β * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s i) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s :=
    funext (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies_dimensionless β S s hβ)
  rw [hE] at hroot
  change CFC.sqrt _ = z • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) at hroot
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c/z, ?_⟩
    rw [hroot, smul_smul, div_mul_cancel₀ c hz]
    exact hc
  · rintro ⟨c, hc⟩
    refine ⟨c*z, ?_⟩
    simpa only [hroot, smul_smul] using hc

theorem clockEnergy_eq_zero_iff_actualGibbs (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
          (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β) := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_eq_zero_iff σ β S s m B hm hcert μ X]
  exact gibbsLine_eq_actual σ β S s hβ X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actual_centered_decomposition
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass_timeConjugation
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_eq_scaledSource
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_928
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_34
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_eq_zero_iff
#print axioms physicalTimeAverage_comparison
#print axioms clockEnergy_eq_zero_iff_actualGibbs

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
