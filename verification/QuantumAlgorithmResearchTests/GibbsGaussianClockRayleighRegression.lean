import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh
open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsGaussianClockRayleighRegression

set_option autoImplicit false
set_option warningAsError true

noncomputable section
variable {D : ℕ} [NeZero D]

theorem centered_frame_mass (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1))
      (center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1))).re) = (D : ℝ)^2 - 1 :=
  sum_center_matrixUnit_normSq _ (sourceGibbsRoot_normSq H hH β)

theorem actual_time_centering {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : P → Operator D)
    (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A (center (CFC.sqrt (hermGibbs H hH β)) X) =
      physicalDllTimePlainEnergy H hH β t A X :=
  physicalDllTimePlainEnergy_center H hH β t A X

theorem arbitrary_complex_source_trial {P : Type*} [Fintype P]
    (hD : 1 < D) (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ i j : Fin D,
      let X := center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1)
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β t A X ∂μ) ≤
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) / ((D : ℝ)^2 - 1)) *
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  exists_centered_matrixUnit_trial hD H hH β A μ id continuous_id

/-- A zero parent is allowed; the result is not a positive-eigenvalue assertion. -/
theorem empty_source_full_kernel_trial
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ i j : Fin 4,
      let X := center (CFC.sqrt (hermGibbs H hH β)) (matUnit i j 1)
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β t
        (fun k : Fin 0 => Fin.elim0 k) X ∂μ) ≤ 0 := by
  have h := exists_centered_matrixUnit_trial (by norm_num : 1 < 4) H hH β
    (fun k : Fin 0 => Fin.elim0 k) μ id continuous_id
  simpa [physicalDllPlainParentOp, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Matrix.trace] using h

theorem zero_temperature_parameter_trial
    (H : Operator 4) (hH : H.IsHermitian)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH 0)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH 0 t
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) ≤
        (16 / 15 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  literalTwoQubit_probabilityClock_trial H hH 0 μ id continuous_id

theorem actual_quotient_cap
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) /
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (16 / 15 : ℝ) :=
  literalTwoQubit_probabilityClock_quotient_le H hH β μ (fun t => -t) (by fun_prop)

theorem arbitrary_qubit_trial {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      (∫ t, physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∂μ) ≤
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 / ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 - 1)) *
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  physicalLocalPauli_probabilityClock_trial hn H hH β μ id continuous_id

theorem actual_formGap_cap
    (H : Operator 4) (hH : H.IsHermitian) (β r : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => ∫ t, physicalDllTimePlainEnergy H hH β t
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ)
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ (16 / 15 : ℝ) :=
  literalTwoQubit_probabilityClock_formGap_le H hH β μ id continuous_id r hgap

theorem actual_three_level_trial
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator 4,
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0 ∧
      0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X ≤ (16 / 15 : ℝ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  threeLevel_clockEnergy_trial σ β S s hβ μ

theorem actual_three_level_formGap_cap
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s r : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) r) :
    r ≤ (16 / 15 : ℝ) :=
  threeLevel_clockEnergy_formGap_le σ β S s hβ μ r hgap

#print axioms centered_frame_mass
#print axioms actual_time_centering
#print axioms arbitrary_complex_source_trial
#print axioms empty_source_full_kernel_trial
#print axioms zero_temperature_parameter_trial
#print axioms actual_quotient_cap
#print axioms arbitrary_qubit_trial
#print axioms actual_formGap_cap
#print axioms actual_three_level_trial
#print axioms actual_three_level_formGap_cap

end
end QuantumAlgorithmResearchTests.GibbsGaussianClockRayleighRegression
