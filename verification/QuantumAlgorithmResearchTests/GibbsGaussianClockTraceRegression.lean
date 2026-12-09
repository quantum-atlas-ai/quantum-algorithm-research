import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockTrace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsGaussianClockTraceRegression

set_option warningAsError true

noncomputable section

theorem actual_time_conjugation {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((sourceClockTimeEquiv H hH t).conj
        (physicalDllPlainParentOp H hH β A) X)).re :=
  GaussianClockTrace.physicalDllTimePlainEnergy_eq_conjugated_parent H hH β t A X

/-- Arbitrary complex source families and test vectors are permitted here. -/
theorem arbitrary_clock_integrable {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t => physicalDllTimePlainEnergy H hH β t A X) μ :=
  GaussianClockTrace.physicalDllTimePlainEnergy_probability_integrable H hH β A X μ

theorem full_trace_conserved {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t A (matUnit i j 1) ∂μ) =
      (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re :=
  GaussianClockTrace.sum_probabilityClockEnergy_matrixUnits H hH β A μ

theorem opposite_time_trace {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β (-t) A (matUnit i j 1) ∂μ) =
      (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A))).re :=
  GaussianClockTrace.sum_reparam_probabilityClockEnergy_matrixUnits H hH β A μ
    (fun t => -t) (by fun_prop)

theorem zero_parameter_integrable {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian)
    (A : P → Operator D) (X : Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t => physicalDllTimePlainEnergy H hH 0 t A X) μ :=
  GaussianClockTrace.physicalDllTimePlainEnergy_probability_integrable H hH 0 A X μ

theorem literal_six_source_cap
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t
      (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
      (matUnit i j 1) ∂μ) ≤ 16 :=
  GaussianClockTrace.literalTwoQubit_probabilityClock_trace_le_sixteen H hH β μ

theorem arbitrary_qubit_clock_cap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (matUnit i j 1) ∂μ) ≤ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 :=
  GaussianClockTrace.physicalLocalPauli_probabilityClock_trace_le hn H hH β μ

theorem actual_three_level_clock_cap
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ (matUnit i j 1)) ≤ 16 :=
  GaussianClockTrace.threeLevel_clockEnergy_trace_le_sixteen σ β S s hβ μ

#print axioms actual_time_conjugation
#print axioms arbitrary_clock_integrable
#print axioms full_trace_conserved
#print axioms opposite_time_trace
#print axioms zero_parameter_integrable
#print axioms literal_six_source_cap
#print axioms arbitrary_qubit_clock_cap
#print axioms actual_three_level_clock_cap

end

end QuantumAlgorithmResearchTests.GibbsGaussianClockTraceRegression
