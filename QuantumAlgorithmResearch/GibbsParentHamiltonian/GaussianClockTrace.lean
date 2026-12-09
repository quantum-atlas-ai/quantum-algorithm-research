import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianThermalContraction
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleClockGapTimeInvariant
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ContinuousTwoClockGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSpectralTraceLeakage
import Mathlib.LinearAlgebra.Trace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-!
# Exact trace conservation for arbitrary physical probability clocks

The sum of actual clock-averaged Rayleigh energies over all matrix units
equals the trace of the original normalized DLL parent. Integrability is
proved from positivity and the complete trace cap, without a moment condition.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockTrace

open GaussianThermalContraction

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

variable {D : ℕ}

def matrixVectorEquiv : Operator D ≃ₗ[ℂ] ((Fin D × Fin D) → ℂ) where
  toFun := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector
  invFun := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector
  left_inv := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_vector
  right_inv := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_unvector
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem sourceSuperMatrix_trace_eq_linearTrace (L : Operator D →ₗ[ℂ] Operator D) :
    Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L) = LinearMap.trace ℂ (Operator D) L := by
  have he : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L).toLin' = matrixVectorEquiv.conj L := by
    apply LinearMap.ext
    intro x
    change Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L *ᵥ x = Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x))
    simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_unvector] using Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_mulVec L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x)
  rw [← Matrix.trace_toLin'_eq, he, LinearMap.trace_conj']

theorem sourceSuperMatrix_trace_conj (L : Operator D →ₗ[ℂ] Operator D)
    (e : Operator D ≃ₗ[ℂ] Operator D) :
    Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (e.conj L)) = Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L) := by
  rw [sourceSuperMatrix_trace_eq_linearTrace, sourceSuperMatrix_trace_eq_linearTrace,
    LinearMap.trace_conj']

theorem sourceTrace_eq_matrixUnit_sum (L : Operator D →ₗ[ℂ] Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace L = ∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (matUnit i j 1) (L (matUnit i j 1))).re := by
  simp only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Matrix.trace, Matrix.diag_apply,
    Complex.re_sum, Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left]

variable [NeZero D]
variable {P : Type*} [Fintype P]

/-- The conjugated actual parent has exactly the existing time-phased
physical energy, including its source mass and the minus-time input convention. -/
theorem physicalDllTimePlainEnergy_eq_conjugated_parent
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((sourceClockTimeEquiv H hH t).conj
        (physicalDllPlainParentOp H hH β A) X)).re := by
  let e := sourceClockTimeEquiv H hH t
  let L := physicalDllPlainParentOp H hH β A
  have he (Y Z : Operator D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e Y) (e Z) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Z :=
    hsInner_physicalRealTimeEvolution H hH t Y Z
  have hid (Y Z : Operator D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (e Z) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e.symm Y) Z := by
    conv_lhs => rw [← e.apply_symm_apply Y, he]
  rw [physicalDllTimePlainEnergy_eq_evolved, physicalDllPlainEnergy_eq_parentOp]
  change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (e.symm X) (L (e.symm X))).re =
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (e (L (e.symm X)))).re
  rw [hid]

/-- Pointwise trace conservation under the actual physical time action. -/
theorem sum_physicalDllTimePlainEnergy_matrixUnits
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) :
    (∑ i, ∑ j, physicalDllTimePlainEnergy H hH β t A (matUnit i j 1)) =
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) := by
  simp_rw [physicalDllTimePlainEnergy_eq_conjugated_parent]
  rw [← sourceTrace_eq_matrixUnit_sum]
  unfold Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace
  rw [sourceSuperMatrix_trace_conj]

theorem physicalDllTimePlainEnergy_nonneg
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    0 ≤ physicalDllTimePlainEnergy H hH β t A X := by
  rw [physicalDllTimePlainEnergy_eq_evolved]
  exact physicalDllPlainEnergy_nonneg H hH β A _

/-- A finite, time-independent bound on every full-space test vector. -/
theorem physicalDllTimePlainEnergy_le_trace
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t A X ≤
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [physicalDllTimePlainEnergy_eq_evolved, physicalDllPlainEnergy_eq_parentOp]
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_positive_cap (physicalDllPlainParentOp H hH β A)
    (physicalDllPlainParentOp_selfAdjoint H hH β A)
    (physicalDllPlainParentOp_nonneg H hH β A) (physicalRealTimeEvolution H hH (-t) X)
  simpa only [hsInner_physicalRealTimeEvolution] using h

/-- Every individual actual time-energy is integrable for every probability
clock, without support or moment restrictions. -/
theorem physicalDllTimePlainEnergy_probability_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t => physicalDllTimePlainEnergy H hH β t A X) μ := by
  apply Integrable.of_bound
    (C := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
  · exact ((physicalDllTimePlainEnergy_joint_continuous H hH β A).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (physicalDllTimePlainEnergy_nonneg H hH β t A X)]
    exact physicalDllTimePlainEnergy_le_trace H hH β t A X

/-- The full trace of the arbitrary-clock quadratic form is exactly the
original plain-parent trace, not merely bounded by a discretization. -/
theorem sum_probabilityClockEnergy_matrixUnits
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t A (matUnit i j 1) ∂μ) =
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) := by
  have hi (i j : Fin D) :=
    physicalDllTimePlainEnergy_probability_integrable H hH β A (matUnit i j 1) μ
  calc
    _ = ∫ t, ∑ i, ∑ j, physicalDllTimePlainEnergy H hH β t A (matUnit i j 1) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => hi i j)).symm
    _ = _ := by
      simp_rw [sum_physicalDllTimePlainEnergy_matrixUnits]
      simp


/-- A continuous time reparametrization includes the opposite-time convention
of the existing three-level invariant forms. No bound on its values is needed. -/
theorem physicalDllTimePlainEnergy_reparam_probability_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : ℝ → ℝ) (hτ : Continuous τ) :
    Integrable (fun t => physicalDllTimePlainEnergy H hH β (τ t) A X) μ := by
  apply Integrable.of_bound
    (C := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
  · exact ((physicalDllTimePlainEnergy_joint_continuous H hH β A).comp
      (hτ.prodMk continuous_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (physicalDllTimePlainEnergy_nonneg H hH β (τ t) A X)]
    exact physicalDllTimePlainEnergy_le_trace H hH β (τ t) A X

theorem sum_reparam_probabilityClockEnergy_matrixUnits
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : ℝ → ℝ) (hτ : Continuous τ) :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β (τ t) A (matUnit i j 1) ∂μ) =
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (physicalDllPlainParentOp H hH β A) := by
  have hi (i j : Fin D) :=
    physicalDllTimePlainEnergy_reparam_probability_integrable
      H hH β A (matUnit i j 1) μ τ hτ
  calc
    _ = ∫ t, ∑ i, ∑ j, physicalDllTimePlainEnergy H hH β (τ t) A (matUnit i j 1) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => hi i j)).symm
    _ = _ := by
      simp_rw [sum_physicalDllTimePlainEnergy_matrixUnits]
      simp

theorem normalized_probabilityClock_trace_le_dimension_sq
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (hA : ∀ p, (A p).IsHermitian)
    (hframe : ∑ p, (A p)ᴴ * A p = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t A (matUnit i j 1) ∂μ) ≤
      (D : ℝ)^2 := by
  rw [sum_probabilityClockEnergy_matrixUnits]
  exact physicalDllPlainParent_trace_le_dimension_sq H hH β A hA hframe

theorem literalTwoQubit_probabilityClock_trace_le_sixteen
    (H : Operator 4) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t
      (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
      (matUnit i j 1) ∂μ) ≤ 16 := by
  rw [sum_probabilityClockEnergy_matrixUnits]
  exact literalTwoQubitDllPlainParent_trace_le_sixteen H hH β


theorem physicalLocalPauli_probabilityClock_trace_le {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, ∫ t, physicalDllTimePlainEnergy H hH β t
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (matUnit i j 1) ∂μ) ≤ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 := by
  rw [sum_probabilityClockEnergy_matrixUnits]
  exact physicalLocalPauliDllPlainParent_trace_le hn H hH β

/-- The already defined three-level clock form itself has full trace at most
sixteen. The only nonzero-beta premise comes from its energy rescaling bridge. -/
theorem threeLevel_clockEnergy_trace_le_sixteen
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ (matUnit i j 1)) ≤ 16 := by
  simp_rw [ThreeLevelInvariant.clockEnergy_eq_physicalTimeAverage σ β S s hβ]
  rw [sum_reparam_probabilityClockEnergy_matrixUnits _ _ _ _ μ
    (fun t => -t) (by fun_prop)]
  exact literalTwoQubitDllPlainParent_trace_le_sixteen _ _ β

#print axioms threeLevel_clockEnergy_trace_le_sixteen
#print axioms physicalLocalPauli_probabilityClock_trace_le
#print axioms sum_reparam_probabilityClockEnergy_matrixUnits
#print axioms sourceSuperMatrix_trace_eq_linearTrace
#print axioms sourceSuperMatrix_trace_conj
#print axioms physicalDllTimePlainEnergy_eq_conjugated_parent
#print axioms sum_physicalDllTimePlainEnergy_matrixUnits
#print axioms physicalDllTimePlainEnergy_probability_integrable
#print axioms sum_probabilityClockEnergy_matrixUnits
#print axioms literalTwoQubit_probabilityClock_trace_le_sixteen

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockTrace
