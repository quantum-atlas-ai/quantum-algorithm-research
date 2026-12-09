import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Independent physical consumers of the unconditional scalar-corner certificate. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelWordDual
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCornerFormRegression

set_option autoImplicit false
set_option warningAsError true

theorem all_original_rows (k : Fin 6) (i j : Fin 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) = k ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) = i ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) = j :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceIndex_stackIndex k i j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.rowIndex_stackIndex k i j,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.columnIndex_stackIndex k i j⟩

theorem complete_complex_source_quadratic (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram z =
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun _ => 0) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.cornerGram_quadratic_eq_actual_source σ z

/-- No external ScaledStackBounds, PSD or coordinate premise is supplied. -/
theorem actual_raw_bounds (c d : ℂ) (Y : Operator 4)
    (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast (Equiv.refl (Fin 3)) Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare (Equiv.refl (Fin 3)) 0 0 c d Y ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare (Equiv.refl (Fin 3)) 0 0 c d Y ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  simpa only [one_mul] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scalar_scaledStackBounds c d Y hY

theorem actual_normalized_source_mass (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) 0 0 X ≤
      (1/2 : ℝ) * ∑ k : Fin 6,
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies 0 0) k X) := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_eq_normalized_source]
  exact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scalar_plainEnergy_bounds X).1

theorem arbitrary_probability_clock_bounds (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) 0 0 X ≤
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 0 μ X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 0 μ X ≤
        (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) 0 0 X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scalar_clockEnergy_bounds β μ X

theorem beta_zero_clock_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) 0 0 0 μ X ≤
      (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) 0 0 X :=
  (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scalar_clockEnergy_bounds 0 μ X).2

theorem actual_scalar_kernel (β : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 0 μ X = 0 ↔
      ∃ c : ℂ, X = c • (1 : Operator 4) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.scalar_clockEnergy_kernel β μ X

/-- The endpoint has exact clock equality, so its factor34bound is conservative. -/
theorem scalar_clocks_equal (β : ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 0 ν X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 0 μ X := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_zero_spacings]

#print axioms all_original_rows
#print axioms complete_complex_source_quadratic
#print axioms actual_raw_bounds
#print axioms actual_normalized_source_mass
#print axioms arbitrary_probability_clock_bounds
#print axioms beta_zero_clock_bound
#print axioms actual_scalar_kernel
#print axioms scalar_clocks_equal

end QuantumAlgorithmResearchTests.GibbsThreeLevelCornerFormRegression
