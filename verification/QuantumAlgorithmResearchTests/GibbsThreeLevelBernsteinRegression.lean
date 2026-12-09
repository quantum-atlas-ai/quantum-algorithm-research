import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant


open Qatlib.Foundations.PureStateMath
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinRegression

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def upperDegree : Fin 5 → ℕ := ![4,4,2,2,2]
def elevatedDegree : Fin 5 → ℕ := ![4,9,2,3,3]

/-- The real certificate's rectangular sizes are checked inside the kernel. -/
theorem upper_coefficient_count : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex upperDegree) = 675 := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex, upperDegree, Fintype.card_pi, Fin.prod_univ_succ]

theorem largest_lower_coefficient_count :
    Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex elevatedDegree) = 2400 := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex, elevatedDegree, Fintype.card_pi, Fin.prod_univ_succ]

theorem physical_partition (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex elevatedDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight elevatedDegree index (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) = 1 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight_sum elevatedDegree (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc hS hs)

def sampleDegree : Fin 5 → ℕ := ![1,0,0,0,0]

def sampleRow (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sampleDegree) :
    Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => if j = 0 then 1 else if (index 0 : ℕ) = 0 then Complex.I else 1

def sampleCoefficient (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sampleDegree) : Matrix (Fin 2) (Fin 2) ℂ :=
  (sampleRow index)ᴴ * sampleRow index

/-- A nonconstant, genuinely complex coefficient family is consumed on the
entire physical domain, including either collision face. -/
theorem physical_rank_one_coefficients (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue sampleDegree sampleCoefficient (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)).PosSemidef := by
  apply Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_posSemidef sampleDegree sampleCoefficient (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc hS hs)
  intro index
  exact Matrix.posSemidef_conjTranspose_mul_self (sampleRow index)

theorem scalar_endpoint_selects_last :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue sampleDegree sampleCoefficient (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) =
      !![(1 : ℂ), 1; 1, 1] := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_zero_spacings]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sampleCoefficient, sampleRow, sampleDegree, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply]

/-- The actual 15-dimensional complex coordinate certificate may use
different lower and upper degrees. No HS-real restriction is inserted. -/
theorem actual_stack_from_two_degree_certificates (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (lowerCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex elevatedDegree → Matrix (Fin 15) (Fin 15) ℂ)
    (upperCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex upperDegree → Matrix (Fin 15) (Fin 15) ℂ)
    (coordinates : ℂ → ℂ → Operator 4 → Fin 15 → ℂ)
    (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hlowerIdentity : ∀ c d Y, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast order Y →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue elevatedDegree lowerCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (coordinates c d Y))
    (hupperIdentity : ∀ c d Y, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast order Y →
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue upperDegree upperCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (coordinates c d Y))
    (hlower : ∀ index, (lowerCoeff index).PosSemidef)
    (hupper : ∀ index, (upperCoeff index).PosSemidef) :
    ∀ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast order Y →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.scaledStackBounds_of_residual_coefficients order elevatedDegree upperDegree
    lowerCoeff upperCoeff coordinates 1 34 S s hS hs
    (by simpa only [one_mul] using hlowerIdentity) hupperIdentity hlower hupper
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds, one_mul] using h

theorem arbitrary_probability_clock_factor_34 (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (lowerCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex elevatedDegree → Matrix (Fin 15) (Fin 15) ℂ)
    (upperCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex upperDegree → Matrix (Fin 15) (Fin 15) ℂ)
    (coordinates : ℂ → ℂ → Operator 4 → Fin 15 → ℂ)
    (β S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hlowerIdentity : ∀ c d Y, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast order Y →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue elevatedDegree lowerCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (coordinates c d Y))
    (hupperIdentity : ∀ c d Y, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast order Y →
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare order S s c d Y =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue upperDegree upperCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) (coordinates c d Y))
    (hlower : ∀ index, (lowerCoeff index).PosSemidef)
    (hupper : ∀ index, (upperCoeff index).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy order β S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy order β S s μ X := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.clockEnergy_comparison_of_residual_coefficients order elevatedDegree upperDegree
    lowerCoeff upperCoeff coordinates 1 34 β S s (by norm_num) (by norm_num) hS hs
    (by simpa only [one_mul] using hlowerIdentity) hupperIdentity hlower hupper μ ν X
  simpa only [div_one] using h

#print axioms upper_coefficient_count
#print axioms largest_lower_coefficient_count
#print axioms physical_partition
#print axioms physical_rank_one_coefficients
#print axioms scalar_endpoint_selects_last
#print axioms actual_stack_from_two_degree_certificates
#print axioms arbitrary_probability_clock_factor_34

end

end QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinRegression
