import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
# Finite certificates for the reconstructed five-variable source

A certificate contains finite complex matrix coefficients, their positivity,
and two matrix reconstruction identities. The source, coordinates, metric,
thermal legs, physical normalization, and clock energies are fixed by the
actual model. No separate source or Rayleigh bound is a certificate field.
The full five-variable coefficient pool has not been certified here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCertificate
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant

open ThreeLevelFullCubeGram ThreeLevelScaledRealGauge ThreeLevelPhysicalRayleighGap

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
noncomputable section

/-- Lower and upper degrees are independent, allowing selective elevation.
Only finite coefficient positivity and exact matrix identities remain to supply. -/
structure ResidualCertificate (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ) where
  lowerDegree : Fin 5 → ℕ
  upperDegree : Fin 5 → ℕ
  lowerCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex lowerDegree → Matrix (Fin 15) (Fin 15) ℂ
  upperCoeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex upperDegree → Matrix (Fin 15) (Fin 15) ℂ
  lower_positive : ∀ index, (lowerCoeff index).PosSemidef
  upper_positive : ∀ index, (upperCoeff index).PosSemidef
  lower_reconstruction : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue lowerDegree lowerCoeff z = cubeGram σ z - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric
  upper_reconstruction : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue upperDegree upperCoeff z = B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ z

/-- A single Gram Bernstein expansion also supplies the residual interface. -/
def ResidualCertificate.ofGramCoefficients (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (degree : Fin 5 → ℕ)
    (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (hreconstruct : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue degree coeff z = cubeGram σ z)
    (hlower : ∀ index, (coeff index - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef)
    (hupper : ∀ index, (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - coeff index).PosSemidef) :
    ResidualCertificate σ m B where
  lowerDegree := degree
  upperDegree := degree
  lowerCoeff := fun index => coeff index - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric
  upperCoeff := fun index => B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - coeff index
  lower_positive := hlower
  upper_positive := hupper
  lower_reconstruction := by
    intro z hz
    rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_sub, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_const degree (m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) hz,
      hreconstruct z hz]
  upper_reconstruction := by
    intro z hz
    rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_sub, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_const degree (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) hz,
      hreconstruct z hz]

/-- The certified matrix inequalities hold on the entire relaxed cube. -/
theorem ResidualCertificate.residuals (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (z : Fin 5 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    (cubeGram σ z - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ z).PosSemidef := by
  constructor
  · rw [← cert.lower_reconstruction z hz]
    exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_posSemidef _ _ hz cert.lower_positive
  · rw [← cert.upper_reconstruction z hz]
    exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_posSemidef _ _ hz cert.upper_positive

/-- Complete complex coordinates are supplied by the actual fast chart. -/
theorem ResidualCertificate.cubeSource_bounds (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (z : Fin 5 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    m * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y k) ∧
    (∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z c d Y k)) ≤
      B * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  have hb := cert.residuals σ m B z hz
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (cubeGram σ z) m B hb.1 hb.2
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y)
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY,
    cubeGram_fullCoordinates_source σ z c d Y hY] using h

/-- Actual source reconstruction and the nonorthogonal metric are already proved. -/
theorem ResidualCertificate.scaledStackBounds (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B := by
  have hb := cert.residuals σ m B (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc hS hs)
  rw [cubeGram_cubePoint σ S s hS hs] at hb
  exact scaledStackBounds_of_actual_residuals σ S s m B hb.1 hb.2

/-- The original six normalized Pauli sources retain the factor 1/12. -/
theorem ResidualCertificate.plainEnergy_bounds (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (X : Operator 4) :
    (m/12) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (B/12) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_bounds σ S s m B
    (cert.scaledStackBounds σ m B S s hS hs) X

/-- Spectral-coordinate clock comparison includes beta zero. -/
theorem ResidualCertificate.clockEnergy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (β S s : ℝ)
    (hm : 0 < m) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s ν X ≤ (B/m) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison σ β S s m B hm hB
    (cert.scaledStackBounds σ m B S s hS hs) μ ν X

/-- Physical energies use the original time sign and normalized Gibbs state. -/
theorem ResidualCertificate.physicalClockEnergy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (β S s : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    physicalClockEnergy σ β S s ν X ≤ (B/m) * physicalClockEnergy σ β S s μ X := by
  simp only [physicalClockEnergy_eq σ β S s hβ]
  exact cert.clockEnergy_comparison σ m B β S s hm hB hS hs μ ν X

/-- The kernel is the line through the actual normalized Gibbs square root. -/
theorem ResidualCertificate.physicalClockEnergy_eq_zero_iff (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (β S s : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s := by
  rw [physicalClockEnergy_eq σ β S s hβ]
  exact clockEnergy_eq_zero_iff_actualGibbs σ β S s m B hβ hm
    (cert.scaledStackBounds σ m B S s hS hs) μ X

theorem ResidualCertificate.physicalGap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (β S s : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ (B/m) * physicalPlainGap σ β S s :=
  ThreeLevelPhysicalRayleighGap.physicalGap_comparison σ β S s m B hβ hm hB
    (cert.scaledStackBounds σ m B S s hS hs) μ

theorem ResidualCertificate.physicalClockGap_pairwise (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (β S s : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ (B/m) * physicalClockGap σ β S s μ :=
  physicalClockGap_pairwise_comparison σ β S s m B hβ hm hB
    (cert.scaledStackBounds σ m B S s hS hs) μ ν

/-- An explicit conditional interval for any full-cube certificate with m=1.
No numerical full-cube certificate is instantiated by this theorem. -/
theorem ResidualCertificate.physicalGap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ)
    (cert : ResidualCertificate σ 1 B) (β S s : ℝ)
    (hβ : β ≠ 0) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (B * physicalPlainGap σ β S s) (16/15) := by
  have hcert := cert.scaledStackBounds σ 1 B S s hS hs
  have hcomp := ThreeLevelPhysicalRayleighGap.physicalGap_comparison σ β S s 1 B
    hβ (by norm_num) hB hcert μ
  refine ⟨ThreeLevelPopulationMetricBound.physicalPlainGap_lower_explicit
    σ β S s B hβ hs hcert, hcomp.2.1, le_min ?_ ?_⟩
  · simpa only [div_one] using hcomp.2.2
  · exact physicalClockGap_le_sixteen_fifteenths σ β S s hβ μ

#print axioms ResidualCertificate.ofGramCoefficients
#print axioms ResidualCertificate.cubeSource_bounds
#print axioms ResidualCertificate.scaledStackBounds
#print axioms ResidualCertificate.clockEnergy_comparison
#print axioms ResidualCertificate.physicalClockEnergy_eq_zero_iff
#print axioms ResidualCertificate.physicalGap_interval

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCertificate
