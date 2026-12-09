import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCertificate
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
Strict consumers of finite full-cube matrix certificates. None assumes an
actual source, energy, or gap inequality. Positivity and exact reconstruction
of the finite coefficient families remain explicit inputs.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCertificateRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner ThreeLevelFullCubeGram
open ThreeLevelFullCubeCertificate ThreeLevelPhysicalRayleighGap ThreeLevelPhysicalBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- Differently elevated finite residual families directly certify the actual source. -/
theorem split_degree_actual_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (ld ud : Fin 5 → ℕ)
    (L : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex ld → Matrix (Fin 15) (Fin 15) ℂ)
    (U : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex ud → Matrix (Fin 15) (Fin 15) ℂ)
    (hL : ∀ i, (L i).PosSemidef) (hU : ∀ i, (U i).PosSemidef)
    (hrL : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue ld L z = cubeGram σ z - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric)
    (hrU : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue ud U z = B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ z) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B := by
  let cert : ResidualCertificate σ m B := ⟨ld, ud, L, U, hL, hU, hrL, hrU⟩
  exact cert.scaledStackBounds σ m B S s hS hs

/-- A concrete Gram expansion supplies both residual reconstructions internally. -/
theorem single_gram_family (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (degree : Fin 5 → ℕ)
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (hR : ∀ z : Fin 5 → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue degree C z = cubeGram σ z)
    (hL : ∀ i, (C i - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef)
    (hU : ∀ i, (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - C i).PosSemidef) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B :=
  (ResidualCertificate.ofGramCoefficients σ m B degree C hR hL hU).scaledStackBounds
    σ m B S s hS hs

/-- The source bound retains nonreal population coefficients and arbitrary fast input. -/
theorem nonreal_population_coordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) (z : Fin 5 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    m * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass Complex.I (2-Complex.I) Y ≤
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z Complex.I (2-Complex.I) Y k) ∧
    (∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z Complex.I (2-Complex.I) Y k)) ≤
      B * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass Complex.I (2-Complex.I) Y :=
  cert.cubeSource_bounds σ m B z hz Complex.I (2-Complex.I) Y hY

theorem original_normalization (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B S s : ℝ)
    (cert : ResidualCertificate σ 1 B) (hS : 0 ≤ S) (hs : 0 ≤ s) (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (B/12) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  cert.plainEnergy_bounds σ 1 B S s hS hs X

/-- Beta-zero is a spectral-coordinate comparison, with no physical Gibbs assertion. -/
theorem beta_zero_spectral_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (cert : ResidualCertificate σ 1 34) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ X := by
  simpa only [div_one] using
    cert.clockEnergy_comparison σ 1 34 0 S s (by norm_num) (by norm_num) hS hs μ ν X

theorem physical_energy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (cert : ResidualCertificate σ 1 34) (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    physicalClockEnergy σ β S s ν X ≤ 34 * physicalClockEnergy σ β S s μ X := by
  simpa only [div_one] using
    cert.physicalClockEnergy_comparison σ 1 34 β S s hβ
      (by norm_num) (by norm_num) hS hs μ ν X

/-- The displayed kernel is the original normalized Gibbs square root. -/
theorem original_normalized_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (cert : ResidualCertificate σ m B)
    (hβ : β ≠ 0) (hm : 0 < m) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
          (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β) :=
  cert.physicalClockEnergy_eq_zero_iff σ m B β S s hβ hm hS hs μ X

theorem actual_infimum_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (cert : ResidualCertificate σ 1 34)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (34 * physicalPlainGap σ β S s) (16/15) :=
  cert.physicalGap_interval σ 34 β S s hβ (by norm_num) hS hs μ

theorem independent_clock_infima (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (cert : ResidualCertificate σ m B)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ (B/m) * physicalClockGap σ β S s μ :=
  cert.physicalClockGap_pairwise σ m B β S s hβ hm hB hS hs μ ν

/-- The terminal Bernstein index must reconstruct the actual scalar corner. -/
theorem terminal_coefficient_obligation (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m B : ℝ)
    (cert : ResidualCertificate σ m B) :
    cert.lowerCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex cert.lowerDegree) =
        cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric ∧
      cert.upperCoeff (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.lastIndex cert.upperDegree) =
        B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeGram σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) := by
  have hz := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc (s := 0) (t := 0) (by norm_num) (by norm_num)
  have hL := cert.lower_reconstruction (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  have hU := cert.upper_reconstruction (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0) hz
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue_zero_spacings] at hL hU
  exact ⟨hL, hU⟩

#print axioms split_degree_actual_source
#print axioms single_gram_family
#print axioms nonreal_population_coordinates
#print axioms original_normalization
#print axioms beta_zero_spectral_comparison
#print axioms physical_energy_comparison
#print axioms original_normalized_kernel
#print axioms actual_infimum_interval
#print axioms independent_clock_infima
#print axioms terminal_coefficient_obligation

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCertificateRegression
