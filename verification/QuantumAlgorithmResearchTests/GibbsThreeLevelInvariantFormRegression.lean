import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelPhysicalBridge
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelInvariantFormRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

theorem actual_fast_remainder (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) (i : Fin 3) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i)
      (X - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun j =>
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j) X / (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank (σ j) : ℂ))) = 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart_isFast σ X i

theorem true_centered_population_decomposition (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationCoefficient σ X 1 -
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-S/2) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationCoefficient σ X 0) •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationCoefficient σ X 2 -
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationCoefficient σ X 1) •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) +
      (X - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationPart σ X) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actual_centered_decomposition σ S s X

theorem literal_scaled_six_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (c d : ℂ) (Y : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y k =
      c • (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 +
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter S s)) •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) +
      d • (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 1 2 +
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter S s) •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) +
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k Y := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnOne_eq_edges, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnTwo_eq_edges,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude_square, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.farRatio_eq_small_mul_collision]

theorem actual_source_decomposition (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.firstCoordinate σ S X)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.secondCoordinate σ s X)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) k :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_eq_scaledSource σ S s k X

theorem physical_time_invariant_reference (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (E : Fin 3 → ℝ) (t : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s
      (physicalRealTimeEvolution (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) t X) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  invariantMass_physicalRealTimeEvolution σ S s E t X

theorem arbitrary_probability_clock_factor_928 (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s (1/8) 116)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s ν X ≤ 928 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_928 σ β S s hcert μ ν X

theorem stronger_certificate_factor_34 (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_34 σ β S s hcert μ ν X

/-- The conclusion is written in the canonical physical DLL API and retains
the complete normalized six-source family and the actual source-time sign. -/
theorem canonical_physical_clock_factor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : 0 < β) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
    34 * (∫ t : ℝ,
      physicalDllTimePlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simpa only [div_one] using physicalTimeAverage_comparison σ β S s 1 34
    hβ.ne' (by norm_num) (by norm_num) hcert μ ν X

theorem actual_normalized_gibbs_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : 0 < β) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
          (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β) :=
  clockEnergy_eq_zero_iff_actualGibbs σ β S s 1 34
    hβ.ne' (by norm_num) hcert μ X

theorem unconditioned_scalar_hamiltonian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β 0 0 μ X =
      (1/12 : ℝ) * ∑ k : Fin 6,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)).re := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_zero_spacings, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_zero_spacings]
  rfl

theorem exact_normalized_source_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X =
      (1/2 : ℝ) * ∑ k : Fin 6,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k X)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k X)).re :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_eq_normalized_source σ S s X

-- Imaginary physical YI input and two strictly positive times.
example (S s : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds (Equiv.refl (Fin 3)) S s 1 34) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) 2 S s (Measure.dirac 3)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 1) ≤
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) 2 S s (Measure.dirac 1)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 1) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_34 _ _ _ _ hcert _ _ _

-- A rank-one lower level and rank-two upper level use the same full-space proof.
example (S s : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds (Equiv.swap (0 : Fin 3) 2) S s (1/6) 34)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.swap (0 : Fin 3) 2) 3 S s ν X ≤
      204 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.swap (0 : Fin 3) 2) 3 S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_204 _ _ _ _ hcert μ ν X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c : ℂ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s (c • X) = Complex.normSq c * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass_smul σ S s c X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass_eq_zero_iff σ S s X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4)
    (hX : ¬ ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 1 S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_pos_of_not_gibbs σ 1 S s 1 34 (by norm_num) hcert μ X hX

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s (Measure.dirac 0) X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_dirac_zero σ β S s X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (t : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ X → Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation σ E t X) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.isFast_timeConjugation σ E t X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    physicalRealTimeEvolution (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) t (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i := by
  rw [← timeConjugation_eq_physicalRealTimeEvolution, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation_projector]

#print axioms literal_scaled_six_source
#print axioms canonical_physical_clock_factor
#print axioms actual_normalized_gibbs_kernel
#print axioms unconditioned_scalar_hamiltonian

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelInvariantFormRegression
