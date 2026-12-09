import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual
open QuantumAlgorithmResearch.GibbsParentHamiltonian


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelClusterRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-- All original Pauli axes are retained, with the established register map. -/
example : Function.Bijective Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel_bijective

example (k : Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.original_source k

/-- Existing Gaussian conventions agree on the original Hamiltonian family. -/
theorem original_gaussian_model (x c : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.energies x c) k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x c k :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource_original_family x c k

theorem physical_ix_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.physicalGaussianSource σ E 3 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (Real.exp (-((E i-E j)^2)/8) : ℂ) •
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0) * Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j)) := by
  rfl

/-- Literal J1 exposes the extra minus s/4 in the farther edge amplitude. -/
theorem literal_low_cluster (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 +
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-S*s/4-s^2/8-s/4) •
            Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussian_low_column σ S s k
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot_formula, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude_square] at h
  have hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.farRatio S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-S*s/4-s^2/8-s/4) := by
    unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.farRatio
    rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp_add]
    congr 1
    ring
  simpa only [hc] using h

/-- Literal J2 has the distinct plus s/4 correction and the opposite sign. -/
theorem literal_high_isolated (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.highEnergies S s) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0) =
      (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S) •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-S*s/4-s^2/8+s/4) •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 +
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussian_high_column σ S s k

theorem actual_gibbs_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (Real.exp (-E i/2) : ℂ))) = 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_gibbs σ E k

theorem centered_column_has_zero_gibbs_overlap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.hsPair (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s))
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s/2) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s))) = 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actual_center_orthogonal σ _ _

theorem centered_low_physical_ix (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.physicalGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) 3
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude s))
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)))) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S •
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) 0 1 +
            (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter S s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s^2/8-s/4)) •
              Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 3) 0 2)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.physical_gaussian_low_orthogonal σ S s 3

theorem centered_high_complex_y (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.highEnergies S s) 1
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.highEnergies S s))) =
      (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S) •
        ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter S s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s^2/8+s/4)) •
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 1) 0 1 +
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source 1) 0 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussian_high_orthogonal σ S s 1

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A : Operator 4) (a g v : ℂ) (ha : a ≠ 0) (hg : g ≠ 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowQuarter a g) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.backgroundWeights v) A
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + a^2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) = 0 := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot_formula] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.low_background_cluster σ A a g v ha hg

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A : Operator 4) (a g v : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.highQuarter a g) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.backgroundWeights v) A
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 1 + a^2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 2) = 0 := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot_formula] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.high_background_cluster σ A a g v

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S 0) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector σ) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector σ -
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector σ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.endpoint_low_column σ S k

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.highEnergies S 0) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0) =
      (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S) •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector σ -
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector σ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ 0) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.endpoint_high_column σ S k

-- Rank two can lie in the isolated cluster or inside the other cluster.
example : Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors (Equiv.refl (Fin 3)) 0) = 2 := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.trace_spectralProjectors, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank]

example : Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector (Equiv.refl (Fin 3))) = 2 := by
  have h1 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank ((Equiv.refl (Fin 3)) 1) = 1 := by decide
  have h2 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank ((Equiv.refl (Fin 3)) 2) = 1 := by decide
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.trace_clusterProjector, h1, h2]
  norm_num

example : Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors (Equiv.swap (0 : Fin 3) 1) 0) = 1 := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.trace_spectralProjectors, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank]

example : Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterProjector (Equiv.swap (0 : Fin 3) 1)) = 3 := by
  have h1 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank ((Equiv.swap (0 : Fin 3) 1) 1) = 2 := by decide
  have h2 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank ((Equiv.swap (0 : Fin 3) 1) 2) = 1 := by decide
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.trace_clusterProjector, h1, h2]
  norm_num

-- The algebraic bridge permits negative energies; no low-temperature premise
-- is silently introduced into these exact identities.
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies (-3) 2) k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude 2)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude (-3) •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 +
          ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude 2)^2 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.farRatio (-3) 2) •
            Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussian_low_column σ (-3) 2 k

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun _ => 0) k X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_zero_energies σ k X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (k : Fin 6) (X : Operator 4) (c : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => E i+c) k X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_energy_shift σ E k X c

theorem normalized_fourth_root_same_gradient
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (k : Fin 6) (X : Operator 4)
    (c : ℝ) (hc : 0 < c) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (fun i => (c : ℂ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (E i))
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights E) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k X := by
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient_quarter_scale σ _ _ _ _ _ (by exact_mod_cast hc.ne')

theorem normalized_gibbs_same_center (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (X : Operator 4) (c : ℝ) (hc : 0 < c) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter X ((c : ℂ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ E) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ E) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter_scale X _ _ (by exact_mod_cast hc.ne')

theorem register_centered_overlap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (X : Operator 4) :
    Matrix.trace ((Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ E))ᴴ *
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ E))) = 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.physical_center_orthogonal σ E X

#print axioms literal_low_cluster
#print axioms literal_high_isolated
#print axioms centered_low_physical_ix
#print axioms normalized_fourth_root_same_gradient
#print axioms register_centered_overlap


example (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) =
      Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel k) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalized_original_source k

theorem physical_mass_one_twelfth (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (X : Operator 4) :
    (1/2 : ℂ) * (∑ k : Fin 6,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.hsPair (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ E k X) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ E k X)) =
    (1/12 : ℂ) * (∑ k : Fin 6,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.hsPair (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k X) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k X)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalized_parent_mass σ E X

example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.clusterRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude s))
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s))) =
      (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S) •
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 +
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter S s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (-s^2/8-s/4)) •
            Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalized_low_orthogonal σ S s k

#print axioms physical_mass_one_twelfth

end QuantumAlgorithmResearchTests.GibbsThreeLevelClusterRegression
