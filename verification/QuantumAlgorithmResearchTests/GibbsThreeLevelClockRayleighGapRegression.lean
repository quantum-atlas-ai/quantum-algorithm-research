import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Independent consumers of the actual full-complex Rayleigh-infimum API. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
namespace QuantumAlgorithmResearchTests.GibbsThreeLevelClockRayleighGapRegression
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem full_complex_unit_nonempty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s).Nonempty := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs_nonempty σ S s

theorem full_complex_unit_compact (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    IsCompact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s) := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs_isCompact σ S s

theorem actual_plain_infimum_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_attained σ S s

theorem dirac_zero_exact_plain (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s (Measure.dirac 0) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_dirac_zero σ β S s

theorem unitary_preserves_gibbs_complement (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (E : Fin 3 → ℝ) (t : ℝ) (X : Operator 4) (hX : X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation σ E t X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs_timeConjugation σ S s E t X hX

theorem certificate_plain_minimum_positive (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s m B : ℝ)
    (hm : 0 < m) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B) :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_pos σ S s m B hm hcert

theorem certificate_probability_gap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hm : 0 < m) (hB : 0 ≤ B) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ (B/m) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_comparison σ β S s m B hm hB hcert μ

theorem spectral_zero_beta_still_compares (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_comparison σ 0 S s 1 34 (by norm_num) (by norm_num) hcert μ
  simpa only [div_one] using h.2

theorem arbitrary_pair_probability_gap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hm : 0 < m) (hB : 0 ≤ B) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤ (B/m) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_pairwise_comparison σ β S s m B hm hB hcert μ ν

theorem complex_homogeneity (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (μ : Measure ℝ)
    (c : ℂ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ (c • X) = Complex.normSq c * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockEnergy_smul σ β S s μ c X

theorem hs_normalization (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4)
    (hp : 0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X) (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.normalizeInput X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.normalizeInput_mem σ S s X hp ho

theorem probability_gap_trace_cap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ (16/15 : ℝ) :=
  (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths σ β S s μ) hβ

theorem plain_gap_trace_cap_without_certificate (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ (16/15 : ℝ) := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_le_sixteen_fifteenths σ S s

theorem probability_gap_nonnegative (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (μ : Measure ℝ) :
    0 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_nonneg σ β S s μ

#print axioms actual_plain_infimum_attained
#print axioms certificate_probability_gap_comparison
#print axioms probability_gap_trace_cap
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelClockRayleighGapRegression
