module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeSpectrum
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-!
# Upper comparisons and exact common-time gaps of positive CKG nodes

The objects are the existing complete physical finite-node parent and its
actual minimum positive spectrum. A proved full-input energy upper bound
transfers to that actual gap, without an external form-gap hypothesis.
For a probability rule concentrated at any one real time, time covariance
and its inverse imply exact equality with the plain gap. The time need not
be zero. This does not assert that arbitrary distinct-time rules have the
same gap, or that any finite rule approximates the continuous sech law.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D n : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]

/-- Actual upper spectral transfer from a complete source-energy comparison.
The positive node gap supplies its own form-gap internally. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgNodePositiveGap n H hH β weights times ≤
      c * physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have hnode := physicalLocalPauliCkgNodePositiveGap_formGap hn H hH hβ weights times hw hpos
  have hplain := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc hcmp hnode
  have h := physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ
    (physicalLocalPauliCkgNodePositiveGap n H hH β weights times / c) hplain
  have he := (div_le_iff₀ hc).mp h
  simpa only [mul_comm] using he

/-- Every probability rule has a positive weight, including a rule with
some zero-weight nodes; no inhabited index type is silently assumed. -/
theorem positive_weight_of_mass_one (weights : ι → ℝ)
    (hmass : ∑ i, weights i = 1) : ∃ i, 0 < weights i := by
  by_contra! h
  have hs : ∑ i, weights i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  rw [hmass] at hs
  norm_num at hs

/-- Exact common-time covariance of the original complete finite-node energy. -/
theorem physicalCkgNodeEnergy_constant_time [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (weights : ι → ℝ) (hmass : ∑ i, weights i = 1) (t : ℝ) (X : Operator D) :
    physicalCkgNodeEnergy H hH β A weights (fun _ => t) X =
      physicalCkgPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) X) := by
  simp only [physicalCkgNodeEnergy, physicalCkgTimePlainEnergy_eq_evolved,
    ← Finset.sum_mul, hmass, one_mul]

/-- A normalized positive rule at any single common time has exactly the
original attained minimum positive gap. No locality, small temperature,
interaction commutation, or externally supplied comparison is required. -/
theorem physicalLocalPauliCkgNodePositiveGap_constant_time
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β weights (fun _ => t) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have hpos := positive_weight_of_mass_one weights hmass
  have hnode := physicalLocalPauliCkgNodePositiveGap_formGap hn H hH hβ
    weights (fun _ => t) hw hpos
  have hplain : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliCkgNodePositiveGap n H hH β weights (fun _ => t)) := by
    intro X
    have hx := hnode (physicalRealTimeEvolution H hH t X)
    rw [hsVar_physicalRealTimeEvolution_gibbs_nodes,
      physicalCkgNodeEnergy_constant_time H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights hmass] at hx
    have hinv := physicalRealTimeEvolution_neg_inverse_source H hH (-t) X
    simp only [neg_neg] at hinv
    rw [hinv] at hx
    exact hx
  exact le_antisymm
    (physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ _ hplain)
    (physicalLocalPauliCkgNodePositiveGap_ge_plain hn H hH hβ weights (fun _ => t)
      hw hpos hmass)

/-- A single unit-mass node, even at nonzero time, preserves the actual plain gap. -/
theorem physicalLocalPauliCkgNodePositiveGap_singleton
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun _ : Unit => (1 : ℝ)) (fun _ => t) =
        physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ _
    (fun _ => by norm_num) (by simp) t

/-- Both actual gap directions for a positive probability rule once its
complete energy upper bound has genuinely been supplied. -/
theorem physicalLocalPauliCkgNodePositiveGap_two_sided_of_energy_comparison
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
        physicalLocalPauliCkgNodePositiveGap n H hH β weights times ∧
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times ≤
        c * physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have hpos := positive_weight_of_mass_one weights hmass
  exact ⟨physicalLocalPauliCkgNodePositiveGap_ge_plain hn H hH hβ weights times hw hpos hmass,
    physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
      hn H hH hβ weights times hw hpos c hc hcmp⟩

/-- Same-H physical time evolution composes by addition, on every matrix entry. -/
theorem physicalRealTimeEvolution_add_nodes (H : Operator D) (hH : H.IsHermitian)
    (s t : ℝ) (X : Operator D) :
    physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t X) =
      physicalRealTimeEvolution H hH (s + t) X := by
  apply hermEnergyCoordinates_injective H hH
  simp only [hermEnergyCoordinates_physicalRealTimeEvolution]
  ext i j
  simp only [bohrEvolution, ← mul_assoc]
  congr 1
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Translating every node is exactly input time covariance, not a change
of physical proposals, Gibbs state or source normalization. -/
theorem physicalCkgNodeEnergy_translate_times [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (weights times : ι → ℝ) (s : ℝ) (X : Operator D) :
    physicalCkgNodeEnergy H hH β A weights (fun i => times i + s) X =
      physicalCkgNodeEnergy H hH β A weights times
        (physicalRealTimeEvolution H hH (-s) X) := by
  simp only [physicalCkgNodeEnergy, physicalCkgTimePlainEnergy_eq_evolved,
    physicalRealTimeEvolution_add_nodes, neg_add]

/-- The actual finite-node spectrum consumes a full form bound on the
same Gibbs complement. No desired eigenvalue inequality is an input. -/
theorem physicalLocalPauliCkgNodePositiveGap_ge_formGap
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliCkgNodePositiveGap n H hH β weights times := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliCkgNode_positiveSpectrum_nonempty hn H hH hβ weights times hw hpos)
  exact fun i hi => physicalLocalPauliCkgNode_eigenvalues_ge_formGap H hH weights times r hgap i hi

/-- Exact translation invariance of the original attained finite-node gap.
The weights need only be nonnegative and nonzero, not mass one. Distinct
nodes may be recentered together; no equality with the plain gap follows. -/
theorem physicalLocalPauliCkgNodePositiveGap_translate_times
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) (s : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β weights (fun i => times i + s) =
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_formGap hn H hH hβ weights times hw hpos
  have hshift := physicalLocalPauliCkgNodePositiveGap_formGap hn H hH hβ
    weights (fun i => times i + s) hw hpos
  apply le_antisymm
  · apply physicalLocalPauliCkgNodePositiveGap_ge_formGap hn H hH hβ weights times hw hpos
    intro X
    have hx := hshift (physicalRealTimeEvolution H hH s X)
    rw [hsVar_physicalRealTimeEvolution_gibbs_nodes,
      physicalCkgNodeEnergy_translate_times] at hx
    have hinv := physicalRealTimeEvolution_neg_inverse_source H hH (-s) X
    simp only [neg_neg] at hinv
    rwa [hinv] at hx
  · apply physicalLocalPauliCkgNodePositiveGap_ge_formGap hn H hH hβ
      weights (fun i => times i + s) hw hpos
    intro X
    rw [physicalCkgNodeEnergy_translate_times]
    have hx := hbase (physicalRealTimeEvolution H hH (-s) X)
    simpa only [hsVar_physicalRealTimeEvolution_gibbs_nodes] using hx

end QuantumAlgorithmResearch.GibbsParentHamiltonian
