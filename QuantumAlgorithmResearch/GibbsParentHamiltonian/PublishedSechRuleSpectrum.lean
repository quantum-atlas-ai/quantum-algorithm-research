import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechDyadicRuleData
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechRuleTargetTransfer
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllCertifiedNodeSpectrum
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


set_option backward.isDefEq.respectTransparency false

/-!
# Exact published sech rules as physical energy and actual-gap consumers

The three rule choices carry the original certified signed physical times
and per-atom weights. The only quadrature premise at this interface is the
actual full-input, matching-family error in plain-energy units. No spectral
gap or relative target error is an input. The numerical quadrature premise
is supported separately by a published analytic proof and interval replay.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

inductive PublishedSechRule
  | nine | seventeen | thirtyThree
  deriving DecidableEq

namespace PublishedSechRule

def cells : PublishedSechRule → ℕ
  | .nine => 4 | .seventeen => 8 | .thirtyThree => 16

def data : (r : PublishedSechRule) → SechDyadicRule r.cells
  | .nine => sechRule9 | .seventeen => sechRule17 | .thirtyThree => sechRule33

def tolerance : PublishedSechRule → ℚ
  | .nine => 1/7 | .seventeen => 1/16 | .thirtyThree => 1/80

theorem probability (r : PublishedSechRule) :
    (∀ j, 0 < r.data.weightQ j) ∧ (∑ j, r.data.weightQ j) = 1 := by
  cases r with
  | nine => exact sechRule9_probabilityQ
  | seventeen => exact sechRule17_probabilityQ
  | thirtyThree => exact sechRule33_probabilityQ

theorem budget_parameters (r : PublishedSechRule) :
    0 ≤ r.data.budget ∧ 0 < r.tolerance ∧ r.tolerance < 1 ∧
      (40 / 37 : ℚ) * r.data.budget ≤ r.tolerance := by
  cases r <;> decide +kernel

theorem weight_pos (r : PublishedSechRule) (j : SechDyadicRule.Atom r.cells) :
    0 < r.data.weight j := by
  change 0 < (r.data.weightQ j : ℝ)
  exact_mod_cast r.probability.1 j

theorem mass_real (r : PublishedSechRule) : (∑ j, r.data.weight j) = 1 := by
  change (∑ j, (r.data.weightQ j : ℝ)) = 1
  exact_mod_cast r.probability.2

end PublishedSechRule

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Energy on every input and the actual positive spectrum for the named Dll rule. -/
theorem physicalPauliProductDllPublishedSechRule_accuracy_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (rule : PublishedSechRule)
    (hquad : ∀ X, |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (rule.data.budget : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (∀ X, |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (rule.tolerance : ℝ) * physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ∧
      (1 - (rule.tolerance : ℝ)) * physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
          rule.data.weight (rule.data.physicalTime β) ∧
        physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
          rule.data.weight (rule.data.physicalTime β) ≤
      (1 + (rule.tolerance : ℝ)) * physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hb, ht, ht1, hcap⟩ := rule.budget_parameters
  have hb' : 0 ≤ (rule.data.budget : ℝ) := by exact_mod_cast hb
  have ht' : 0 ≤ (rule.tolerance : ℝ) := by exact_mod_cast ht.le
  have ht1' : (rule.tolerance : ℝ) < 1 := by exact_mod_cast ht1
  have hcap' : (40/37 : ℝ) * (rule.data.budget : ℝ) ≤ (rule.tolerance : ℝ) := by
    have hz : (((40/37 : ℚ) * rule.data.budget : ℚ) : ℝ) ≤ (rule.tolerance : ℝ) :=
      Rat.cast_le.mpr hcap
    push_cast at hz
    exact hz
  have he (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
        (rule.tolerance : ℝ) * physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    exact (physicalPauliProductDllNodeEnergy_relative_of_plainBudget_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall rule.data.weight (rule.data.physicalTime β)
      (rule.data.budget : ℝ) hb' hquad X).trans (mul_le_mul_of_nonneg_right hcap'
        (physicalDllDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))
  refine ⟨he, ?_⟩
  exact physicalLocalPauliDllNodePositiveGap_compare_damped_of_relativeError
    hn (pauliProductHamiltonian w J) hH hβ rule.data.weight (rule.data.physicalTime β)
    (fun i => (rule.weight_pos i).le) ht' ht1' he

/-- Energy on every input and the actual positive spectrum for the named Ckg rule. -/
theorem physicalPauliProductCkgPublishedSechRule_accuracy_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (rule : PublishedSechRule)
    (hquad : ∀ X, |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (rule.data.budget : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (∀ X, |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (rule.tolerance : ℝ) * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ∧
      (1 - (rule.tolerance : ℝ)) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          rule.data.weight (rule.data.physicalTime β) ∧
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          rule.data.weight (rule.data.physicalTime β) ≤
      (1 + (rule.tolerance : ℝ)) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hb, ht, ht1, hcap⟩ := rule.budget_parameters
  have hb' : 0 ≤ (rule.data.budget : ℝ) := by exact_mod_cast hb
  have ht' : 0 ≤ (rule.tolerance : ℝ) := by exact_mod_cast ht.le
  have ht1' : (rule.tolerance : ℝ) < 1 := by exact_mod_cast ht1
  have hcap' : (40/37 : ℝ) * (rule.data.budget : ℝ) ≤ (rule.tolerance : ℝ) := by
    have hz : (((40/37 : ℚ) * rule.data.budget : ℚ) : ℝ) ≤ (rule.tolerance : ℝ) :=
      Rat.cast_le.mpr hcap
    push_cast at hz
    exact hz
  have he (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        rule.data.weight (rule.data.physicalTime β) X -
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
        (rule.tolerance : ℝ) * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    exact (physicalPauliProductCkgNodeEnergy_relative_of_plainBudget_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall rule.data.weight (rule.data.physicalTime β)
      (rule.data.budget : ℝ) hb' hquad X).trans (mul_le_mul_of_nonneg_right hcap'
        (physicalCkgDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))
  refine ⟨he, ?_⟩
  exact physicalLocalPauliCkgNodePositiveGap_compare_damped_of_relativeError
    hn (pauliProductHamiltonian w J) hH hβ rule.data.weight (rule.data.physicalTime β)
    (fun i => (rule.weight_pos i).le) ⟨none, rule.weight_pos none⟩ ht' ht1' he

end QuantumAlgorithmResearch.GibbsParentHamiltonian
