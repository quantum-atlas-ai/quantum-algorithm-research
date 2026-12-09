import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalGapLowerComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
Literal consumers of the reverse comparison of actual complete parent gaps.
The only comparison premise is on every physical input matrix; no external
form-gap, auxiliary eigenvalue, or positive-coefficient premise is supplied.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped MatrixOrder ComplexOrder

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (c : ℝ)
    (hcmp : ∀ X, c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    c * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β :=
  physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting hn H hH hβ hcomm c hcmp

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (c : ℝ)
    (hcmp : ∀ X, c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    c * physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliCkgPositiveGap_lower_comparison hn H hH hβ c hcmp

-- The c=0 branch consumes genuine nonnegative physical energies without division.
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    0 ≤ physicalLocalPauliDllDampedPositiveGap n H hH β := by
  have h := physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting
    hn H hH hβ hcomm 0 (fun X => by
      simpa only [zero_mul] using
        physicalDllDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
  simpa only [zero_mul] using h

-- A negative coefficient is admitted, with its all-input premise proved internally.
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    -physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_lower_comparison hn H hH hβ (-1)
    (fun X => by
      have hp := physicalCkgPlainEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
      have hg := physicalCkgDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
      nlinarith only [hp, hg])
  simpa only [neg_one_mul] using h

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalLocalPauliCkgPositiveGap_lower_comparison
