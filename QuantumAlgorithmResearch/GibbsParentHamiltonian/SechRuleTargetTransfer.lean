import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllKernel
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Converting same-family quadrature budgets to the continuous target

The numerical integration input is explicitly the complete energy error in
plain-energy units, for all complex inputs. On the one-tenth model domain,
the physical coercivity theorem changes its reference to the actual damped
energy, including on the Gibbs line. This does not prove that a particular
quadrature computation satisfies the input. Both source families retain
their original normalization and their respective time measures.
-/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- No division by a possibly vanishing energy occurs. -/
theorem sechRule_relative_error_of_plain_budget {q eg e0 b : ℝ}
    (hb : 0 ≤ b) (hco : (37/40 : ℝ) * e0 ≤ eg) (habs : |q-eg| ≤ b*e0) :
    |q-eg| ≤ ((40/37 : ℝ)*b)*eg := by
  have h0 : e0 ≤ (40/37 : ℝ)*eg := by linarith only [hco]
  calc
    _ ≤ b*e0 := habs
    _ ≤ b*((40/37 : ℝ)*eg) := mul_le_mul_of_nonneg_left h0 hb
    _ = _ := by ring

/-- A same-family absolute DLL quadrature error, converted to relative target units. -/
theorem physicalPauliProductDllNodeEnergy_relative_of_plainBudget_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (weights times : ξ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hquad : ∀ X, |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      b * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X -
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ((40/37:ℝ)*b) * physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  sechRule_relative_error_of_plain_budget hb
    (physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X).1 (hquad X)

/-- The CKG certificate has a CKG plain reference; it cannot be a DLL-plain budget. -/
theorem physicalPauliProductCkgNodeEnergy_relative_of_plainBudget_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (weights times : ξ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hquad : ∀ X, |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      b * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      ((40/37:ℝ)*b) * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  sechRule_relative_error_of_plain_budget hb
    (physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X).1 (hquad X)

/-- A certified complete relative form error bounds the two actual CKG gaps.
The proof uses each parent's own form gap on the same Gibbs complement. -/
theorem physicalLocalPauliCkgNodePositiveGap_compare_damped_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ξ → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (herr : ∀ X, |physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
        η * physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (1-η)*physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times ∧
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times ≤
        (1+η)*physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  have h := fun X => energy_two_sided_of_abs_sub (herr X)
  have hnode := physicalLocalPauliCkgNodePositiveGap_formGap hn H hH hβ weights times hw hpos
  have hg := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ
  constructor
  · apply physicalLocalPauliCkgNodePositiveGap_ge_formGap hn H hH hβ weights times hw hpos
    intro X
    calc
      _ = (1-η)*(physicalLocalPauliCkgDampedPositiveGap n H hH β *
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by ring
      _ ≤ (1-η)*physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
        mul_le_mul_of_nonneg_left (hg X) (by linarith)
      _ ≤ _ := (h X).1
  · have hc : 0 < 1+η := by linarith
    have hf := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc (fun X => (h X).2) hnode
    have hle := physicalLocalPauliCkgDampedPositiveGap_ge_formGap hn H hH hβ _ hf
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hle

end QuantumAlgorithmResearch.GibbsParentHamiltonian
