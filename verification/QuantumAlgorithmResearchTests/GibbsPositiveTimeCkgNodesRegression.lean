import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodes
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Complete physical CKG consumers of finite positive time rules

All examples use the original normalized local Pauli family. In particular,
the two arbitrary node times need not contain zero; the retained lower bound
is the original actually attained positive gap, not a hypothesized form gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgNodesRegression

variable {n : ℕ}

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  exact physicalLocalPauliCkgNodeEnergy_eq_zero_iff hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0, by norm_num⟩ X

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Fin 2 => (1/2 : ℝ)) (fun i => if i = 0 then t else u))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgPlainPositiveGap n H hH β) := by
  exact physicalLocalPauliCkgNodeEnergy_plainPositiveGap_lower hn H hH hβ _ _
    (fun _ => by norm_num) (by simp)

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Unit => (1 : ℝ)) (fun _ => t) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliCkgNodeEnergy_eq_zero_iff hn H hH hβ _ _
    (fun _ => by norm_num) ⟨(), by norm_num⟩ X

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Unit => (1 : ℝ)) (fun _ => t) X :=
  physicalLocalPauliCkgNodeEnergy_pos_off_gibbs hn H hH hβ _ _
    (fun _ => by norm_num) ⟨(), by norm_num⟩ X hX

-- A zero-mass rule annihilates EVERY input. The positive-mass hypothesis is real.
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun _ : Unit => (0 : ℝ)) (fun _ => t) X = 0 := by
  simp [physicalCkgNodeEnergy]

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β t : ℝ) (c : ℂ) :
    physicalRealTimeEvolution H hH t (c • CFC.sqrt (hermGibbs H hH β)) =
      c • CFC.sqrt (hermGibbs H hH β) := by
  rw [physicalRealTimeEvolution_smul_nodes, physicalRealTimeEvolution_gibbsRoot_nodes]

#print axioms physicalCkgTimePlainEnergy_eq_evolved
#print axioms physicalLocalPauliCkgTimePlainEnergy_eq_zero_iff
#print axioms physicalLocalPauliCkgNodeEnergy_eq_zero_iff
#print axioms physicalLocalPauliCkgNodeEnergy_plainPositiveGap_lower
#print axioms physicalLocalPauliCkgNodeEnergy_pos_off_gibbs

end QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgNodesRegression
