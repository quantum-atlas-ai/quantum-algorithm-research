import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Exact translation consumers on the original full CKG source and spectrum.
The two nodes can be distinct and either sign. The nonunit-mass example
checks that only positivity/nontriviality, not probability normalization,
is required for translation. Nothing here equates distinct-node gaps with plain. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsCkgNodeTranslationRegression

variable {n : ℕ}

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (s t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t X) =
      physicalRealTimeEvolution H hH (s+t) X :=
  physicalRealTimeEvolution_add_nodes H hH s t X

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β a b s : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun i : Fin 2 => if i=0 then (2/5:ℝ) else 3/5)
      (fun i => (if i=0 then a else b)+s) X =
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (fun i : Fin 2 => if i=0 then (2/5:ℝ) else 3/5)
      (fun i => if i=0 then a else b) (physicalRealTimeEvolution H hH (-s) X) :=
  physicalCkgNodeEnergy_translate_times H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) _ _ s X

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (a b s : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun i : Fin 2 => if i=0 then (2/5:ℝ) else 3/5)
      (fun i => (if i=0 then a else b)+s) =
    physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun i : Fin 2 => if i=0 then (2/5:ℝ) else 3/5)
      (fun i => if i=0 then a else b) :=
  physicalLocalPauliCkgNodePositiveGap_translate_times hn H hH hβ _ _
    (fun i => by split_ifs <;> norm_num) ⟨0, by norm_num⟩ s

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (a b s : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun i : Fin 2 => if i=0 then (1:ℝ) else 2)
      (fun i => (if i=0 then a else b)-s) =
    physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun i : Fin 2 => if i=0 then (1:ℝ) else 2)
      (fun i => if i=0 then a else b) := by
  simpa only [sub_eq_add_neg] using
    physicalLocalPauliCkgNodePositiveGap_translate_times hn H hH hβ
      (fun i : Fin 2 => if i=0 then (1:ℝ) else 2) (fun i => if i=0 then a else b)
      (fun i => by split_ifs <;> norm_num) ⟨0, by norm_num⟩ (-s)

example : (∑ i : Fin 2, if i=0 then (1:ℝ) else 2) ≠ 1 := by norm_num [Fin.sum_univ_two]

example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (a b : ℝ) (r : ℝ)
    (hform : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Fin 2 => (1/2:ℝ)) (fun i => if i=0 then a else b))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliCkgNodePositiveGap n H hH β
      (fun _ : Fin 2 => (1/2:ℝ)) (fun i => if i=0 then a else b) :=
  physicalLocalPauliCkgNodePositiveGap_ge_formGap hn H hH hβ _ _
    (fun _ => by norm_num) ⟨0,by norm_num⟩ r hform

#print axioms physicalRealTimeEvolution_add_nodes
#print axioms physicalCkgNodeEnergy_translate_times
#print axioms physicalLocalPauliCkgNodePositiveGap_translate_times
#print axioms physicalLocalPauliCkgNodePositiveGap_ge_formGap
end QuantumAlgorithmResearchTests.GibbsCkgNodeTranslationRegression
