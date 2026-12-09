import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrequencyWindow
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ResolvedClockCutoff
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- This consumer supplies neither a tail estimate nor a plain gap assumption. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    let g := physicalLocalPauliCkgDampedPositiveGap n H hH β
    let top := dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    g / (2 * Real.exp (Real.pi^2/4) * (Real.sqrt Real.pi *
      Real.exp (4 * (Real.log (1 + 16 * Real.exp (Real.pi^2/4) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * top /
        (Real.pi*g)) / Real.pi)^2))) ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_ge_logSquared hn H hH hβ
    (physicalLocalPauliCkgDampedPositiveGap_pos hn H hH hβ) le_rfl

/-- Test a nonconstant signed weight on the entire matrix-valued physical gradient. -/
example {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    frequencyWeight 1 * ‖∫ t in Set.Icc (-1:ℝ) 1, t • frequencyFrame
      (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
      (physicalBohrGradient H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) t‖^2 ≤
      2 * (2 * Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) *
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  simpa using physicalCkgPlainEnergy_controls_weightedWindow H hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X (R := 1) (by norm_num) id continuous_id
    (fun t ht => abs_le.mpr ht)

#print axioms physicalLocalPauliCkgPlainPositiveGap_ge_logSquared
#print axioms physicalCkgPlainEnergy_controls_weightedWindow
#print axioms physicalLocalPauliCkgPlainPositiveGap_ge_weightedWindow
