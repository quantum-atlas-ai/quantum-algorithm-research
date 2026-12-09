import QuantumAlgorithmResearch.GibbsParentHamiltonian.GrowthGapMoment
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! A power law with exponent 1/2 for the two fully normalized spectral gaps. -/
open Matrix
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β K v : ℝ} (hβ : 0 < β) (hK : 0 ≤ K) (hstrip : β*v < 4*Real.pi)
    (hgrowth : ∀ X t, physicalCkgTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      K * Real.exp (v * |t|) * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      8 / (2*Real.pi - β*(v*(1/2))) * (1/Real.sqrt 2)^((1/2):ℝ) *
        (K*physicalLocalPauliCkgPlainPositiveGap n H hH β)^((1/2):ℝ) := by
  have h := physicalLocalPauliCkgGaps_le_growthMoment (θ := 1/2) hn H hH hβ hK
    (by norm_num) (by norm_num) (by linarith) hgrowth
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num] at h
  exact h

#print axioms physicalCkgDampedEnergy_le_growthMoment
#print axioms physicalLocalPauliCkgGaps_le_growthMoment
