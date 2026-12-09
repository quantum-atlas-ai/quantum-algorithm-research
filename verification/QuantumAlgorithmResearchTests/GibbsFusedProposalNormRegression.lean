import QuantumAlgorithmResearch.GibbsParentHamiltonian.FusedProposalNorm
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-! The original normalized gaps are concrete and the lower bound has no fitted DLL norm. -/
open Matrix
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β g : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (hf : g ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β) :
    g / (2 * Real.exp (Real.pi^2/4) * (Real.sqrt Real.pi * Real.exp
        (4 * (Real.log (1 + 16 * Real.exp (Real.pi^2/4) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 * Real.exp (1/4)) /
          (Real.pi*g)) / Real.pi)^2))) ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_ge_fusedCutoff hn H hH hβ hg hf

#print axioms sharp_physicalFilteredProposal_opNorm_le
#print axioms flat_physicalFilteredProposal_opNorm_le
#print axioms physicalDllPlainEnergy_le_fusedCap
#print axioms physicalCkgPlainEnergy_le_fusedCap
#print axioms physicalCkgDampedEnergy_le_fusedCap
#print axioms physicalLocalPauliCkgPlainPositiveGap_ge_fusedCutoff
