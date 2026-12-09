import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedFiniteSimulation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeVisitWord

/-! A single actual chronological nearest-neighbor native instruction list
inherits full-target accuracy and pays both local provider length and CX
routing. No synthesis or bit-cost bound for a general U(4) is hidden here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def selectedNativeWord (d L a b w k : ℕ) (c t delta : ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  let R := selectedLatticeCutoff d L a b w c t delta
  let r := selectedLatticeSegments d L R a b w k c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  nativeProvidedVisitWord labels k r (finiteProviderTime k r c t eta) one pair

/-- The executed native word, its full-phase error, its actual adjacency
and its paid length all refer to the same retained source positions. -/
theorem selected_native_simulation
    (d L a b w k : ℕ) (hb : 0 < b) (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    let R := selectedLatticeCutoff d L a b w c t delta
    let r := selectedLatticeSegments d L R a b w k c t delta
    let labels := latticeSourceSeq d L R
    let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
    (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) →
      let circuit := selectedNativeWord d L a b w k c t delta one pair
      operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
        nativeAdjacent g) ∧
      ‖operation nativeMatrix circuit-NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 ∧
      circuit.length=(selectedFinitePhysicalWord d L a b w k c t delta one pair).length+
        12*pairRoutingSum d L R*5^k*r := by
  let R := selectedLatticeCutoff d L a b w c t delta
  let r := selectedLatticeSegments d L R a b w k c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  change (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) → _
  intro hp
  have hs := selected_finite_physical_simulation d L a b w k hb c t delta hc hd
    A B hA hB hAnorm hBnorm one pair hp
  have hop := nativeProvidedVisitWord_operation labels k r (finiteProviderTime k r c t eta)
    A B one pair ((eta : ℝ)/2) hp
  change operation nativeMatrix (nativeProvidedVisitWord labels k r
    (finiteProviderTime k r c t eta) one pair) ∈ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hop]
    exact hs.1
  · intro g hg
    exact ⟨nativeProvidedVisitWord_factors_unitary labels k r (finiteProviderTime k r c t eta)
      A B one pair ((eta : ℝ)/2) hp g hg,
      nativeProvidedVisitWord_adjacent labels k r (finiteProviderTime k r c t eta)
        A B one pair ((eta : ℝ)/2) hp g hg⟩
  · change ‖operation nativeMatrix (nativeProvidedVisitWord labels k r
      (finiteProviderTime k r c t eta) one pair)-_‖ ≤ _
    rw [hop]
    exact hs.2
  · exact nativeProvidedVisitWord_lattice_length d L R k r
      (finiteProviderTime k r c t eta) one pair

#print axioms selectedNativeWord
#print axioms selected_native_simulation
end TrotterLongRangeResearch
