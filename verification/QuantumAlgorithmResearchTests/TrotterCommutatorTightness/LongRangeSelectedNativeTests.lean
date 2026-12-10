import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeSimulation
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeSelectedLatticeTests
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal consumers of the selected chronological native execution. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeSelectedNativeTests
open Matrix TrotterLongRangeResearch
open TrotterLongRangeSelectedLatticeTests
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)

private theorem literal_labels_length : (latticeSourceSeq 1 3 1).length = 5 := by
  have h := pairSeq_length_closed 1 3 1 (by decide)
  norm_num at h
  rw [latticeSourceSeq_length]
  omega

theorem literal_native_plan :
    selectedLatticeCutoff 1 3 3 2 4 1 (1/25) (1/10) = 1 ∧
    selectedLatticeSegments 1 3 1 3 2 4 0 1 (1/25) (1/10) = 1 ∧
    (originalVisits (latticeSourceSeq 1 3 1).length 0 1).length = 10 ∧
    (1/10 : ℚ)/(3*(1*(2*(latticeSourceSeq 1 3 1).length*5^0) : ℕ)) = 1/300 ∧
    (((1/300 : ℚ) : ℝ)/2) = 1/600 := by
  refine ⟨literal_selected_cutoff,literal_selected_segments,?_,?_,?_⟩
  · norm_num [originalVisits_length,literal_labels_length]
  · norm_num [literal_labels_length]
  · norm_num

/-- Full local Hermitian matrices and positive-time local accuracy suffice;
the conclusion concerns the actual chronological nearest-neighbor word. -/
theorem literal_selected_native_execution
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite 1 3 × LatticeSite 1 3) →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2)
    (one : LatticeSite 1 3 → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite 1 3 × LatticeSite 1 3 → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hp : ∀ lab ∈ latticeSourceSeq 1 3 1,
      PhysicalProviderContract A B one pair lab (1/600)) :
    let circuit := selectedNativeWord 1 3 3 2 4 0 1 (1/25) (1/10) one pair
    operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
    (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
      nativeAdjacent g) ∧
    ‖operation nativeMatrix circuit-NormedSpace.exp ((1/25 : ℝ) •
      ((actualLatticeSources 1 3 2 A B).map Prod.snd).sum)‖ ≤ 3/32 ∧
    circuit.length =
      (selectedFinitePhysicalWord 1 3 3 2 4 0 1 (1/25) (1/10) one pair).length := by
  have h := selected_native_simulation 1 3 3 2 4 0 (by decide) 1 (1/25) (1/10)
    (by norm_num) (by norm_num) A B hA hB (by simpa using! hAnorm)
    (by simpa using! hBnorm) one pair
  have hroute : pairRoutingSum 1 3 1 = 0 := by
    rw [pairRoutingSum_formula 1 3 1 (by decide)]
    norm_num [routingAxisMoment]
  norm_num [literal_selected_cutoff,literal_selected_segments,literal_labels_length] at h
  have hs := h (fun a ha => hp (.inl a) ha) (fun a b hab => hp (.inr (a,b)) hab)
  norm_num [hroute] at hs
  exact hs

/-- Even high recursion order does not query a provider when r is zero. -/
theorem zero_segments_native_execution
    (d L k : ℕ) (labels : List (PhysicalLabel (LatticeSite d L)))
    (q : SuzukiVisit labels.length → ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    nativeProvidedVisitWord labels (k+7) 0 q one pair = [] ∧
    operation nativeMatrix (nativeProvidedVisitWord labels (k+7) 0 q one pair) = 1 := by
  have he : nativeProvidedVisitWord labels (k+7) 0 q one pair = [] := by
    simp only [nativeProvidedVisitWord,chronologicalVisits,
      originalVisits_empty _ _ _ (Or.inr rfl),List.reverse_nil,List.flatMap_nil]
  refine ⟨he,?_⟩
  rw [he,operation_eq_prod]
  rfl

#print axioms literal_native_plan
#print axioms literal_selected_native_execution
#print axioms zero_segments_native_execution
end TrotterLongRangeSelectedNativeTests
