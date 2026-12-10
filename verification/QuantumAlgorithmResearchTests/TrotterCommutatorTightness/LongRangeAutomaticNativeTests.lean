import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeAutomaticNativeSimulation
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeSelectedNativeTests
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Literal consumers compute the new precision from original input, then
execute the same actual circuit as the previous fixed-precision example. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeAutomaticNativeTests
open Matrix TrotterLongRangeResearch
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)

theorem literal_automatic_bits : automaticDecayBits 1 3 1 (1/25) (1/10)=4 := by
  have hc : ⌈(72/5 : ℚ)⌉₊ = 15 := by
    apply (Nat.ceil_eq_iff (by decide)).2
    norm_num
  norm_num [automaticDecayBits,ceilLog2AtLeastOne]
  rw [hc]
  decide

theorem automatic_bits_degenerate :
    automaticDecayBits 0 0 1 (1/25) (1/10)=0 ∧
    automaticDecayBits 1 0 1 (1/25) (1/10)=0 ∧
    automaticDecayBits 1 1 1 (1/25) (1/10)=0 := by
  norm_num [automaticDecayBits,ceilLog2AtLeastOne]

theorem literal_automatic_execution
    (A : LatticeSite 1 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite 1 3 × LatticeSite 1 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq 1 3 2, (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ 1)
    (hBnorm : ∀ e ∈ pairSeq 1 3 2,
      ‖B e‖ ≤ rationalDecay (latticeDist e.1 e.2+1) 3 2)
    (one : LatticeSite 1 3 → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite 1 3 × LatticeSite 1 3 → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hp : ∀ lab ∈ latticeSourceSeq 1 3 1, PhysicalProviderContract A B one pair lab (1/600)) :
    let circuit := automaticNativeWord 1 3 3 2 0 1 (1/25) (1/10) one pair
    circuit=selectedNativeWord 1 3 3 2 4 0 1 (1/25) (1/10) one pair ∧
    operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
    (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite 1 3 → Fin 2) ℂ ∧
      nativeAdjacent g) ∧
    ‖operation nativeMatrix circuit-NormedSpace.exp ((1/25 : ℝ) •
      ((actualLatticeSources 1 3 2 A B).map Prod.snd).sum)‖ ≤ 3/32 ∧
    circuit.length=(selectedFinitePhysicalWord 1 3 3 2 4 0 1 (1/25) (1/10) one pair).length := by
  dsimp only [automaticNativeWord]
  rw [literal_automatic_bits]
  exact ⟨rfl,TrotterLongRangeSelectedNativeTests.literal_selected_native_execution
    A B hA hB hAnorm hBnorm one pair hp⟩

#print axioms literal_automatic_bits
#print axioms automatic_bits_degenerate
#print axioms literal_automatic_execution
end TrotterLongRangeAutomaticNativeTests
