import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAxisWords

/-! The zero-control fast path of `Context.axis` for its exact fixed Gaussian
targets. The negative-sine branch reverses and adjoints the emitted positive
word. It does not invoke a numerical root producer. -/
set_option autoImplicit false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical Matrix.Norms.L2Operator

/-- `isY=true` chooses RY positive sine (UY); `false` chooses RZ positive
sine (UZ inverse). The sole physical wire is the target. -/
def nativeDirectAxisProgram (isY negative : Bool) :
    List (SelectedNativeInstruction (Fin 1)) :=
  let g : Fin 4 := if isY then 1 else 2
  let positive := nativeAxisRootWord (0 : Fin 1) [g]
  if negative then selectedNativeAdjointWord positive else positive

theorem nativeDirectAxisProgram_literal :
    nativeDirectAxisProgram true false=[.inl (1,0)] ∧
    nativeDirectAxisProgram true true=[.inl (3,0)] ∧
    nativeDirectAxisProgram false false=[.inl (2,0)] ∧
    nativeDirectAxisProgram false true=[.inl (0,0)] := by decide

theorem nativeDirectAxisProgram_length (isY negative : Bool) :
    (nativeDirectAxisProgram isY negative).length=1 := by
  cases isY <;> cases negative <;> decide

theorem nativeDirectAxisProgram_nearest (isY negative : Bool) :
    ∀ g ∈ nativeDirectAxisProgram isY negative, selectedNativeLineNearest g := by
  cases isY <;> cases negative <;>
    simp [nativeDirectAxisProgram,nativeAxisRootWord,selectedNativeAdjointWord,
      selectedNativeAdjointInstruction,gaussianAdjointLabel,selectedNativeLineNearest]

theorem nativeDirectAxisProgram_matrix (isY negative : Bool) :
    let g : Fin 4 := if isY then 1 else 2
    selectedNativeWordMatrix (nativeDirectAxisProgram isY negative)=
      embedOneQubit (0 : Fin 1) (if negative then (gaussianGateMatrix g)ᴴ else gaussianGateMatrix g) := by
  cases isY <;> cases negative <;>
    simp [nativeDirectAxisProgram,nativeAxisRootWord,selectedNativeAdjointWord,
      selectedNativeAdjointInstruction,gaussianAdjointLabel,selectedNativeWordMatrix,
      operation,selectedNativeGate,gaussianGateMatrix]

theorem nativeDirectAxisProgram_unitary (isY negative : Bool) :
    selectedNativeWordMatrix (nativeDirectAxisProgram isY negative) ∈
      Matrix.unitaryGroup (Fin 1 → Fin 2) ℂ :=
  selectedNativeWordMatrix_unitary _ (fun g hg =>
    selectedNativeLineNearest_valid g (nativeDirectAxisProgram_nearest isY negative g hg))

#print axioms nativeDirectAxisProgram
#print axioms nativeDirectAxisProgram_literal
#print axioms nativeDirectAxisProgram_length
#print axioms nativeDirectAxisProgram_nearest
#print axioms nativeDirectAxisProgram_matrix
#print axioms nativeDirectAxisProgram_unitary
end TrotterLongRangeResearch
