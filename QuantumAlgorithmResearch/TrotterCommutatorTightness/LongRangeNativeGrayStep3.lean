import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayStep
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFrameRelabel
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayControlBlock

/-! Three-wire controlled Gray half-turn: same original wire and control
pattern, with the actual closest-line emitted word and its full inverse. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nativeGrayConfig3 (target : Fin 3) (s : Fin 2 × Fin 2) (b : Fin 2) : Fin 3 → Fin 2 :=
  fun w => if w=target then b else if w=nativeAxisWires3 target 0 then s.1 else s.2

/-- Mapping canonical controls and target to physical wires preserves the
ascending other-wire pattern and places the selected bit at the target. -/
theorem nativeGrayConfig3_wirePerm (target : Fin 3) (s : Fin 2 × Fin 2) (b : Fin 2) :
    nativeWireConfigPerm (nativeAxisWires3 target) (axisScheduleTripleConfigEquiv (s,b)) =
      nativeGrayConfig3 target s b := by
  have hc0 : axisScheduleTripleConfigEquiv (s,b) 0 = s.1 := rfl
  have hc1 : axisScheduleTripleConfigEquiv (s,b) 1 = s.2 := rfl
  have hc2 : axisScheduleTripleConfigEquiv (s,b) 2 = b := rfl
  funext w
  fin_cases target <;> fin_cases w <;>
    simp [nativeWireConfigPerm,Function.comp_def,hc0,hc1,hc2,
      nativeGrayConfig3,nativeAxisWires3,Equiv.swap_apply_def]

theorem nativeGrayConfig3_input (x : Fin 3 → Fin 2) (target : Fin 3) :
    nativeGrayConfig3 target (x (nativeAxisWires3 target 0),x (nativeAxisWires3 target 1))
      (x target)=x := by
  funext w
  fin_cases target <;> fin_cases w <;> simp [nativeGrayConfig3,nativeAxisWires3,Equiv.swap_apply_def]

theorem nativeGrayConfig3_flipped (x : Fin 3 → Fin 2) (target : Fin 3) :
    nativeGrayConfig3 target (x (nativeAxisWires3 target 0),x (nativeAxisWires3 target 1))
      (nativeFlipBit (x target))=Function.update x target (nativeFlipBit (x target)) := by
  funext w
  fin_cases target <;> fin_cases w <;>
    simp [nativeGrayConfig3,nativeAxisWires3,Equiv.swap_apply_def,Function.update]

#print axioms nativeGrayConfig3
theorem nativeGrayStep3_selected_positive_structural (target : Fin 3) (s : Fin 2 × Fin 2) :
    relabelGate (nativeBigEndianEquiv 3)
      (embedSelected (nativeAxisWires3 target).toEmbedding (controlledAxisTwoTarget s signedFrameJ))=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 3 (nativeGrayConfig3 target s 0))
        (nativeBigEndianEquiv 3 (nativeGrayConfig3 target s 1))) := by
  rw [nativeSelectedFull_relabel,nativeControlBlock_three_relabel,
    nativeControlBlock_twoLevel,nativePairRelabel,nativePairRelabel,nativePairRelabel,
    nativeGrayConfig3_wirePerm,nativeGrayConfig3_wirePerm]
  rfl

#print axioms nativeGrayStep3_selected_positive_structural
#print axioms nativeGrayConfig3_input
#print axioms nativeGrayConfig3_flipped
end TrotterLongRangeResearch
