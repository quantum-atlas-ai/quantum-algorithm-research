import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFrameRelabel

/-! An arbitrary-control conditional two-dimensional block is the same
ordered two-level matrix. This proof does not enumerate control registers. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroPreparation
open scoped Classical

def nativeControlBlock {C : Type} [DecidableEq C] (s : C)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (C × Fin 2) (C × Fin 2) ℂ :=
  fun p q => if p.1=q.1 then (if p.1=s then A else 1) p.2 q.2 else 0

theorem nativeControlBlock_twoLevel {C : Type} [DecidableEq C]
    (s : C) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    nativeControlBlock s A = twoLevelMatrix
      (.pair (s,0) (s,1) (relabelGate boolEquivFin2.symm A)) := by
  ext ⟨c,i⟩ ⟨d,j⟩
  by_cases hc : c=s <;> by_cases hd : d=s <;> by_cases hcd : c=d <;>
    fin_cases i <;> fin_cases j <;>
    simp_all [nativeControlBlock,twoLevelMatrix,relabelGate,boolEquivFin2,Prod.mk.injEq]

theorem nativeControlBlock_three_relabel (s : Fin 2 × Fin 2)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlledAxisTwoTarget s A = relabelGate axisScheduleTripleConfigEquiv (nativeControlBlock s A) := by
  ext x y
  rfl

#print axioms nativeControlBlock
#print axioms nativeControlBlock_twoLevel
#print axioms nativeControlBlock_three_relabel
end TrotterLongRangeResearch
