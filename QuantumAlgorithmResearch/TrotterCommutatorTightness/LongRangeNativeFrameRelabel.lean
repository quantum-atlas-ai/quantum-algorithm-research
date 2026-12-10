import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFrameWordError

/-! Relabel an exact addressed two-level operation without expanding all
basis entries or changing its ordered block and phase. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical

theorem nativePairRelabel {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (p q : I) (A : Matrix Bool Bool ℂ) :
    relabelGate e (twoLevelMatrix (.pair p q A)) =
      twoLevelMatrix (.pair (e p) (e q) A) := by
  ext i j
  change twoLevelMatrix (.pair p q A) (e.symm i) (e.symm j) =
    twoLevelMatrix (.pair (e p) (e q) A) i j
  simp only [twoLevelMatrix,Equiv.symm_apply_eq,Equiv.apply_symm_apply]

def nativeWireConfigPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n → Fin 2) where
  toFun x := x ∘ e.symm
  invFun x := x ∘ e
  left_inv x := by funext w; simp [Function.comp_def]
  right_inv x := by funext w; simp [Function.comp_def]

/-- A selected embedding that covers all wires is exactly a wire-permutation
relabeling, including all matrix entries and arbitrary input states. -/
theorem nativeSelectedFull_relabel {n : ℕ} (e : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    embedSelected e.toEmbedding A = relabelGate (nativeWireConfigPerm e) A := by
  ext x y
  rw [embedSelected_apply]
  have hr : ∀ p : Fin n, p ∈ Set.range e.toEmbedding := by
    intro p
    exact ⟨e.symm p,e.apply_symm_apply p⟩
  simp only [hr,not_true_eq_false,IsEmpty.forall_iff,implies_true,if_true]
  rfl

#print axioms nativePairRelabel
#print axioms nativeWireConfigPerm
#print axioms nativeSelectedFull_relabel
end TrotterLongRangeResearch
