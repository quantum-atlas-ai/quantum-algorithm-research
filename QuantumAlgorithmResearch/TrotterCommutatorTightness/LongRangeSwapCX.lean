import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapTransport
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLocalExponentials
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler

/-! Exact physical SWAP expansion into three original ordered-control CNOTs.
All equalities hold on the full register, including arbitrary spectators.
Lists of instructions are chronological, as in LocalMacroCompiler.operation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound UPMMacroPreparation
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

def physicalCX (u v : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedTwoQubit u v pairCnot

theorem physicalCX_unitary (u v : V) (huv : u ≠ v) :
    physicalCX u v ∈ Matrix.unitaryGroup (V → Fin 2) ℂ :=
  embedTwoQubit_unitary u v huv pairCnot pairCnot_unitary

private def reversePairCnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => pairCnot p.swap q.swap

private theorem pairCnot_three_eq_swap :
    pairCnot * reversePairCnot * pairCnot = twoQubitSwap := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      pairCnot,reversePairCnot,twoQubitSwap,relabelGate,CNOT,permMatrix,cnotFlip,boolEquivFin2]

private theorem physicalCX_reverse_embedding (u v : V) :
    physicalCX v u=embedTwoQubit u v reversePairCnot := by
  ext x y
  have he : (∀ w : V, w ≠ v → w ≠ u → x w=y w) ↔
      (∀ w : V, w ≠ u → w ≠ v → x w=y w) := by
    constructor <;> intro h w hw1 hw2 <;> exact h w hw2 hw1
  simp only [physicalCX,embedTwoQubit,reversePairCnot,Prod.swap_prod_mk,he]

/-- Exact equality, including global phase and the original control direction. -/
theorem physicalCX_three_eq_swap (u v : V) (huv : u ≠ v) :
    physicalCX u v * physicalCX v u * physicalCX u v=physicalSwap u v := by
  rw [physicalCX_reverse_embedding u v]
  change embedTwoQubit u v pairCnot * embedTwoQubit u v reversePairCnot *
    embedTwoQubit u v pairCnot=physicalSwap u v
  rw [embedTwoQubit_mul_same u v huv,embedTwoQubit_mul_same u v huv,
    pairCnot_three_eq_swap,← physicalSwap_eq_embed u v huv]

def swapCXWord (u v : V) : List (V × V) := [(u,v),(v,u),(u,v)]

omit [Fintype V] [DecidableEq V] in
theorem swapCXWord_length (u v : V) : (swapCXWord u v).length=3 := rfl

theorem swapCXWord_gates_unitary (u v : V) (huv : u ≠ v) :
    ∀ e ∈ swapCXWord u v, physicalCX e.1 e.2 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  intro e he
  simp only [swapCXWord,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he | he
  · subst e
    exact physicalCX_unitary u v huv
  · subst e
    exact physicalCX_unitary v u huv.symm
  · subst e
    exact physicalCX_unitary u v huv

/-- The three-gate word is a palindrome, so its forward List.prod is also the
chronological matrix product. General route lists below use the actual operation. -/
theorem swapCXWord_prod (u v : V) (huv : u ≠ v) :
    ((swapCXWord u v).map (fun e => physicalCX e.1 e.2)).prod=physicalSwap u v := by
  simpa only [swapCXWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
    using physicalCX_three_eq_swap u v huv

theorem swapCXWord_operation (u v : V) (huv : u ≠ v) :
    LocalMacroCompiler.operation (fun e : V × V => physicalCX e.1 e.2)
      (swapCXWord u v)=physicalSwap u v := by
  simpa only [swapCXWord,LocalMacroCompiler.operation,one_mul]
    using physicalCX_three_eq_swap u v huv

def routeCXWord (es : List (V × V)) : List (V × V) :=
  es.flatMap (fun e => swapCXWord e.1 e.2)

omit [Fintype V] [DecidableEq V] in
theorem routeCXWord_length (es : List (V × V)) : (routeCXWord es).length=3*es.length := by
  induction es with
  | nil => simp [routeCXWord]
  | cons e es ih =>
    simp only [routeCXWord,List.flatMap_cons,List.length_append,swapCXWord_length,
      List.length_cons] at *
    omega

private theorem chronological_operation_append {M : Type}
    (f : M → Matrix (V → Fin 2) (V → Fin 2) ℂ) (xs ys : List M) :
    LocalMacroCompiler.operation f (xs++ys)=
      LocalMacroCompiler.operation f ys * LocalMacroCompiler.operation f xs := by
  simp only [LocalMacroCompiler.operation_eq_prod,List.reverse_append,List.map_append,List.prod_append]

/-- Substituting three actual CNOT instructions for every chronological SWAP
preserves the full matrix and multiplies its instruction charge by exactly three. -/
theorem routeCXWord_operation (es : List (V × V))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    LocalMacroCompiler.operation (fun e : V × V => physicalCX e.1 e.2)
      (routeCXWord es)=swapRouteMatrix es := by
  induction es with
  | nil => simp only [routeCXWord,List.flatMap_nil,LocalMacroCompiler.operation,swapRouteMatrix]
  | cons e es ih =>
    have he := hne e (by simp)
    have ht := ih (fun a ha => hne a (by simp [ha]))
    rw [routeCXWord,List.flatMap_cons,chronological_operation_append,swapCXWord_operation _ _ he]
    change LocalMacroCompiler.operation (fun e : V × V => physicalCX e.1 e.2)
      (routeCXWord es) * physicalSwap e.1 e.2=swapRouteMatrix (e::es)
    rw [ht,swapRouteMatrix]

theorem routeCXWord_unitary (es : List (V × V))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    LocalMacroCompiler.operation (fun e : V × V => physicalCX e.1 e.2)
      (routeCXWord es) ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [routeCXWord_operation es hne]
  exact swapRouteMatrix_unitary es

#print axioms physicalCX
#print axioms physicalCX_unitary
#print axioms physicalCX_three_eq_swap
#print axioms swapCXWord
#print axioms swapCXWord_length
#print axioms swapCXWord_gates_unitary
#print axioms swapCXWord_prod
#print axioms swapCXWord_operation
#print axioms routeCXWord
#print axioms routeCXWord_length
#print axioms routeCXWord_operation
#print axioms routeCXWord_unitary
end TrotterLongRangeResearch
