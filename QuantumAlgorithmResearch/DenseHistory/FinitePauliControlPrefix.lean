import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Prepend one real outer-control wire to an actual known finite instruction word.
The constructor only renames each old i to i.succ; it does not read matrices.
The actual reader keeps the outer Boolean bit and every old physical bit.

The full matrix identity is derived from the existing context program, with
all old work and the outer bit unrestricted. It supplies the unconditional
parallel preparation/comparison factors needed by
Qatlib.Concepts.HspRecovery.SourceReduction.controlled_sandwich; this file does not
construct a whole signed-Pauli source or a SELECT table.

N=0 is included without constructing an element of Fin 0.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliControlPrefix

open Matrix Qatlib TaylorFiniteInstructions TaylorInstructionEmbedding
open scoped Classical BigOperators

/-- Computable old-wire shift, leaving physical wire zero outside its range. -/
def shiftEmbedding (N : ℕ) : Fin N ↪ Fin (N+1) :=
  ⟨Fin.succ,Fin.succ_injective N⟩

@[simp] theorem shiftEmbedding_apply (N : ℕ) (i : Fin N) :
    shiftEmbedding N i=i.succ := rfl

def prependWord {N : ℕ} (word : List (Instruction N)) : List (Instruction (N+1)) :=
  renameWord (shiftEmbedding N) word

theorem prependWord_nil (N : ℕ) : prependWord ([] : List (Instruction N))=[] := rfl

theorem prependWord_append {N : ℕ} (word tail : List (Instruction N)) :
    prependWord (word++tail)=prependWord word++prependWord tail :=
  renameWord_append (shiftEmbedding N) word tail

theorem prependWord_length {N : ℕ} (word : List (Instruction N)) :
    (prependWord word).length=word.length := renameWord_length (shiftEmbedding N) word

theorem prependWord_adjoint {N : ℕ} (word : List (Instruction N)) :
    prependWord (wordAdjoint word)=wordAdjoint (prependWord word) :=
  renameWord_wordAdjoint (shiftEmbedding N) word

theorem prependWord_legal {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionLegal ((prependWord word).map interpret) :=
  renameWord_legal (shiftEmbedding N) word hw

theorem prependWord_resources {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionLegal ((prependWord word).map interpret) ∧
      QueryCount (reflectionCompile ((prependWord word).map interpret))=0 ∧
      GateCount (reflectionCompile ((prependWord word).map interpret))=word.length :=
  renameWord_resources (shiftEmbedding N) word hw

/-- This reads every physical coordinate; it is not a projection or reset. -/
def readEquiv (N : ℕ) : Reg (N+1) ≃ Bool × Reg N where
  toFun x := (x 0,fun i => x i.succ)
  invFun y := Fin.cases y.1 y.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv y := by
    rcases y with ⟨b,x⟩
    rfl

@[simp] theorem readEquiv_apply (N : ℕ) (x : Reg (N+1)) :
    readEquiv N x=(x 0,fun i => x i.succ) := rfl

@[simp] theorem readEquiv_symm_zero (N : ℕ) (b : Bool) (x : Reg N) :
    (readEquiv N).symm (b,x) 0=b := rfl

@[simp] theorem readEquiv_symm_succ (N : ℕ) (b : Bool) (x : Reg N) (i : Fin N) :
    (readEquiv N).symm (b,x) i.succ=x i := rfl

private def background (N : ℕ) (b : Bool) : Reg (N+1) :=
  (readEquiv N).symm (b,ZeroStr N)

private theorem context_join (N : ℕ) (b : Bool) (x : Reg N) :
    wireContextExtend (shiftEmbedding N) (background N b) x=(readEquiv N).symm (b,x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hout : ¬∃ j : Fin N, shiftEmbedding N j=0 := by
      rintro ⟨j,hj⟩
      exact Fin.succ_ne_zero j hj
    exact (wire_context_extend N (N+1) (shiftEmbedding N) (background N b)).2.1 x 0 hout
  · exact (wire_context_extend N (N+1) (shiftEmbedding N) (background N b)).1 x j

private theorem context_embed_apply (N : ℕ) (b c : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) (x : Reg N) :
    wireContextEmbed (shiftEmbedding N) (background N c) ψ ((readEquiv N).symm (b,x))=
      ψ x*(if b=c then (1:ℂ) else 0) := by
  have he (u : Reg N) :
      (readEquiv N).symm (b,x)=(readEquiv N).symm (c,u) ↔ u=x ∧ b=c := by
    constructor
    · intro h
      have h' := (readEquiv N).symm.injective h
      exact ⟨(congrArg Prod.snd h').symm,congrArg Prod.fst h'⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [wireContextEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,context_join,Qatlib.Foundations.PureStateMath.Ket]
  simp_rw [he]
  by_cases h : b=c
  · simp [h,mul_ite]
  · simp [h]

/-- Complete matrix of the same tag-shifted physical word in its actual
outer/old reader. This covers dirty old work and coherent outer spectators. -/
theorem prependWord_matrix {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    relabelGate (readEquiv N) (reflectionProgramMatrix ((prependWord word).map interpret))=
      parallelOracle (J := Bool) (reflectionProgramMatrix (word.map interpret)) := by
  ext l r
  rcases l with ⟨b,x⟩
  rcases r with ⟨c,u⟩
  change reflectionProgramMatrix ((prependWord word).map interpret)
    ((readEquiv N).symm (b,x)) ((readEquiv N).symm (c,u))=
      parallelOracle (J := Bool) (reflectionProgramMatrix (word.map interpret)) (b,x) (c,u)
  have hrun := context_program (shiftEmbedding N) (background N c) word hw (Qatlib.Foundations.PureStateMath.Ket u)
  rw [wire_context_ket,context_join,run_reflectionCompile,run_reflectionCompile] at hrun
  have hv := congrFun hrun ((readEquiv N).symm (b,x))
  rw [context_embed_apply] at hv
  simpa [prependWord,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,parallelOracle,Qatlib.Concepts.BlockEncoding.LCU.select,mul_comm] using hv

/-- The physical-coordinate form is available to an actual word consumer. -/
theorem prependWord_matrix_physical {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionProgramMatrix ((prependWord word).map interpret)=
      relabelGate (readEquiv N).symm
        (parallelOracle (J := Bool) (reflectionProgramMatrix (word.map interpret))) := by
  have h := congrArg (fun M => relabelGate (readEquiv N).symm M) (prependWord_matrix word hw)
  simpa only [relabelGate_relabelGate] using h

/-- No factorization or clean assumption on the joint outer/old input. -/
theorem prependWord_run_joint {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg N)) :
    Run 1 (reflectionCompile ((prependWord word).map interpret))
      (relabelState (readEquiv N).symm ψ)=
      relabelState (readEquiv N).symm
        (ApplyGate (parallelOracle (J := Bool) (reflectionProgramMatrix (word.map interpret))) ψ) := by
  rw [run_reflectionCompile,prependWord_matrix_physical word hw,applyGate_relabelGate]

theorem prependWord_run_physical {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+1))) :
    Run 1 (reflectionCompile ((prependWord word).map interpret)) ψ=
      relabelState (readEquiv N).symm
        (ApplyGate (parallelOracle (J := Bool) (reflectionProgramMatrix (word.map interpret)))
          (relabelState (readEquiv N) ψ)) := by
  have h := prependWord_run_joint word hw (relabelState (readEquiv N) ψ)
  simpa only [relabelState_relabelState] using h

theorem prependWord_unitary {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionProgramMatrix ((prependWord word).map interpret) ∈
      Matrix.unitaryGroup (Reg (N+1)) ℂ :=
  reflectionProgramMatrix_unitary _ (prependWord_legal word hw)

end QuantumAlgorithmResearch.DenseHistory.FinitePauliControlPrefix
