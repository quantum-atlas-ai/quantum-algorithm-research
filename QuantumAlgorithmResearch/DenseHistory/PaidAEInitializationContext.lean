import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import QuantumAlgorithmResearch.DenseHistory.PauliClockWeightedSignal
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
One exact unconditional invocation of a finite legal A word in the real AE
layout. The original tags are shifted past the AE flag, lifted past the
shared AND, and then placed by Common.controllerEmbedding. This does not
approximate initialization by a pair of controlled invocations.

The existing common frame is used throughout. Counter, AE flag and every
old A wire are arbitrary coherent inputs; only the frame's actual fresh
scratch is initialized. The exact rectangular identity retains the shared
AND as a clean spectator. Address equivalences are proof coordinates, not
executed routing gates. This file builds neither a seed nor an AE loop.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEInitializationContext

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

/-- [AE flag, all D old A wires, shared AND]; both new wires are spectators. -/
def localWord {D : ℕ} (Aword : List (Instruction D)) : List (Instruction (D+2)) :=
  TaylorPrefixLift.prefixWord 1 (FinitePauliControlPrefix.prependWord Aword)

def instructions (h D : ℕ) (Aword : List (Instruction D)) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  renameWord (PaidAECommonFrame.controllerEmbedding h D) (localWord Aword)

noncomputable def localTarget {D : ℕ} (Aword : List (Instruction D)) :
    Matrix (Bool × Reg D) (Bool × Reg D) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (matrix Aword)

noncomputable def target (h D : ℕ) (Aword : List (Instruction D)) :
    Matrix (PaidAECommonFrame.Logical h D) (PaidAECommonFrame.Logical h D) ℂ :=
  TensorGate (1 : Matrix (Reg h) (Reg h) ℂ) (localTarget Aword)

theorem localWord_length {D : ℕ} (Aword : List (Instruction D)) :
    (localWord Aword).length=Aword.length := by
  rw [localWord,TaylorPrefixLift.prefixWord_length,FinitePauliControlPrefix.prependWord_length]

theorem localWord_legal {D : ℕ} (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((localWord Aword).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources 1 _
    (FinitePauliControlPrefix.prependWord_legal Aword hA)).1

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (hk : ∀ i,A*ᵥQatlib.Foundations.PureStateMath.Ket i=B*ᵥQatlib.Foundations.PureStateMath.Ket i) : A=B := by
  ext o i
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun (hk i) o

private theorem identity_tensor_ket {C O I : Type*} [Fintype C] [DecidableEq C]
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (L : Matrix O I ℂ) (c : C) (i : I) :
    ((1 : Matrix C C ℂ) ⊗ₖ L)*ᵥQatlib.Foundations.PureStateMath.Ket (c,i)=TensorState (Qatlib.Foundations.PureStateMath.Ket c) (L*ᵥQatlib.Foundations.PureStateMath.Ket i) := by
  funext ⟨a,o⟩
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,TensorState,Matrix.one_apply]

/-- The same actual unconditional shifted word in the real Bool/old reader. -/
theorem reader_intertwining {D : ℕ} (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (FinitePauliControlPrefix.prependWord Aword)*PaidAECommonFrame.readerFrame D=
      PaidAECommonFrame.readerFrame D*localTarget Aword := by
  apply matrix_eq_of_kets
  intro p
  simp only [← Matrix.mulVec_mulVec,PaidAECommonFrame.readerFrame,
    PauliFiniteEnvironmentEvolution.rowRelabel_mulVec,Matrix.one_mulVec]
  have hh:=FinitePauliControlPrefix.prependWord_run_joint Aword hA (Qatlib.Foundations.PureStateMath.Ket p)
  rw [run_reflectionCompile] at hh
  simpa only [ApplyGate,matrix,parallelOracle_eq_kronecker,localTarget,TensorGate] using hh

/-- This fresh AND is genuinely restored; no dirty-AND action is postulated. -/
theorem local_intertwining {D : ℕ} (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (localWord Aword)*PaidAECommonFrame.localInputFrame D=
      PaidAECommonFrame.localInputFrame D*localTarget Aword := by
  have hp := PauliClockWeightedSignal.prefix_clean_intertwining 1
    (FinitePauliControlPrefix.prependWord Aword)
    (FinitePauliControlPrefix.prependWord_legal Aword hA)
  change matrix (localWord Aword)*cleanFrame D=
    cleanFrame D*matrix (FinitePauliControlPrefix.prependWord Aword) at hp
  unfold PaidAECommonFrame.localInputFrame
  rw [← Matrix.mul_assoc,hp,Matrix.mul_assoc,reader_intertwining Aword hA,
    ← Matrix.mul_assoc]

/-- Actual context transport for any finite legal local word, on the
existing common contextFrame, including an arbitrarily dirty local AND. -/
theorem local_context (h D : ℕ) (word : List (Instruction (D+2)))
    (hw : reflectionLegal (word.map interpret)) :
    matrix (renameWord (PaidAECommonFrame.controllerEmbedding h D) word)*
        PaidAECommonFrame.contextFrame h D=
      PaidAECommonFrame.contextFrame h D*
        ((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ matrix word) := by
  apply matrix_eq_of_kets
  intro ⟨x,y⟩
  simp only [← Matrix.mulVec_mulVec,PaidAECommonFrame.contextFrame_ket,identity_tensor_ket,
    PaidAECommonFrame.contextFrame_tensor]
  have hh:=context_program (PaidAECommonFrame.controllerEmbedding h D)
    (PaidAECommonFrame.counterBackground h D x) word hw (Qatlib.Foundations.PureStateMath.Ket y)
  rw [wire_context_ket,run_reflectionCompile,run_reflectionCompile] at hh
  exact hh

private theorem tensor_intertwining {G C O I : Type*}
    [Fintype G] [Fintype C] [DecidableEq C] [Fintype O] [Fintype I]
    (M : Matrix G G ℂ) (K : Matrix G (C × O) ℂ) (S : Matrix O O ℂ)
    (L : Matrix O I ℂ) (T : Matrix I I ℂ)
    (hm : M*K=K*((1 : Matrix C C ℂ) ⊗ₖ S)) (hl : S*L=L*T) :
    M*(K*((1 : Matrix C C ℂ) ⊗ₖ L))=
      (K*((1 : Matrix C C ℂ) ⊗ₖ L))*((1 : Matrix C C ℂ) ⊗ₖ T) := by
  calc
    _ = K*(((1 : Matrix C C ℂ) ⊗ₖ S)*((1 : Matrix C C ℂ) ⊗ₖ L)) := by
      rw [← Matrix.mul_assoc M K,hm,Matrix.mul_assoc]
    _ = K*((1 : Matrix C C ℂ) ⊗ₖ (S*L)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    _ = K*((1 : Matrix C C ℂ) ⊗ₖ (L*T)) := by rw [hl]
    _ = K*(((1 : Matrix C C ℂ) ⊗ₖ L)*((1 : Matrix C C ℂ) ⊗ₖ T)) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    _ = _ := (Matrix.mul_assoc _ _ _).symm

/-- One exact actual invocation of A, uniformly on all counter/AE/old inputs. -/
theorem intertwining (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (instructions h D Aword)*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*target h D Aword := by
  rw [PaidAECommonFrame.frame_factor]
  change matrix (instructions h D Aword)*
      (PaidAECommonFrame.contextFrame h D*
        ((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ PaidAECommonFrame.localInputFrame D))=
    (PaidAECommonFrame.contextFrame h D*
        ((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ PaidAECommonFrame.localInputFrame D))*
      ((1 : Matrix (Reg h) (Reg h) ℂ) ⊗ₖ localTarget Aword)
  exact tensor_intertwining _ _ _ _ _ (local_context h D _ (localWord_legal Aword hA))
    (local_intertwining Aword hA)

theorem coherent (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (instructions h D Aword)*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ(target h D Aword*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M => M*ᵥψ) (intertwining h D Aword hA)

theorem instructions_length (h D : ℕ) (Aword : List (Instruction D)) :
    (instructions h D Aword).length=Aword.length := by
  rw [instructions,renameWord_length,localWord_length]

theorem resources (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((instructions h D Aword).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D Aword).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D Aword).map interpret))=Aword.length := by
  refine ⟨renameWord_legal _ _ (localWord_legal Aword hA),queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,instructions_length]

theorem instructions_unitary (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (instructions h D Aword) ∈ Matrix.unitaryGroup (Reg (PaidAECommonFrame.physicalWidth h D)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources h D Aword hA).1

theorem target_unitary (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    target h D Aword ∈ Matrix.unitaryGroup (PaidAECommonFrame.Logical h D) ℂ :=
  tensorGate_unitary (Submonoid.one_mem _)
    (tensorGate_unitary (Submonoid.one_mem _) (reflectionProgramMatrix_unitary _ hA))

theorem inverse_matrix (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (wordAdjoint (instructions h D Aword))=(matrix (instructions h D Aword))ᴴ :=
  matrix_wordAdjoint _ (resources h D Aword hA).1

theorem inverse_intertwining (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (wordAdjoint (instructions h D Aword))*PaidAECommonFrame.frame h D=
      PaidAECommonFrame.frame h D*(target h D Aword)ᴴ := by
  rw [inverse_matrix h D Aword hA]
  exact adjoint_intertwining _ _ _ (instructions_unitary h D Aword hA)
    (target_unitary h D Aword hA) (intertwining h D Aword hA)

theorem inverse_coherent (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) :
    matrix (wordAdjoint (instructions h D Aword))*ᵥ(PaidAECommonFrame.frame h D*ᵥψ)=
      PaidAECommonFrame.frame h D*ᵥ((target h D Aword)ᴴ*ᵥψ) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M => M*ᵥψ)
    (inverse_intertwining h D Aword hA)

theorem inverse_resources (h D : ℕ) (Aword : List (Instruction D))
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions h D Aword)).map interpret) ∧
      (wordAdjoint (instructions h D Aword)).length=Aword.length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions h D Aword)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions h D Aword)).map interpret))=Aword.length := by
  refine ⟨?_,?_,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources h D Aword hA).1
  · rw [wordAdjoint_length,instructions_length]
  · rw [gateCount_reflectionCompile,List.length_map,wordAdjoint_length,instructions_length]

theorem instructions_nil (h D : ℕ) : instructions h D []=[] := rfl

theorem target_nil (h D : ℕ) : target h D []=1 := by
  change TensorGate (1 : Matrix (Reg h) (Reg h) ℂ)
    (TensorGate (1 : Matrix Bool Bool ℂ) (1 : Matrix (Reg D) (Reg D) ℂ))=1
  rw [tensorGate_one,tensorGate_one]

end QuantumAlgorithmResearch.DenseHistory.PaidAEInitializationContext
