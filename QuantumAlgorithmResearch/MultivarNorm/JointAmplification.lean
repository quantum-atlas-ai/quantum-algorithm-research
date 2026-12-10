module

public import QuantumAlgorithmResearch.MultivarNorm.JointAmplificationData
public import QuantumAlgorithmResearch.MultivarNorm.JointMemory

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Amplified selected blocks use one unconditional original query

The extra Unit memory tag carries the original external identity. No nonempty
memory assumption, controlled unknown oracle, or enlarged oracle promise is used.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

theorem packing_amplify_isometry {Aux B M : Type} [Fintype Aux] [Fintype M]
    [DecidableEq M] [DecidableEq B] (R : Matrix Aux (B ⊕ Unit) ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingAmplifyFrame (M := M) R) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry packingAmplifyFrame
  rw [packing_memory_frame_gram,show Rᴴ*R=1 from hR]
  ext i j
  rcases i with ⟨b,m⟩|i <;> rcases j with ⟨c,n⟩|j
  · by_cases hm : m=n <;> by_cases hb : b=c <;>
      simp [packingAmplifyTag,packingAmplifyPort,Matrix.one_apply,hm,hb]
  · simp [packingAmplifyTag]
  · simp [packingAmplifyTag]
  · cases i;cases j
    simp [packingAmplifyTag]

theorem packing_amplify_block {Aux X Y J M S : Type} [Fintype Aux] [Fintype M] [DecidableEq M]
    [Fintype J] [Fintype S] [DecidableEq S]
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ)
    (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) (U : Matrix (Aux × S) (Aux × S) ℂ)
    (hspec : (Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ*U*(Rin ⊗ₖ (1 : Matrix S S ℂ))=packingJointBlock F A) :
    (packingAmplifyFrame (M := M) Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ*packingMemoryRaw (Unit ⊕ M) U*
      (packingAmplifyFrame (M := M) Rin ⊗ₖ (1 : Matrix S S ℂ)) =
    packingJointBlock (fun j => F j ⊗ₖ (1 : Matrix M M ℂ)) A := by
  unfold packingAmplifyFrame
  rw [packing_memory_compress,hspec]
  ext ⟨i,s⟩ ⟨k,t⟩
  rcases i with ⟨y,m⟩|i <;> rcases k with ⟨x,n⟩|k
  · by_cases h : m=n <;> simp [packingAmplifyTag,packingAmplifyPort,packingJointBlock,
      Matrix.kroneckerMap_apply,h]
  · simp [packingAmplifyTag,packingJointBlock]
  · simp [packingAmplifyTag,packingJointBlock]
  · cases i;cases k
    simp [packingAmplifyTag,packingAmplifyPort,packingJointBlock]
end QuantumAlgorithmResearch.MultivarNorm
