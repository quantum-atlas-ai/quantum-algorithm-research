module

public import QuantumAlgorithmResearch.MultivarNorm.JointMemoryData

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Saved banks from one original identity port

All identities hold for arbitrary completions of the supplied raw block.
Memory amplification is a relabeling of an unconditional original query.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open Qatlib.Concepts.BlockEncoding.LCU
open scoped Kronecker

/-- The memory extension uses the same raw query on every label. -/
theorem packing_memory_raw_parallel {M Aux S : Type} [DecidableEq M]
    (U : Matrix (Aux × S) (Aux × S) ℂ) :
    packingMemoryRaw M U = Qatlib.Foundations.PureStateMath.BornBridge.relabelGate
      (Equiv.prodAssoc M Aux S).symm (parallelOracle (J := M) U) := by
  ext ⟨⟨m,a⟩,s⟩ ⟨⟨n,b⟩,t⟩
  simp [packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight,
    Qatlib.Foundations.PureStateMath.BornBridge.relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    parallelOracle, select, ite_mul]

/-- Reverse queries remain original reverse queries, not a new access primitive. -/
theorem packing_memory_raw_adjoint {M Aux S : Type} [DecidableEq M]
    (U : Matrix (Aux × S) (Aux × S) ℂ) :
    (packingMemoryRaw M U)ᴴ = packingMemoryRaw M Uᴴ := by
  ext ⟨⟨m,a⟩,s⟩ ⟨⟨n,b⟩,t⟩
  by_cases h : m = n <;>
    simp [packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight,
      Matrix.conjTranspose_apply, h, eq_comm]

/-- Unitarity is inherited without inspecting any unspecified block. -/
theorem packing_memory_raw_unitary {M Aux S : Type}
    [Fintype M] [DecidableEq M] [Fintype Aux] [DecidableEq Aux]
    [Fintype S] [DecidableEq S] {U : Matrix (Aux × S) (Aux × S) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Aux × S) ℂ) :
    packingMemoryRaw M U ∈ Matrix.unitaryGroup ((M × Aux) × S) ℂ := by
  rw [packing_memory_raw_parallel]
  exact Qatlib.Concepts.BlockEncoding.EncodingCore.relabelGate_mem_unitary (parallelOracle_unitary hU) _

/-- Memory equality is the only extra factor in the numerical frame Gram. -/
theorem packing_memory_frame_gram {M Aux I O K L : Type}
    [Fintype M] [DecidableEq M] [Fintype Aux]
    (P : Matrix Aux I ℂ) (Q : Matrix Aux O ℂ)
    (tagP : K → M) (tagQ : L → M) (portP : K → I) (portQ : L → O) :
    (packingMemoryFrame P tagP portP)ᴴ * packingMemoryFrame Q tagQ portQ =
      fun i j => if tagP i = tagQ j then (Pᴴ * Q) (portP i) (portQ j) else 0 := by
  ext i j
  by_cases h : tagP i = tagQ j <;>
    simp [packingMemoryFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul, Finset.sum_ite_irrel, h, eq_comm]

/-- A memory-compressed raw block is the original block times label equality. -/
theorem packing_memory_compress {M Aux I O K L S : Type}
    [Fintype M] [DecidableEq M] [Fintype Aux] [Fintype S] [DecidableEq S]
    (P : Matrix Aux I ℂ) (Q : Matrix Aux O ℂ)
    (tagP : K → M) (tagQ : L → M) (portP : K → I) (portQ : L → O)
    (U : Matrix (Aux × S) (Aux × S) ℂ) :
    (packingMemoryFrame P tagP portP ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
      packingMemoryRaw M U * (packingMemoryFrame Q tagQ portQ ⊗ₖ (1 : Matrix S S ℂ)) =
    fun i j => if tagP i.1 = tagQ j.1 then
      ((P ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U * (Q ⊗ₖ (1 : Matrix S S ℂ)))
        (portP i.1, i.2) (portQ j.1, j.2) else 0 := by
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases h : tagP i = tagQ j <;>
    simp [packingMemoryFrame, packingMemoryRaw, Qatlib.Concepts.BlockEncoding.EncodingCore.independentLiftRight,
      Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul, Finset.sum_ite_irrel, h, eq_comm]

/-- The work label retains the entire numerical frame Gram. -/
theorem packing_memory_work_isometry {Aux I X : Type}
    [Fintype Aux] [Fintype X] [DecidableEq X] [DecidableEq I]
    (R : Matrix Aux I ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemoryWork X R) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry packingMemoryWork
  rw [packing_memory_frame_gram, show Rᴴ * R = 1 from hR]
  ext i j
  rfl

/-- A single unit external column supplies an isometry of every saved dimension. -/
theorem packing_memory_saved_isometry {Aux I X : Type}
    [Fintype Aux] [Fintype X] [DecidableEq X] [DecidableEq I]
    (R : Matrix Aux (I ⊕ Unit) ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved X R) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry packingMemorySaved
  rw [packing_memory_frame_gram, show Rᴴ * R = 1 from hR]
  ext i j
  simp [Matrix.one_apply]

/-- Disjoint memory labels give orthogonality without a further oracle promise. -/
theorem packing_memory_work_saved {Aux I O X : Type}
    [Fintype Aux] [Fintype X] [DecidableEq X]
    (P : Matrix Aux I ℂ) (Q : Matrix Aux (O ⊕ Unit) ℂ) :
    (packingMemoryWork X P)ᴴ * packingMemorySaved X Q = 0 := by
  unfold packingMemoryWork packingMemorySaved
  rw [packing_memory_frame_gram]
  rfl

/-- The work copy preserves the complete specified block, not just its corners. -/
theorem packing_memory_work_block {Aux I O X S : Type}
    [Fintype Aux] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (P : Matrix Aux I ℂ) (Q : Matrix Aux O ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ) :
    (packingMemoryWork X P ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
      packingMemoryRaw (Unit ⊕ X) U * (packingMemoryWork X Q ⊗ₖ (1 : Matrix S S ℂ)) =
    (P ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U * (Q ⊗ₖ (1 : Matrix S S ℂ)) := by
  unfold packingMemoryWork
  rw [packing_memory_compress]
  ext i j
  simp

/-- The original single external identity corner becomes the whole saved bank. -/
theorem packing_memory_saved_block {X Y J Aux S : Type}
    [Fintype X] [DecidableEq X] [Fintype J] [Fintype Aux]
    [Fintype S] [DecidableEq S]
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ)
    (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ)
    (hspec : (Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)) =
      packingJointBlock F A) :
    (packingMemorySaved X Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
      packingMemoryRaw (Unit ⊕ X) U * (packingMemorySaved X Rin ⊗ₖ (1 : Matrix S S ℂ)) =
      1 := by
  unfold packingMemorySaved
  rw [packing_memory_compress, hspec]
  ext ⟨x,s⟩ ⟨y,t⟩
  by_cases h : x = y <;> simp [packingJointBlock, Matrix.one_apply, h]

/-- Numerical auxiliary dimension, including the empty-state boundary. -/
theorem packing_memory_dimension (Aux X : Type) [Fintype Aux] [Fintype X] :
    Fintype.card (PackingMemoryAux Aux X) = (1 + Fintype.card X) * Fintype.card Aux := by
  simp [PackingMemoryAux]

/-- G34: construct every required bank from the original single identity port. -/
theorem packing_memory_banks : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
    [_unusedFintypeY : Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Aux] [DecidableEq Aux]
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ)
    (F : J → Matrix Y X ℂ),
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemoryWork X Rin) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemoryWork X Fout) ∧
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved X Rin) ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (packingMemorySaved X Fout) ∧
  (packingMemoryWork X Rin)ᴴ * packingMemorySaved X Rin = 0 ∧
  (packingMemoryWork X Fout)ᴴ * packingMemorySaved X Fout = 0 ∧
  Fintype.card (PackingMemoryAux Aux X) = (1 + Fintype.card X) * Fintype.card Aux ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  let V := packingMemoryRaw (Unit ⊕ X) U
  V ∈ Matrix.unitaryGroup (PackingMemoryAux Aux X × S) ℂ ∧
  (Matrix.kronecker (packingMemoryWork X Fout) (1 : Matrix S S ℂ))ᴴ * V *
    Matrix.kronecker (packingMemoryWork X Rin) (1 : Matrix S S ℂ) = packingJointBlock F A ∧
  (Matrix.kronecker (packingMemorySaved X Fout) (1 : Matrix S S ℂ))ᴴ * V *
    Matrix.kronecker (packingMemorySaved X Rin) (1 : Matrix S S ℂ) = 1 ∧
  V = Qatlib.Foundations.PureStateMath.BornBridge.relabelGate (Equiv.prodAssoc (Unit ⊕ X) Aux S).symm
    (parallelOracle (J := Unit ⊕ X) U) ∧
  Vᴴ = packingMemoryRaw (Unit ⊕ X) Uᴴ := by
  intro X Y J Aux _ _ _ _ _ _ _ Rin Fout F hR hF
  refine ⟨packing_memory_work_isometry Rin hR, packing_memory_work_isometry Fout hF,
    packing_memory_saved_isometry Rin hR, packing_memory_saved_isometry Fout hF,
    packing_memory_work_saved Rin Rin, packing_memory_work_saved Fout Fout,
    packing_memory_dimension Aux X, ?_⟩
  intro S _ _ A U hU hspec
  refine ⟨packing_memory_raw_unitary hU, ?_, packing_memory_saved_block Rin Fout F A U hspec,
    packing_memory_raw_parallel U, packing_memory_raw_adjoint U⟩
  exact (packing_memory_work_block Fout Rin U).trans hspec

end QuantumAlgorithmResearch.MultivarNorm
