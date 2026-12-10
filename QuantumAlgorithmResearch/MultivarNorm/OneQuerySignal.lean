module

public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignalData
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # One original query with auxiliary-only numerical gates

The raw signal oracle may contain arbitrary operator-valued blocks and arbitrary
unitary completion. Only the previously constructed numerical gates are lifted.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

variable {X R M Z S : Type} [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
  [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]

omit [DecidableEq X] [Fintype R] in
private theorem signal_clean_isometry {J : Matrix X R ℂ} (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oneQueryClean J) := by
  simpa [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, oneQueryClean,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows] using hJ

private theorem signal_copy_unitary {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    oneQueryCopy U ∈ unitaryGroup (X ⊕ X) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  simp [oneQueryCopy, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    hU, Matrix.fromBlocks_one]

/-- A numerical relabeling identifies the copy sum with one memory bit. -/
def oneQueryCopyAddress (A : Type) : (A ⊕ A) ≃ Bool × A where
  toFun := Sum.elim (fun a => (false, a)) (fun a => (true, a))
  invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro ⟨b,a⟩; cases b <;> rfl

omit [Fintype X] [DecidableEq X] in
/-- The duplicated query is a single unconditional memory-amplified raw query. -/
theorem oneQueryCopy_parallel (U : Matrix X X ℂ) :
    oneQueryCopy U = relabelGate (oneQueryCopyAddress X).symm
      (parallelOracle (J := Bool) U) := by
  ext i j
  cases i <;> cases j <;>
    simp [oneQueryCopy, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      oneQueryCopyAddress, parallelOracle, select]

theorem oneQuerySignalRaw_unitary {U : Matrix (X × S) (X × S) ℂ}
    (hU : U ∈ unitaryGroup (X × S) ℂ) :
    oneQuerySignalRaw U ∈ unitaryGroup ((X ⊕ X) × S) ℂ :=
  relabelGate_mem_unitary (signal_copy_unitary hU) _

private theorem signal_mul {A B C : Type} [Fintype B]
    (P : Matrix A B ℂ) (Q : Matrix B C ℂ) :
    (P ⊗ₖ (1 : Matrix S S ℂ)) * (Q ⊗ₖ (1 : Matrix S S ℂ)) =
      (P * Q) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq X] [Fintype R] in
theorem oneQuerySignalFrame_isometry {J : Matrix X R ℂ} (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oneQuerySignalFrame (S := S) J) := by
  change (oneQueryClean J ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
    (oneQueryClean J ⊗ₖ (1 : Matrix S S ℂ)) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, signal_mul,
    show (oneQueryClean J)ᴴ * oneQueryClean J = 1 from signal_clean_isometry hJ,
    Matrix.one_kronecker_one]

omit [Fintype R] [DecidableEq R] in
private theorem clean_factor (J : Matrix X R ℂ) :
    oneQueryClean J = oneQueryClean (1 : Matrix X X ℂ) * J := by
  simp [oneQueryClean, Matrix.fromRows_mul]

omit [Fintype R] [DecidableEq R] in
theorem oneQuerySignalFrame_factor (J : Matrix X R ℂ) :
    oneQuerySignalFrame (S := S) J =
      oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ) *
        (J ⊗ₖ (1 : Matrix S S ℂ)) := by
  simp only [oneQuerySignalFrame, signal_mul, ← clean_factor]

/-- The clean copy intertwines every raw oracle, including its failure blocks. -/
theorem oneQuerySignalRaw_clean (U : Matrix (X × S) (X × S) ℂ) :
    oneQuerySignalRaw U * oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ) =
      oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ) * U := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases i <;>
    simp [oneQuerySignalRaw, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      oneQueryCopy, oneQuerySignalFrame, oneQueryClean,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.one_apply]

omit [Fintype R] [DecidableEq M] [Fintype Z] [DecidableEq Z] in
/-- G21: the same numerical gates work for every signal dimension and completion. -/
theorem one_query_signal (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X Z ℂ) (K : Matrix R M ℂ)
    (P D : Matrix (X ⊕ X) (X ⊕ X) ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) (hP : P ∈ unitaryGroup (X ⊕ X) ℂ)
    (hD : D ∈ unitaryGroup (X ⊕ X) ℂ)
    (hPJ : P * oneQueryClean J = oneQueryClean Rin)
    (hPS : P * oneQueryClean Sc = oneQueryClean Sin)
    (hDS : D * oneQueryClean Sout = oneQueryClean Sc)
    (hrow : (oneQueryClean J)ᴴ * D * oneQueryClean (1 : Matrix X X ℂ) = K * Fᴴ)
    (U : Matrix (X × S) (X × S) ℂ) (hU : U ∈ unitaryGroup (X × S) ℂ)
    (hUS : U * (Sin ⊗ₖ (1 : Matrix S S ℂ)) = Sout ⊗ₖ (1 : Matrix S S ℂ)) :
    WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) ∧
    adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
    adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
    ProjectedUnitaryEncoding
      ((K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)))
      (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
      (oneQuerySignalFrame J) (oneQuerySignalFrame J) ∧
    evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) *
      oneQuerySignalFrame Sc = oneQuerySignalFrame Sc := by
  have hWP : WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) := by
    simp only [oneQuerySignalWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
    exact ⟨tensorGate_unitary hD (unitaryGroup S ℂ).one_mem,
      tensorGate_unitary hP (unitaryGroup S ℂ).one_mem⟩
  have heval : evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) =
      (D ⊗ₖ (1 : Matrix S S ℂ)) * oneQuerySignalRaw U *
        (P ⊗ₖ (1 : Matrix S S ℂ)) := by
    simp [oneQuerySignalWord, evaluate, instructionMatrix, Matrix.mul_assoc]
  have hprep (A B : Matrix X Z ℂ) (h : P * oneQueryClean A = oneQueryClean B) :
      (P ⊗ₖ (1 : Matrix S S ℂ)) * oneQuerySignalFrame A = oneQuerySignalFrame B := by
    rw [oneQuerySignalFrame, signal_mul, h]
    rfl
  have hprepJ : (P ⊗ₖ (1 : Matrix S S ℂ)) * oneQuerySignalFrame J =
      oneQuerySignalFrame (S := S) Rin := by
    rw [oneQuerySignalFrame, signal_mul, hPJ]
    rfl
  have hrowS : (oneQuerySignalFrame (S := S) J)ᴴ *
      (D ⊗ₖ (1 : Matrix S S ℂ)) *
      oneQuerySignalFrame (S := S) (1 : Matrix X X ℂ) =
        (K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) := by
    simp only [oneQuerySignalFrame, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, signal_mul, hrow]
  refine ⟨hWP, by simp [oneQuerySignalWord, adjointQueryCount],
    by simp [oneQuerySignalWord, adjointGateCount],
    ⟨hWP.evaluate_unitary (oneQuerySignalRaw_unitary hU),
      oneQuerySignalFrame_isometry hJ, oneQuerySignalFrame_isometry hJ, ?_⟩, ?_⟩
  · rw [compress, heval]
    simp only [Matrix.mul_assoc]
    rw [hprepJ, oneQuerySignalFrame_factor Rin]
    rw [← Matrix.mul_assoc (oneQuerySignalRaw U), oneQuerySignalRaw_clean]
    simpa only [Matrix.mul_assoc] using
      congrArg (fun A => A * U * (Rin ⊗ₖ (1 : Matrix S S ℂ))) hrowS
  · rw [heval]
    simp only [Matrix.mul_assoc]
    rw [hprep Sc Sin hPS, oneQuerySignalFrame_factor Sin,
      ← Matrix.mul_assoc (oneQuerySignalRaw U), oneQuerySignalRaw_clean]
    simp only [Matrix.mul_assoc]
    rw [hUS, ← oneQuerySignalFrame_factor Sout]
    rw [oneQuerySignalFrame, signal_mul, hDS]
    rfl

end QuantumAlgorithmResearch.MultivarNorm
