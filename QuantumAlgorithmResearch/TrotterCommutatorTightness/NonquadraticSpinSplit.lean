import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticInput
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge

/-! Actual spin-register splitting, including local and internal bond
matrices. This is a Hilbert-space tensor identity, not source commutant data. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (edgeLeft edgeRight Z)
open Qatlib.Concepts.TensorRegisters.RegisterModel (productMatrix productMatrix_one)
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

def spinSplit (M K : ℕ) :
    (Fin (M+K) → Fin 2) ≃ (Fin M → Fin 2) × (Fin K → Fin 2) :=
  (Fin.appendEquiv M K).symm

def spinSplitAlg (M K : ℕ) :
    RegisterMatrix (M+K) ≃ₐ[ℝ]
      Matrix ((Fin M → Fin 2) × (Fin K → Fin 2))
        ((Fin M → Fin 2) × (Fin K → Fin 2)) ℂ :=
  Matrix.reindexAlgEquiv ℝ ℂ (spinSplit M K)

theorem spinSplit_productMatrix (M K : ℕ) (A : Fin (M+K) → LocalMatrix) :
    spinSplitAlg M K (productMatrix A) =
      productMatrix (fun i : Fin M => A (i.castAdd K)) ⊗ₖ
        productMatrix (fun i : Fin K => A (i.natAdd M)) := by
  ext x y
  change (∏ i : Fin (M+K), A i (Fin.append x.1 x.2 i) (Fin.append y.1 y.2 i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem spinSplit_complex_smul (M K : ℕ) (a : ℂ) (A : RegisterMatrix (M+K)) :
    spinSplitAlg M K (a • A) = a • spinSplitAlg M K A := by
  ext x y
  rfl

theorem spinSplit_slot_left (M K : ℕ) (j : Fin M) (A : LocalMatrix) :
    spinSplitAlg M K (slot (j.castAdd K) A) =
      slot j A ⊗ₖ (1 : RegisterMatrix K) := by
  rw [slot,spinSplit_productMatrix]
  have hl : (fun i : Fin M => if i.castAdd K=j.castAdd K then A else 1) =
      (fun i : Fin M => if i=j then A else 1) := by funext i; simp
  have hr : (fun i : Fin K => if i.natAdd M=j.castAdd K then A else 1) =
      (fun _ : Fin K => (1 : LocalMatrix)) := by
    funext i
    have hn : i.natAdd M ≠ j.castAdd K := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [if_neg hn]
  rw [hl,hr,productMatrix_one]
  rfl

theorem spinSplit_slot_right (M K : ℕ) (j : Fin K) (A : LocalMatrix) :
    spinSplitAlg M K (slot (j.natAdd M) A) =
      (1 : RegisterMatrix M) ⊗ₖ slot j A := by
  rw [slot,spinSplit_productMatrix]
  have hl : (fun i : Fin M => if i.castAdd K=j.natAdd M then A else 1) =
      (fun _ : Fin M => (1 : LocalMatrix)) := by
    funext i
    have hn : i.castAdd K ≠ j.natAdd M := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [if_neg hn]
  have hr : (fun i : Fin K => if i.natAdd M=j.natAdd M then A else 1) =
      (fun i : Fin K => if i=j then A else 1) := by funext i; simp
  rw [hl,hr,productMatrix_one]
  rfl

def leftBlockEdge (M K : ℕ) (e : Fin (M-1)) : Fin (M+K-1) := ⟨e.val,by omega⟩

def rightBlockEdge (M K : ℕ) (e : Fin (K-1)) : Fin (M+K-1) := ⟨M+e.val,by omega⟩

def separatingEdge (M K : ℕ) (hM : 0 < M) (hK : 0 < K) : Fin (M+K-1) :=
  ⟨M-1,by omega⟩

theorem spinSplit_bond_left (M K : ℕ) (e : Fin (M-1)) (g : ℝ) :
    spinSplitAlg M K (bond g (leftBlockEdge M K e)) =
      bond g e ⊗ₖ (1 : RegisterMatrix K) := by
  have hl : edgeLeft (leftBlockEdge M K e) = (edgeLeft e).castAdd K := by apply Fin.ext; rfl
  have hr : edgeRight (leftBlockEdge M K e) = (edgeRight e).castAdd K := by apply Fin.ext; rfl
  simp only [bond,map_smul,spinSplit_complex_smul,map_mul,hl,hr,spinSplit_slot_left]
  rw [← Matrix.mul_kronecker_mul,mul_one]
  simp only [Matrix.smul_kronecker]

theorem spinSplit_bond_right (M K : ℕ) (e : Fin (K-1)) (g : ℝ) :
    spinSplitAlg M K (bond g (rightBlockEdge M K e)) =
      (1 : RegisterMatrix M) ⊗ₖ bond g e := by
  have hl : edgeLeft (rightBlockEdge M K e) = (edgeLeft e).natAdd M := by apply Fin.ext; rfl
  have hr : edgeRight (rightBlockEdge M K e) = (edgeRight e).natAdd M := by
    apply Fin.ext; simp only [edgeRight,rightBlockEdge,Fin.val_natAdd]; omega
  simp only [bond,map_smul,spinSplit_complex_smul,map_mul,hl,hr,spinSplit_slot_right]
  rw [← Matrix.mul_kronecker_mul,one_mul]
  simp only [Matrix.kronecker_smul]

theorem spinSplit_norm (M K : ℕ) (A : RegisterMatrix (M+K)) :
    ‖spinSplitAlg M K A‖ = ‖A‖ :=
  l2_norm_relabelGate (spinSplit M K) A

#print axioms spinSplit
#print axioms spinSplitAlg
#print axioms spinSplit_productMatrix
#print axioms spinSplit_complex_smul
#print axioms spinSplit_slot_left
#print axioms spinSplit_slot_right
#print axioms leftBlockEdge
#print axioms rightBlockEdge
#print axioms separatingEdge
#print axioms spinSplit_bond_left
#print axioms spinSplit_bond_right
#print axioms spinSplit_norm
end TrotterNonquadraticResearch
