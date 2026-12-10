import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSpinWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticCutStability
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticBlockSources
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge

/-! The actual one-bond-cut source dictionary is the tensor sum of the two
physical coupled-chain dictionaries under the spin-register split. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

theorem spinSplit_cut_source (M K : ℕ) (hM : 0 < M) (hK : 0 < K)
    (ε g : ℝ) (l : SourceLabel (M+K)) :
    spinSplitAlg M K (cutSourceMatrix (separatingEdge M K hM hK) ε g l) =
      tensorPairLift (leftBlockSource M K ε g l,rightBlockSource M K ε g l) := by
  cases l with
  | inl jb =>
    obtain ⟨j,b⟩ := jb
    have hs : sourceMatrix (M+K) ε g (Sum.inl (j,b)) =
        slot j (if b then localB ε g else localA ε g) := by
      cases b <;> simp [sourceMatrix,labelJoint]
    rw [cutSourceMatrix,if_neg (by intro h; cases h),hs]
    by_cases hj : j.val < M
    · let i : Fin M := ⟨j.val,hj⟩
      have he : j=i.castAdd K := by apply Fin.ext; rfl
      have hn : ¬ M ≤ j.val := by omega
      simp only [leftBlockSource,rightBlockSource,dif_pos hj,dif_neg hn,tensorPairLift,
        Matrix.kronecker_zero,add_zero]
      exact (congrArg (fun j => spinSplitAlg M K
        (slot j (if b then localB ε g else localA ε g))) he).trans
          (spinSplit_slot_left M K i _)
    · have hj' : M ≤ j.val := by omega
      let i : Fin K := ⟨j.val-M,by have := j.isLt; omega⟩
      have he : j=i.natAdd M := by apply Fin.ext; dsimp [i]; omega
      simp only [leftBlockSource,rightBlockSource,dif_neg hj,dif_pos hj',tensorPairLift,
        Matrix.zero_kronecker,zero_add]
      exact (congrArg (fun j => spinSplitAlg M K
        (slot j (if b then localB ε g else localA ε g))) he).trans
          (spinSplit_slot_right M K i _)
  | inr e =>
    by_cases hl : e.val+1 < M
    · have hr : ¬ M ≤ e.val := by omega
      have hn : e ≠ separatingEdge M K hM hK := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [separatingEdge] at hv
        omega
      let i : Fin (M-1) := ⟨e.val,by omega⟩
      have he : e=leftBlockEdge M K i := by apply Fin.ext; rfl
      rw [cutSourceMatrix,if_neg (by simpa only [Sum.inr.injEq] using hn),sourceMatrix_bond]
      simp only [leftBlockSource,rightBlockSource,dif_pos hl,dif_neg hr,tensorPairLift,
        Matrix.kronecker_zero,add_zero]
      exact (congrArg (fun e => spinSplitAlg M K (bond g e)) he).trans
        (spinSplit_bond_left M K i g)
    · by_cases hr : M ≤ e.val
      · have hn : e ≠ separatingEdge M K hM hK := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [separatingEdge] at hv
          omega
        let i : Fin (K-1) := ⟨e.val-M,by have := e.isLt; omega⟩
        have he : e=rightBlockEdge M K i := by
          apply Fin.ext
          dsimp [rightBlockEdge,i]
          omega
        rw [cutSourceMatrix,if_neg (by simpa only [Sum.inr.injEq] using hn),sourceMatrix_bond]
        simp only [leftBlockSource,rightBlockSource,dif_neg hl,dif_pos hr,tensorPairLift,
          Matrix.zero_kronecker,zero_add]
        exact (congrArg (fun e => spinSplitAlg M K (bond g e)) he).trans
          (spinSplit_bond_right M K i g)
      · have he : e=separatingEdge M K hM hK := by
          apply Fin.ext
          dsimp [separatingEdge]
          omega
        rw [cutSourceMatrix,if_pos (congrArg Sum.inr he),map_zero]
        simp only [leftBlockSource,rightBlockSource,dif_neg hl,dif_neg hr,tensorPairLift,
          Matrix.zero_kronecker,Matrix.kronecker_zero,add_zero]

/-- The full cut dictionary retains its positions and becomes a paired
source list. This is an exact list identity before Suzuki recursion. -/
theorem spinSplit_cut_input (M K : ℕ) (hM : 0 < M) (hK : 0 < K) (ε g : ℝ) :
    (cutInput (M+K) (separatingEdge M K hM hK) ε g).map (spinSplitAlg M K) =
      (blockSourcePairs M K ε g).map tensorPairLift := by
  simp only [cutInput,blockSourcePairs,List.map_map,Function.comp_def,spinSplit_cut_source]

def originalRelativeExecution (N k r : ℕ) (ε g t : ℝ) : RegisterMatrix N :=
  NormedSpace.exp ((-t) • hamiltonian N ε g)*
    (recursiveSuzukiWord (input N ε g) k t r).prod

/-- Removing exactly the separating bond gives two genuine coupled-chain
relative executions, not a product-state approximation. -/
theorem cut_relative_tensor (M K : ℕ) (hM : 0 < M) (hK : 0 < K)
    (k r : ℕ) (ε g t : ℝ) :
    spinSplitAlg M K
      (NormedSpace.exp ((-t) • cutHamiltonian (M+K) (separatingEdge M K hM hK) ε g)*
        (recursiveSuzukiWord (cutInput (M+K) (separatingEdge M K hM hK) ε g) k t r).prod) =
      originalRelativeExecution M k r ε g t ⊗ₖ originalRelativeExecution K k r ε g t := by
  change spinSplitAlg M K
    (NormedSpace.exp ((-t) • (cutInput (M+K) (separatingEdge M K hM hK) ε g).sum)*
      (recursiveSuzukiWord (cutInput (M+K) (separatingEdge M K hM hK) ε g) k t r).prod) = _
  rw [spinSplit_relative_execution,spinSplit_cut_input,tensor_pair_relative_execution,
    leftBlock_sum,rightBlock_sum,leftBlock_execution,rightBlock_execution]
  rfl

private theorem relative_execution_norm_le_actual (N k r : ℕ) (ε g t : ℝ) :
    ‖originalRelativeExecution N k r ε g t-1‖ ≤
      ‖(recursiveSuzukiWord (input N ε g) k t r).prod-
        NormedSpace.exp (t • hamiltonian N ε g)‖ := by
  letI : NormedAlgebra ℚ (RegisterMatrix N) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hi : NormedSpace.exp ((-t) • hamiltonian N ε g)*
      NormedSpace.exp (t • hamiltonian N ε g)=1 := by
    rw [neg_smul,← NormedSpace.exp_add_of_commute
      ((Commute.refl (t • hamiltonian N ε g)).neg_left),neg_add_cancel,NormedSpace.exp_zero]
  have he : originalRelativeExecution N k r ε g t-1 =
      NormedSpace.exp ((-t) • hamiltonian N ε g)*
        ((recursiveSuzukiWord (input N ε g) k t r).prod-
          NormedSpace.exp (t • hamiltonian N ε g)) := by
    rw [mul_sub,hi]
    rfl
  rw [he]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one
      (general_trotter_exp_unitary _ (-t) (hamiltonian_antiHermitian N ε g)))
      (norm_nonneg _)).trans_eq (one_mul _))

theorem originalRelativeExecution_unitary (N k r : ℕ) (ε g t : ℝ) (hr : 0 < r) :
    originalRelativeExecution N k r ε g t ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem
    (general_trotter_exp_unitary _ (-t) (hamiltonian_antiHermitian N ε g))
    (original_execution N k r ε g t hr).1

/-- A reference on the left block may be chosen independently. Its tensor
distance transfers to the actual full-chain error, with only the left
reference error and one actual cut loss. -/
theorem cut_tensor_reference_bound (M K : ℕ) (hM : 0 < M) (hK : 0 < K)
    (k r : ℕ) (ε g t : ℝ) (hr : 0 < r) (Q : RegisterMatrix M) :
    ‖Q ⊗ₖ originalRelativeExecution K k r ε g t-1‖ ≤
      ‖Q-originalRelativeExecution M k r ε g t‖ +
        ‖(recursiveSuzukiWord (input (M+K) ε g) k t r).prod-
          NormedSpace.exp (t • hamiltonian (M+K) ε g)‖ +
        (rho k+1)*|t| *|g| := by
  let E := originalRelativeExecution (M+K) k r ε g t
  let C := NormedSpace.exp ((-t) • cutHamiltonian (M+K) (separatingEdge M K hM hK) ε g)*
    (recursiveSuzukiWord (cutInput (M+K) (separatingEdge M K hM hK) ε g) k t r).prod
  let L := originalRelativeExecution M k r ε g t
  let V := originalRelativeExecution K k r ε g t
  have hC : spinSplitAlg M K C=L ⊗ₖ V := cut_relative_tensor M K hM hK k r ε g t
  have hCN : ‖L ⊗ₖ V-1‖=‖C-1‖ := by
    have h := spinSplit_norm M K (C-1)
    simpa only [map_sub,map_one,hC] using h
  have hV : ‖V‖ ≤ 1 := l2_norm_unitary_le_one (originalRelativeExecution_unitary K k r ε g t hr)
  have hreplace : ‖Q ⊗ₖ V-L ⊗ₖ V‖ ≤ ‖Q-L‖ := by
    rw [kronecker_sub_left,l2_norm_kronecker]
    exact (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans_eq (mul_one _)
  have htriangle : ‖Q ⊗ₖ V-1‖ ≤ ‖Q ⊗ₖ V-L ⊗ₖ V‖+‖L ⊗ₖ V-1‖ := by
    calc
      _ = ‖(Q ⊗ₖ V-L ⊗ₖ V)+(L ⊗ₖ V-1)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hcut := originalWord_cut_relative_stability (M+K) k r
    (separatingEdge M K hM hK) ε g t hr
  have hCtriangle : ‖C-1‖ ≤ ‖E-C‖+‖E-1‖ := by
    have h := norm_sub_le (C-E) (1-E)
    have he : (C-E)-(1-E)=C-1 := by abel
    rw [he,norm_sub_rev (C : RegisterMatrix (M+K)) E,
      norm_sub_rev (1 : RegisterMatrix (M+K)) E] at h
    exact h
  have hactual := relative_execution_norm_le_actual (M+K) k r ε g t
  change ‖Q ⊗ₖ V-1‖ ≤ _
  rw [hCN] at htriangle
  have hcut' : ‖E-C‖ ≤ (rho k+1)*|t| *|g| := hcut
  change ‖E-1‖ ≤ _ at hactual
  linarith

#print axioms spinSplit_cut_source
#print axioms spinSplit_cut_input
#print axioms originalRelativeExecution
#print axioms cut_relative_tensor
#print axioms originalRelativeExecution_unitary
#print axioms cut_tensor_reference_bound
end TrotterNonquadraticResearch
