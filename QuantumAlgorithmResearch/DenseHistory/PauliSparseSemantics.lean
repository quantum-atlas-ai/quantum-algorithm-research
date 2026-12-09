import QuantumAlgorithmResearch.DenseHistory.PauliDyadicWeights
import QuantumAlgorithmResearch.DenseHistory.FinitePauliCentral
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-! Exact sparse Pauli columns on the original data register. The semantic
decoder is the one used by the actual cached dyadic entries. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics

open Matrix hiding single

open FilteredEvolution.PauliChain
open scoped Classical BigOperators

/-- The original single-site Pauli is the real wire gate, including its
full off-diagonal columns and every untouched spectator coordinate. -/
theorem single_wire (n : ℕ) (p : Pauli1) (j : Fin n) :
    single n p j.val=wireGate n j (P1 p) := by
  ext x y
  rw [wireGate_apply]
  simp only [single,pauliWordOp_eq,productMatrix]
  by_cases ho : ∀ k : Fin n, k≠j → x k=y k
  · rw [if_pos ho]
    rw [Finset.prod_eq_single j]
    · simp [singleWord]
    · intro k _ hkj
      have hval : k.val≠j.val := fun h => hkj (Fin.ext h)
      simp [singleWord,hval,P1_one,ho k hkj]
    · simp
  · rw [if_neg ho]
    push Not at ho
    obtain ⟨k,hkj,hxy⟩ := ho
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    have hval : k.val≠j.val := fun h => hkj (Fin.ext h)
    simp [singleWord,hval,P1_one,hxy]

theorem single_basis (n : ℕ) (p : Pauli1) (j : Fin n) (x : Reg n) :
    ApplyGate (single n p j.val) (Qatlib.Foundations.PureStateMath.Ket x)=
      FinitePauliCentral.pauliPhase p (x j) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x j (FinitePauliCentral.pauliBit p (x j))) := by
  rw [single_wire,applyGate_wireGate_ket]
  cases p <;> cases x j <;>
    simp [P1,FinitePauliCentral.pauliPhase,FinitePauliCentral.pauliBit]

/-- This equality concerns the actual original open-chain bond. The two
natural positions are distinct, even if one lies outside the register. -/
theorem bond_single_product (n j : ℕ) :
    bond n j=single n .Z (j+1)*single n .Z j := by
  simp only [bond,single,pauliWordOp_eq,productMatrix_mul]
  congr 1
  funext k
  have hj : j≠j+1 := by omega
  by_cases h0 : k.val=j <;> by_cases h1 : k.val=j+1
  · exact False.elim (hj (h0.symm.trans h1))
  · simp [bondWord,singleWord,h0,P1_one]
  · simp [bondWord,singleWord,h1,P1_one]
  · simp [bondWord,singleWord,h0,h1,P1_one]

def left {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val,by have hj := j.isLt; omega⟩

def right {n : ℕ} (j : Fin (n-1)) : Fin n := ⟨j.val+1,by have hj := j.isLt; omega⟩

noncomputable def phase {n : ℕ} : PauliDyadicWeights.TermTag n → Reg n → ℂ
  | .inl _, _ => 1
  | .inr j, x => FinitePauliCentral.pauliPhase .Z (x (left j))*
      FinitePauliCentral.pauliPhase .Z (x (right j))

def output {n : ℕ} : PauliDyadicWeights.TermTag n → Reg n → Reg n
  | .inl j, x => Function.update x j (!(x j))
  | .inr _, x => x

/-- A concrete cached sparse tag has the exact column of its real Pauli
word, without an assumed expectation or Pauli-action certificate. -/
theorem word_basis {n : ℕ} (tag : PauliDyadicWeights.TermTag n) (x : Reg n) :
    ApplyGate (pauliWordOp n (PauliDyadicWeights.word tag)) (Qatlib.Foundations.PureStateMath.Ket x)=
      phase tag x • Qatlib.Foundations.PureStateMath.Ket (output tag x) := by
  cases tag with
  | inl j =>
    change ApplyGate (single n .X j.val) (Qatlib.Foundations.PureStateMath.Ket x)=_
    rw [single_basis]
    simp [phase,output,FinitePauliCentral.pauliPhase,FinitePauliCentral.pauliBit]
  | inr j =>
    change ApplyGate (bond n j.val) (Qatlib.Foundations.PureStateMath.Ket x)=_
    rw [bond_single_product,applyGate_mul]
    have hl := single_basis n .Z (left j) x
    have hr := single_basis n .Z (right j) x
    simp only [FinitePauliCentral.pauliBit,Function.update_eq_self] at hl hr
    change ApplyGate (single n .Z (right j).val)
      (ApplyGate (single n .Z (left j).val) (Qatlib.Foundations.PureStateMath.Ket x))=_
    rw [hl,reflectionApplyGate_smul,hr,smul_smul]
    rfl

end QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics
