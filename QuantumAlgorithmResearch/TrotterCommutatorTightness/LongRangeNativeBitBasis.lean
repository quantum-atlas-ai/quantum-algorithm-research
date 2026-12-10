import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeVisit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-! The actual big-endian integer basis used by the addressed compiler.
Wire zero is the most significant bit, including the helper-first lift. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

def nativeBitReverseEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun x := fun w => x w.rev
  invFun x := fun w => x w.rev
  left_inv x := by funext w; simp
  right_inv x := by funext w; simp

/-- Mathlib's radix equivalence is little-endian. Reversing wire indices
before it makes this exact map agree with Python's `basis_bit`. -/
def nativeBigEndianEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2^n) :=
  (nativeBitReverseEquiv n).trans finFunctionFinEquiv

theorem nativeBigEndianEquiv_apply_val {n : ℕ} (x : Fin n → Fin 2) :
    (nativeBigEndianEquiv n x).val=∑ w : Fin n, (x w.rev).val*2^w.val := rfl

theorem nativeBigEndianEquiv_symm_val {n : ℕ} (i : Fin (2^n)) (w : Fin n) :
    (((nativeBigEndianEquiv n).symm i) w).val=(i.val/2^(n-1-w.val))%2 := by
  change (i.val/2^w.rev.val)%2=(i.val/2^(n-1-w.val))%2
  have hh : w.rev.val=n-1-w.val := by
    change n-(w.val+1)=n-1-w.val
    omega
  rw [hh]

/-- This is the literal unsigned bit expression used by the Python compiler. -/
def nativeBasisBit {n : ℕ} (i : Fin (2^n)) (w : Fin n) : ℕ :=
  (i.val >>> (n-1-w.val)) &&& 1

theorem nativeBasisBit_eq_div {n : ℕ} (i : Fin (2^n)) (w : Fin n) :
    nativeBasisBit i w=(i.val/2^(n-1-w.val))%2 := by
  simp only [nativeBasisBit,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]

theorem nativeBigEndianEquiv_symm_basisBit {n : ℕ} (i : Fin (2^n)) (w : Fin n) :
    (((nativeBigEndianEquiv n).symm i) w).val=nativeBasisBit i w := by
  rw [nativeBigEndianEquiv_symm_val,nativeBasisBit_eq_div]

theorem nativeBigEndianEquiv_basisBit {n : ℕ} (x : Fin n → Fin 2) (w : Fin n) :
    nativeBasisBit (nativeBigEndianEquiv n x) w=(x w).val := by
  rw [← nativeBigEndianEquiv_symm_basisBit]
  simp only [Equiv.symm_apply_apply]

/-- The head contributes the highest binary place; the tail contributes
exactly its own big-endian code. This fixes helper/data ordering. -/
theorem nativeBigEndianEquiv_cons {n : ℕ} (h : Fin 2) (x : Fin n → Fin 2) :
    (nativeBigEndianEquiv (n+1) (Fin.cons h x)).val=
      2^n*h.val+(nativeBigEndianEquiv n x).val := by
  rw [nativeBigEndianEquiv_apply_val,Fin.sum_univ_castSucc,nativeBigEndianEquiv_apply_val]
  simp only [Fin.rev_castSucc,Fin.cons_succ,Fin.rev_last,Fin.cons_zero,
    Fin.val_castSucc,Fin.val_last]
  ac_rfl

theorem nativeBigEndianEquiv_helper_zero {n : ℕ} (x : Fin n → Fin 2) :
    (nativeBigEndianEquiv (n+1) (helperFirstEquiv n (Sum.inl x))).val=
      (nativeBigEndianEquiv n x).val := by
  change (nativeBigEndianEquiv (n+1) (Fin.cons 0 x)).val=_
  rw [nativeBigEndianEquiv_cons]
  simp

theorem nativeBigEndianEquiv_helper_one {n : ℕ} (x : Fin n → Fin 2) :
    (nativeBigEndianEquiv (n+1) (helperFirstEquiv n (Sum.inr x))).val=
      2^n+(nativeBigEndianEquiv n x).val := by
  change (nativeBigEndianEquiv (n+1) (Fin.cons 1 x)).val=_
  rw [nativeBigEndianEquiv_cons]
  simp

theorem nativeBigEndianEquiv_onsite (x : Fin 2) :
    nativeBigEndianEquiv 1 (onsiteConfigEquiv x)=x := by
  apply Fin.ext
  have hh := nativeBigEndianEquiv_apply_val (fun _ : Fin 1 => x)
  simpa only [Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one] using! hh

theorem nativeBigEndianEquiv_pair_val (a b : Fin 2) :
    (nativeBigEndianEquiv 2 (pairConfigEquiv (a,b))).val=2*a.val+b.val := by
  rw [nativeBigEndianEquiv_apply_val]
  have h0 : pairConfigEquiv (a,b) 0 = a := rfl
  have h1 : pairConfigEquiv (a,b) 1 = b := rfl
  simp [Fin.sum_univ_succ,h0,h1,Nat.mul_comm] <;> omega

theorem nativeBigEndianEquiv_pair (a b : Fin 2) :
    nativeBigEndianEquiv 2 (pairConfigEquiv (a,b))=(finProdFinEquiv (a,b) : Fin 4) := by
  apply Fin.ext
  rw [nativeBigEndianEquiv_pair_val]
  change 2*a.val+b.val=b.val+2*a.val
  omega

theorem nativeBigEndianEquiv_two_table :
    (List.finRange 4).map (fun i => List.ofFn ((nativeBigEndianEquiv 2).symm i))=
      [[0,0],[0,1],[1,0],[1,1]] := by decide

theorem nativeBigEndianEquiv_three_table :
    (List.finRange 8).map (fun i => List.ofFn ((nativeBigEndianEquiv 3).symm i))=
      [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]] := by decide

theorem nativeBigEndianEquiv_zero :
    (nativeBigEndianEquiv 0 (fun i => Fin.elim0 i)).val=0 := rfl

#print axioms nativeBitReverseEquiv
#print axioms nativeBigEndianEquiv
#print axioms nativeBigEndianEquiv_apply_val
#print axioms nativeBigEndianEquiv_symm_val
#print axioms nativeBasisBit
#print axioms nativeBasisBit_eq_div
#print axioms nativeBigEndianEquiv_symm_basisBit
#print axioms nativeBigEndianEquiv_basisBit
#print axioms nativeBigEndianEquiv_cons
#print axioms nativeBigEndianEquiv_helper_zero
#print axioms nativeBigEndianEquiv_helper_one
#print axioms nativeBigEndianEquiv_onsite
#print axioms nativeBigEndianEquiv_pair_val
#print axioms nativeBigEndianEquiv_pair
#print axioms nativeBigEndianEquiv_two_table
#print axioms nativeBigEndianEquiv_three_table
#print axioms nativeBigEndianEquiv_zero
end TrotterLongRangeResearch
