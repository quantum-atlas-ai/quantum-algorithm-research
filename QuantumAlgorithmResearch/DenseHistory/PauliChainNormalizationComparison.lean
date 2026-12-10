import QuantumAlgorithmResearch.DenseHistory.PauliChainLocality
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Two concrete diagonal-matrix-element witnesses for the actual open Pauli
chain. The field witness is a computational sign label in the actual
Hadamard product basis. The bond witness is a recursively chosen Z label.
No state-expectation, eigenstate or successful-encoding laws are inputs.

All normalizations and cuts below are the existing public objects, on the
original n-qubit register. The representation condition R <= n is explicit.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.DenseHistory.PauliChainNormalizationComparison

open Matrix hiding single

open FilteredEvolution.PauliChain
open scoped Classical BigOperators Matrix.Norms.L2Operator

def fieldAbsMass (R : ℕ) (h : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range R, |h j|

def bondAbsMass (R : ℕ) (J : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (R-1), |J j|

def bitSign (b : Bool) : ℂ := if b then -1 else 1

def fieldWitness (n : ℕ) (h : ℕ → ℝ) : Reg n := fun k => decide (h k.val < 0)

/-- A signed open path has no cycle constraint. Zero bonds choose no flip. -/
def zPattern (J : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | j+1 => zPattern J j ^^ decide (J j < 0)

def bondWitness (n : ℕ) (J : ℕ → ℝ) : Reg n := fun k => zPattern J k.val

private theorem coefficient_bitSign (c : ℝ) :
    (c:ℂ)*bitSign (decide (c<0)) = ((abs c:ℝ):ℂ) := by
  by_cases hc : c<0
  · simp [bitSign,hc,abs_of_neg hc]
  · simp [bitSign,hc,abs_of_nonneg (le_of_not_gt hc)]

private theorem bitSign_xor (b c : Bool) : bitSign b*bitSign (b ^^ c)=bitSign c := by
  cases b <;> cases c <;> norm_num [bitSign]

private theorem p1_z_diagonal (b : Bool) : P1 .Z b b=bitSign b := by
  cases b <;> rfl

private theorem matrix_entry_norm_le {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (i j : I) : ‖M i j‖≤‖M‖ := by
  have hk : ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket j)‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket j)
  have hn := l2_norm_mulVec_fromVec_le M (Qatlib.Foundations.PureStateMath.Ket j)
  rw [hk,mul_one] at hn
  have hi := PiLp.norm_apply_le (toEuclidean_fromVec (M*ᵥQatlib.Foundations.PureStateMath.Ket j)) i
  have he : (M*ᵥQatlib.Foundations.PureStateMath.Ket j) i=M i j := by simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,mul_ite]
  change ‖(M*ᵥQatlib.Foundations.PureStateMath.Ket j) i‖≤‖toEuclidean_fromVec (M*ᵥQatlib.Foundations.PureStateMath.Ket j)‖ at hi
  rw [he] at hi
  exact hi.trans hn

private theorem single_diagonal (n : ℕ) (a : Pauli1) (j : ℕ)
    (hj : j<n) (x : Reg n) :
    single n a j x x=P1 a (x ⟨j,hj⟩) (x ⟨j,hj⟩) := by
  rw [single,pauliWordOp_eq]
  change (∏ k : Fin n, P1 (singleWord n a j k) (x k) (x k)) = _
  rw [Finset.prod_eq_single (⟨j,hj⟩ : Fin n)]
  · simp [singleWord]
  · intro k _ hk
    have hkj : k.val≠j := by
      intro he
      apply hk
      exact Fin.ext he
    simp [singleWord,hkj,P1]
  · simp

private def pairWord (n : ℕ) (a : Pauli1) (j : ℕ) : PauliWord n :=
  fun k => if k.val=j ∨ k.val=j+1 then a else .I

private def pairMatrix (n : ℕ) (a : Pauli1) (j : ℕ) : Spin n :=
  pauliWordOp n (pairWord n a j)

private theorem pair_diagonal (n : ℕ) (a : Pauli1) (j : ℕ)
    (hj : j+1<n) (x : Reg n) :
    pairMatrix n a j x x=
      P1 a (x ⟨j,by omega⟩) (x ⟨j,by omega⟩)*P1 a (x ⟨j+1,hj⟩) (x ⟨j+1,hj⟩) := by
  let u : Fin n := ⟨j,by omega⟩
  let v : Fin n := ⟨j+1,hj⟩
  have huv : u≠v := by intro he; have hv := congrArg Fin.val he; dsimp [u,v] at hv; omega
  have hprod := prod_mod_two u v huv
    (fun k => P1 (pairWord n a j k) (x k) (x k)) (fun _ => (1:ℂ))
    (P1 a (x u) (x u)*P1 a (x v) (x v))
    (by simp [pairWord,u,v]) (by
      intro k hk
      have hku : k.val≠j := by intro he; apply hk.1; exact Fin.ext he
      have hkv : k.val≠j+1 := by intro he; apply hk.2; exact Fin.ext he
      simp [pairWord,hku,hkv,P1])
  simpa only [pairMatrix,pauliWordOp_eq,productMatrix,Finset.prod_const_one,mul_one,u,v]
    using hprod

private theorem hadamard_word (n : ℕ) (w : PauliWord n) :
    HadamardN n * pauliWordOp n w * (HadamardN n)ᴴ =
      productMatrix (fun k => Hadamard*P1 (w k)*Hadamardᴴ) := by
  rw [pauliWordOp_eq]
  change productMatrix (fun _ : Fin n => Hadamard) * productMatrix (fun k => P1 (w k)) *
    (productMatrix (fun _ : Fin n => Hadamard))ᴴ = _
  rw [productMatrix_adjoint,productMatrix_mul,productMatrix_mul]

private theorem hadamard_single_x (n j : ℕ) :
    HadamardN n * single n .X j * (HadamardN n)ᴴ = single n .Z j := by
  change HadamardN n * pauliWordOp n (singleWord n .X j) * (HadamardN n)ᴴ =
    pauliWordOp n (singleWord n .Z j)
  rw [hadamard_word,pauliWordOp_eq]
  congr 1
  funext k
  by_cases hk : k.val=j <;>
    simp [singleWord,hk,hadamard_conj_P1,conjHWord,conjHPhase]

private theorem hadamard_bond_z (n j : ℕ) :
    HadamardN n * bond n j * (HadamardN n)ᴴ = pairMatrix n .X j := by
  change HadamardN n * pauliWordOp n (bondWord n j) * (HadamardN n)ᴴ =
    pauliWordOp n (pairWord n .X j)
  rw [hadamard_word,pauliWordOp_eq]
  congr 1
  funext k
  by_cases hk : k.val=j ∨ k.val=j+1 <;>
    simp [bondWord,pairWord,hk,hadamard_conj_P1,conjHWord,conjHPhase]

/-- This is the exact matrix of the original cut in the actual product H basis. -/
private theorem hadamard_cut (n R : ℕ) (h J : ℕ → ℝ) :
    HadamardN n * cut n R h J * (HadamardN n)ᴴ =
      (∑ j ∈ Finset.range R, h j • single n .Z j)+
        ∑ j ∈ Finset.range (R-1), J j • pairMatrix n .X j := by
  simp only [cut,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,hadamard_single_x,hadamard_bond_z]

/-- The concrete X-basis product witness has exactly the field absolute mass. -/
theorem field_witness_entry (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) :
    (HadamardN n * cut n R h J * (HadamardN n)ᴴ)
      (fieldWitness n h) (fieldWitness n h)=(fieldAbsMass R h:ℂ) := by
  rw [hadamard_cut]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Complex.real_smul]
  have hf : (∑ j ∈ Finset.range R,
      (h j:ℂ)*single n .Z j (fieldWitness n h) (fieldWitness n h))=(fieldAbsMass R h:ℂ) := by
    simp only [fieldAbsMass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j<n := lt_of_lt_of_le (Finset.mem_range.mp hj) hRn
    rw [single_diagonal n .Z j hjn,p1_z_diagonal]
    exact coefficient_bitSign (h j)
  have hb : (∑ j ∈ Finset.range (R-1),
      (J j:ℂ)*pairMatrix n .X j (fieldWitness n h) (fieldWitness n h))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j+1<n := by have hjR := Finset.mem_range.mp hj; omega
    rw [pair_diagonal n .X j hjn]
    simp [P1]
  rw [hf,hb,add_zero]

/-- The explicit Z-path witness has exactly the bond absolute mass. -/
theorem bond_witness_entry (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) :
    cut n R h J (bondWitness n J) (bondWitness n J)=(bondAbsMass R J:ℂ) := by
  simp only [cut,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Complex.real_smul]
  have hf : (∑ j ∈ Finset.range R,
      (h j:ℂ)*single n .X j (bondWitness n J) (bondWitness n J))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j<n := lt_of_lt_of_le (Finset.mem_range.mp hj) hRn
    rw [single_diagonal n .X j hjn]
    simp [P1]
  have hb : (∑ j ∈ Finset.range (R-1),
      (J j:ℂ)*bond n j (bondWitness n J) (bondWitness n J))=(bondAbsMass R J:ℂ) := by
    simp only [bondAbsMass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j+1<n := by have hjR := Finset.mem_range.mp hj; omega
    change (J j:ℂ)*pairMatrix n .Z j (bondWitness n J) (bondWitness n J)=_
    rw [pair_diagonal n .Z j hjn,p1_z_diagonal,p1_z_diagonal]
    change (J j:ℂ)*(bitSign (zPattern J j)*bitSign (zPattern J (j+1)))=((abs (J j):ℝ):ℂ)
    rw [zPattern,bitSign_xor]
    exact coefficient_bitSign (J j)
  rw [hf,hb,zero_add]

theorem fieldAbsMass_le_norm (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) :
    fieldAbsMass R h≤‖cut n R h J‖ := by
  have he := matrix_entry_norm_le
    (HadamardN n * cut n R h J * (HadamardN n)ᴴ) (fieldWitness n h) (fieldWitness n h)
  rw [field_witness_entry n R h J hRn,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at he
  have hU := l2_norm_unitary_le_one (hadamardN_unitary n)
  have hUa : ‖(HadamardN n)ᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
  exact he.trans (l2_norm_sandwich_le _ _ _ hU hUa)

theorem bondAbsMass_le_norm (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) :
    bondAbsMass R J≤‖cut n R h J‖ := by
  have he := matrix_entry_norm_le (cut n R h J) (bondWitness n J) (bondWitness n J)
  rw [bond_witness_entry n R h J hRn,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at he
  exact he

/-- The actual retained coefficient mass is within factor two of this same
cut's L2 operator norm. It is not a bound for arbitrary Pauli families. -/
theorem normalization_le_twice_norm (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) :
    normalization R h J≤2*‖cut n R h J‖ := by
  have hf := fieldAbsMass_le_norm n R h J hRn
  have hb := bondAbsMass_le_norm n R h J hRn
  change fieldAbsMass R h+bondAbsMass R J≤_
  linarith

/-- Relates the constructed coefficient normalization to any valid original
scale for the same cut; no norm computation or free rescaling is supplied. -/
theorem normalization_le_twice_original_scale (n R : ℕ) (h J : ℕ → ℝ)
    (hRn : R≤n) (α : ℝ) (hα : ‖cut n R h J‖≤α) : normalization R h J≤2*α :=
  (normalization_le_twice_norm n R h J hRn).trans (by linarith)

end QuantumAlgorithmResearch.DenseHistory.PauliChainNormalizationComparison
