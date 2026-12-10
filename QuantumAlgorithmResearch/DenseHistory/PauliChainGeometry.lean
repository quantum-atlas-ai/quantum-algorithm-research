import QuantumAlgorithmResearch.DenseHistory.LocalityComparison
import Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-! Actual full-register Pauli geometry for arbitrary finite open chains.
The retained field/bond labels have their original coefficients; the observable
is a zero-coefficient extra term. No static commuting relations are assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open Matrix

open scoped BigOperators Matrix.Norms.L2Operator Classical

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain

abbrev Spin (n : ℕ) := Matrix (Reg n) (Reg n) ℂ
abbrev Label (R : ℕ) := Option (Fin R ⊕ Fin (R-1))

def singleWord (n : ℕ) (a : Pauli1) (j : ℕ) : PauliWord n :=
  fun k => if k.val = j then a else .I

def bondWord (n j : ℕ) : PauliWord n :=
  fun k => if k.val = j ∨ k.val = j+1 then .Z else .I

def single (n : ℕ) (a : Pauli1) (j : ℕ) : Spin n := pauliWordOp n (singleWord n a j)
def bond (n j : ℕ) : Spin n := pauliWordOp n (bondWord n j)

theorem single_hermitian (n : ℕ) (a : Pauli1) (j : ℕ) : (single n a j).IsHermitian :=
  pauliWordOp_herm n _

theorem bond_hermitian (n j : ℕ) : (bond n j).IsHermitian := pauliWordOp_herm n _

theorem single_norm (n : ℕ) (a : Pauli1) (j : ℕ) : ‖single n a j‖ = 1 :=
  CStarRing.norm_of_mem_unitary (pauliWordOp_unitary n _)

theorem bond_norm (n j : ℕ) : ‖bond n j‖ = 1 :=
  CStarRing.norm_of_mem_unitary (pauliWordOp_unitary n _)

private theorem words_commute (n : ℕ) (u v : PauliWord n)
    (h : ∀ k, Commute (P1 (u k)) (P1 (v k))) :
    Commute (pauliWordOp n u) (pauliWordOp n v) := by
  change _ * _ = _ * _
  simp only [pauliWordOp_eq, productMatrix_mul]
  congr 1
  funext k
  exact (h k).eq

theorem single_same_commutes (n : ℕ) (a : Pauli1) (i j : ℕ) :
    Commute (single n a i) (single n a j) := by
  apply words_commute
  intro k
  dsimp only [singleWord]
  split_ifs <;> simp [P1_one, Commute.refl]

theorem single_commutes (n : ℕ) (a b : Pauli1) (i j : ℕ) (hij : i ≠ j) :
    Commute (single n a i) (single n b j) := by
  apply words_commute
  intro k
  dsimp only [singleWord]
  split_ifs with hi hj hj
  · exact False.elim (hij (hi.symm.trans hj))
  all_goals simp [P1_one]

theorem single_bond_commutes (n : ℕ) (a : Pauli1) (i j : ℕ)
    (hij : i ≠ j) (hij' : i ≠ j+1) : Commute (single n a i) (bond n j) := by
  apply words_commute
  intro k
  dsimp only [singleWord, bondWord]
  split_ifs with hi hj hj
  · rcases hj with hj | hj
    · exact False.elim (hij (hi.symm.trans hj))
    · exact False.elim (hij' (hi.symm.trans hj))
  all_goals simp [P1_one]

theorem bonds_commute (n i j : ℕ) : Commute (bond n i) (bond n j) := by
  apply words_commute
  intro k
  dsimp only [bondWord]
  split_ifs <;> simp [P1_one, Commute.refl]

def term (n R : ℕ) : Label R → Spin n
  | none => single n .Y 0
  | some (.inl j) => single n .X j.val
  | some (.inr j) => bond n j.val

def coefficient (R : ℕ) (h J : ℕ → ℝ) : Label R → ℝ
  | none => 0
  | some (.inl j) => h j.val
  | some (.inr j) => J j.val

def adjacent (R : ℕ) : Label R → Label R → Prop
  | none, none => False
  | none, some (.inl j) => j.val = 0
  | none, some (.inr j) => j.val = 0
  | some (.inl i), none => i.val = 0
  | some (.inr i), none => i.val = 0
  | some (.inl _), some (.inl _) => False
  | some (.inr _), some (.inr _) => False
  | some (.inl i), some (.inr j) => i.val = j.val ∨ i.val = j.val+1
  | some (.inr i), some (.inl j) => j.val = i.val ∨ j.val = i.val+1

def neighbors (R : ℕ) (i : Label R) : Finset (Label R) :=
  Finset.univ.filter (adjacent R i)

theorem term_hermitian (n R : ℕ) (i : Label R) : (term n R i).IsHermitian := by
  rcases i with _ | (i | i)
  · exact single_hermitian _ _ _
  · exact single_hermitian _ _ _
  · exact bond_hermitian _ _

theorem term_norm (n R : ℕ) (i : Label R) : ‖term n R i‖ = 1 := by
  rcases i with _ | (i | i)
  · exact single_norm _ _ _
  · exact single_norm _ _ _
  · exact bond_norm _ _

theorem terms_commute_off (n R : ℕ) (i j : Label R) (hij : j ∉ neighbors R i) :
    Commute (term n R i) (term n R j) := by
  have hn : ¬adjacent R i j := by simpa only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] using hij
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
  · exact Commute.refl _
  · exact single_commutes _ _ _ _ _ (Ne.symm hn)
  · exact single_bond_commutes _ _ _ _ (Ne.symm hn) (by omega)
  · exact (single_commutes _ _ _ _ _ (Ne.symm hn)).symm
  · exact single_same_commutes _ _ _ _
  · exact single_bond_commutes _ _ _ _ (not_or.mp hn).1 (not_or.mp hn).2
  · exact (single_bond_commutes _ _ _ _ (Ne.symm hn) (by omega)).symm
  · exact (single_bond_commutes _ _ _ _ (not_or.mp hn).1 (not_or.mp hn).2).symm
  · exact bonds_commute _ _ _

def family (n R : ℕ) (h J : ℕ → ℝ) : CommutationFamily (Label R) (Reg n) where
  term := term n R
  coefficient := coefficient R h J
  neighbors := neighbors R
  hermitian := term_hermitian n R
  norm_le_one i := (term_norm n R i).le
  commutes_off := terms_commute_off n R

/-- A prefix cut on the original n-site register, without resizing the Hilbert space. -/
def cut (n R : ℕ) (h J : ℕ → ℝ) : Spin n :=
  (∑ j ∈ Finset.range R, h j • single n .X j)+
    ∑ j ∈ Finset.range (R-1), J j • bond n j

def full (n : ℕ) (h J : ℕ → ℝ) : Spin n := cut n n h J

theorem family_hamiltonian (n R : ℕ) (h J : ℕ → ℝ) :
    (family n R h J).hamiltonian = cut n R h J := by
  simp only [CommutationFamily.hamiltonian, family, Fintype.sum_option,
    Fintype.sum_sum_type, coefficient, term, zero_smul, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun j => h j • single n .X j),
    Fin.sum_univ_eq_sum_range (fun j => J j • bond n j)]
  rfl

theorem cut_hermitian (n R : ℕ) (h J : ℕ → ℝ) : (cut n R h J).IsHermitian := by
  rw [← family_hamiltonian]
  exact (family n R h J).hamiltonian_hermitian

theorem full_hermitian (n : ℕ) (h J : ℕ → ℝ) : (full n h J).IsHermitian := cut_hermitian n n h J

/-- Far discarded fields and bonds; the single crossing bond is kept separate. -/
def far (n R : ℕ) (h J : ℕ → ℝ) : Spin n :=
  (∑ j ∈ Finset.Ico R n, h j • single n .X j)+
    ∑ j ∈ Finset.Ico R (n-1), J j • bond n j

theorem remainder_eq (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R < n) :
    full n h J-cut n R h J = J (R-1) • bond n (R-1)+far n R h J := by
  have hf := Finset.sum_range_add_sum_Ico (fun j => h j • single n .X j) hRn.le
  have hb := Finset.sum_range_add_sum_Ico (fun j => J j • bond n j)
    (show R-1 ≤ n-1 by omega)
  have hs := Finset.sum_eq_sum_Ico_succ_bot (show R-1 < n-1 by omega)
    (fun j => J j • bond n j)
  have hsucc : R-1+1 = R := by omega
  rw [hsucc] at hs
  unfold full cut far
  rw [← hf, ← hb, hs]
  abel

theorem term_far_commutes (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (i : Label R) :
    Commute (term n R i) (far n R h J) := by
  unfold far
  apply Commute.add_right
  · apply Commute.sum_right
    intro j hj
    have hjR : R ≤ j := (Finset.mem_Ico.mp hj).1
    apply Commute.smul_right
    rcases i with _ | (i | i)
    · exact single_commutes _ _ _ _ _ (by omega)
    · exact single_same_commutes _ _ _ _
    · exact (single_bond_commutes _ _ _ _ (by omega) (by omega)).symm
  · apply Commute.sum_right
    intro j hj
    have hjR : R ≤ j := (Finset.mem_Ico.mp hj).1
    apply Commute.smul_right
    rcases i with _ | (i | i)
    · exact single_bond_commutes _ _ _ _ (by omega) (by omega)
    · exact single_bond_commutes _ _ _ _ (by omega) (by omega)
    · exact bonds_commute _ _ _

/-- Only the last retained field can fail to commute with the crossing bond. -/
theorem term_boundary_commutes (n R : ℕ) (hR : 2 ≤ R) (i : Label R)
    (hi : ∀ j : Fin R, i = some (.inl j) → j.val ≠ R-1) :
    Commute (term n R i) (bond n (R-1)) := by
  rcases i with _ | (i | i)
  · exact single_bond_commutes _ _ _ _ (by omega) (by omega)
  · exact single_bond_commutes _ _ _ _ (hi i rfl) (by omega)
  · exact bonds_commute _ _ _

def weight (R : ℕ) : Label R → ℝ
  | none => (2:ℝ)^(R-1)
  | some (.inl j) => (2:ℝ)^(R-1-j.val)
  | some (.inr j) => (2:ℝ)^(R-1-j.val)

theorem weight_pos (R : ℕ) (i : Label R) : 0 < weight R i := by
  rcases i with _ | (i | i) <;> apply pow_pos <;> norm_num

theorem initial_bound (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R < n)
    (Jmax : ℝ) (hJmax : 0 ≤ Jmax) (hJ : |J (R-1)| ≤ Jmax) (i : Label R) :
    weight R i * ‖pfComm (term n R i) (full n h J-cut n R h J)‖ ≤ 2*Jmax := by
  have he : pfComm (term n R i) (full n h J-cut n R h J) =
      J (R-1) • pfComm (term n R i) (bond n (R-1)) := by
    rw [remainder_eq n R h J hR hRn]
    unfold pfComm
    rw [Matrix.mul_add, Matrix.add_mul, (term_far_commutes n R h J hR i).eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  rw [he]
  by_cases hi : ∃ j : Fin R, i = some (.inl j) ∧ j.val = R-1
  · obtain ⟨j, rfl, hj⟩ := hi
    have hw : weight R (some (.inl j)) = 1 := by simp [weight, hj]
    rw [hw, one_mul, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |J (R-1)| * (2*‖term n R (some (.inl j))‖*‖bond n (R-1)‖) :=
        mul_le_mul_of_nonneg_left (commutator_norm _ _) (abs_nonneg _)
      _ = 2*|J (R-1)| := by rw [term_norm, bond_norm]; ring
      _ ≤ 2*Jmax := by gcongr
  · have hc := term_boundary_commutes n R hR i (by
      intro j hij heq
      exact hi ⟨j, hij, heq⟩)
    simp only [pfComm, hc.eq, sub_self, smul_zero, norm_zero, mul_zero]
    positivity

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain
