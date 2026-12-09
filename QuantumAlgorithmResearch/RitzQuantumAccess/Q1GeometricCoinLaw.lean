import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricCoinPrefix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricStoppingLaw
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-!
# Actual bit blocks, executed prefixes and the uniform stopping law

The equivalence below reads exactly the LSB-first blocks used by the actual
BooleanDAG. Thus the finite H-ary stopping law is transported from all raw
physical coin strings, with H = 2^b and no supplied distribution premise.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricCoinLaw
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

def lsbEquiv (b : ℕ) : Reg b ≃ Fin (2^b) where
  toFun x := bitVecEquiv b (fun j => x (Fin.rev j))
  invFun y := fun j => (bitVecEquiv b).symm y (Fin.rev j)
  left_inv x := by
    funext j
    change (bitVecEquiv b).symm (bitVecEquiv b (fun k => x (Fin.rev k))) (Fin.rev j) = x j
    rw [Equiv.symm_apply_apply,Fin.rev_rev]
  right_inv y := by
    change bitVecEquiv b (fun j => (bitVecEquiv b).symm y (Fin.rev (Fin.rev j))) = y
    simpa only [Fin.rev_rev] using (bitVecEquiv b).apply_symm_apply y

theorem lsbEquiv_value (b : ℕ) (x : Reg b) :
    (lsbEquiv b x).val = booleanWordLSBValue b x := rfl

/-- Consecutive original bit blocks become independent finite H-ary coins.
This is a real bijection, including m = 0 and b = 0. -/
def coinEquiv (m b : ℕ) : Reg (m*b) ≃ GeometricStoppingLaw.Coins (2^b) m where
  toFun x := fun i => lsbEquiv b (fun j => x (finProdFinEquiv (i,j)))
  invFun c := fun k => (lsbEquiv b).symm (c (finProdFinEquiv.symm k).1)
    (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    change (lsbEquiv b).symm
      (lsbEquiv b (fun j => x (finProdFinEquiv ((finProdFinEquiv.symm k).1,j))))
      (finProdFinEquiv.symm k).2 = x k
    rw [Equiv.symm_apply_apply]
    change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
    rw [Equiv.apply_symm_apply]
  right_inv c := by
    funext i
    apply (lsbEquiv b).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    change (lsbEquiv b).symm (c (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = (lsbEquiv b).symm (c i) j
    rw [Equiv.symm_apply_apply]

/-- This is the same block reader as the actual prefix producer. -/
theorem coinEquiv_block (m b : ℕ) (x : Reg (m*b)) (i : Fin m) :
    coinEquiv m b x i = lsbEquiv b (GeometricCoinPrefix.block m b i.val x) := by
  change lsbEquiv b (fun j => x (finProdFinEquiv (i,j))) = _
  congr 1
  funext j
  unfold GeometricCoinPrefix.block
  rw [dif_pos i.isLt]
  congr 1
  apply Fin.ext
  change j.val+b*i.val = i.val*b+j.val
  simp only [Nat.mul_comm,Nat.add_comm]

theorem live_iff_coin_ne_zero (m b : ℕ) (x : Reg (m*b)) (i : Fin m) :
    GeometricCoinPrefix.live m b i.val x = true ↔ coinEquiv m b x i ≠ 0 := by
  rw [coinEquiv_block]
  change (decide (0 < (lsbEquiv b (GeometricCoinPrefix.block m b i.val x)).val) = true) ↔ _
  simp only [decide_eq_true_eq,Nat.pos_iff_ne_zero,ne_eq,Fin.ext_iff,Fin.val_zero]

def stop (m b : ℕ) (x : Reg (m*b)) : Fin (m+1) :=
  GeometricStoppingLaw.firstZero (2^b) m (coinEquiv m b x)

private theorem firstZero_ge_iff (H m i : ℕ) [NeZero H]
    (c : GeometricStoppingLaw.Coins H m) (hi : i ≤ m) :
    i ≤ (GeometricStoppingLaw.firstZero H m c).val ↔
      ∀ k : Fin m, k.val < i → c k ≠ 0 := by
  rcases Fin.eq_castSucc_or_eq_last (GeometricStoppingLaw.firstZero H m c) with
    ⟨j,hj⟩ | hj
  · have hs := (GeometricStoppingLaw.firstZero_eq_iff H m c j).mp hj
    rw [hj]
    change i ≤ j.val ↔ _
    constructor
    · intro h k hk
      exact hs.1 k (lt_of_lt_of_le hk h)
    · intro h
      by_contra hn
      exact h j (Nat.lt_of_not_ge hn) hs.2
  · have hs := (GeometricStoppingLaw.firstZero_eq_last_iff H m c).mp hj
    rw [hj]
    change i ≤ m ↔ _
    exact ⟨fun _ k _ => hs k,fun _ => hi⟩

theorem prefix_true_iff_stop (m b i : ℕ) (x : Reg (m*b)) (hi : i ≤ m) :
    GeometricCoinPrefix.prefix m b x i = true ↔ i ≤ (stop m b x).val := by
  rw [GeometricCoinPrefix.prefix_true_iff]
  change (∀ k < i, GeometricCoinPrefix.live m b k x = true) ↔
    i ≤ (GeometricStoppingLaw.firstZero (2^b) m (coinEquiv m b x)).val
  rw [firstZero_ge_iff (2^b) m i (coinEquiv m b x) hi]
  constructor
  · intro h k hk
    exact (live_iff_coin_ne_zero m b x k).mp (h k.val hk)
  · intro h k hk
    let j : Fin m := ⟨k,lt_of_lt_of_le hk hi⟩
    exact (live_iff_coin_ne_zero m b x j).mpr (h j hk)

/-- Every actually produced output bit is the corresponding stopping-time
comparison. No correct-prefix oracle is assumed. -/
theorem actual_prefix_eq_stop (m b : ℕ) (x : Reg (m*b)) (i : Fin (m+1)) :
    GeometricCoinPrefix.result (GeometricCoinPrefix.program m b) x i = decide (i.val ≤ (stop m b x).val) := by
  apply Bool.eq_iff_iff.mpr
  change (GeometricCoinPrefix.result (GeometricCoinPrefix.program m b) x i = true) ↔
    decide (i.val ≤ (stop m b x).val) = true
  rw [GeometricCoinPrefix.value,decide_eq_true_eq]
  exact prefix_true_iff_stop m b i.val x (Nat.le_of_lt_succ i.isLt)

private theorem normalization (m b : ℕ) :
    ((2:ℂ)^(m*b))⁻¹ = ((((2^b:ℕ):ℂ))⁻¹)^m := by
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  simp only [inv_pow,← pow_mul,Nat.mul_comm b m]

/-- Exact matrix average over every original physical bit string. -/
theorem raw_matrix_weighted_sum {I K : Type} (m b : ℕ)
    (A : Fin (m+1) → Matrix I K ℂ) :
    ((2:ℂ)^(m*b))⁻¹ • (∑ x : Reg (m*b), A (stop m b x)) = (∑ j : Fin m,
        (GeometricStoppingLaw.ratio (2^b)^j.val*(((2^b:ℕ):ℂ))⁻¹) • A j.castSucc)+
        (GeometricStoppingLaw.ratio (2^b)^m) • A (Fin.last m) := by
  have hs := (coinEquiv m b).sum_comp
    (fun c => A (GeometricStoppingLaw.firstZero (2^b) m c))
  change ((2:ℂ)^(m*b))⁻¹ •
    (∑ x : Reg (m*b), A (GeometricStoppingLaw.firstZero (2^b) m (coinEquiv m b x))) = _
  rw [normalization,hs]
  exact GeometricStoppingLaw.matrix_uniform_weighted_sum (2^b) m A

/-- With a retained rejection bit giving zero on the omitted branch, the
actual raw-coin average has unrenormalized weights r^j/H. -/
theorem raw_matrix_omitted_zero {I K : Type} (m b : ℕ)
    (A : Fin m → Matrix I K ℂ) :
    ((2:ℂ)^(m*b))⁻¹ •
      (∑ x : Reg (m*b), Fin.lastCases 0 A (stop m b x)) = ∑ j : Fin m,
          (GeometricStoppingLaw.ratio (2^b)^j.val*(((2^b:ℕ):ℂ))⁻¹) • A j := by
  simpa only [Fin.lastCases_castSucc,Fin.lastCases_last,smul_zero,add_zero] using
    raw_matrix_weighted_sum m b (Fin.lastCases 0 A)

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricCoinLaw
