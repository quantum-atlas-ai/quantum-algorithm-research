import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Uniform finite coins and the exact stopping law

The sample space is the actual finite tuple `Fin m → Fin H`. The stopping
index reads those entries recursively and returns `m` only when all are
nonzero. Uniform averages are finite sums with the literal cardinality
normalization. No geometric distribution is supplied as an input.

This module proves the distribution and its arbitrary matrix consumer;
the physical Hadamard/Boolean-prefix word is connected separately.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricStoppingLaw
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Coins (H m : ℕ) := Fin m → Fin H

/-- The first zero position; the last value `m` is the all-live branch. -/
def firstZero (H : ℕ) [NeZero H] : (m : ℕ) → Coins H m → Fin (m+1)
  | 0, _ => 0
  | m+1, c => if c 0=0 then 0 else (firstZero H m (Fin.tail c)).succ

noncomputable def ratio (H : ℕ) : ℂ := 1-(H:ℂ)⁻¹

/-- Uniform average over every raw H-ary coin tuple, including the empty tuple. -/
noncomputable def average (H m : ℕ) (f : Coins H m → ℂ) : ℂ :=
  ((H:ℂ)⁻¹)^m * ∑ c, f c

private theorem cast_ne_zero (H : ℕ) [NeZero H] : (H:ℂ)≠0 := by
  exact_mod_cast (NeZero.ne H)

@[simp] theorem firstZero_cons (H m : ℕ) [NeZero H] (a : Fin H) (c : Coins H m) :
    firstZero H (m+1) (Fin.cons a c)=
      if a=0 then 0 else (firstZero H m c).succ := by
  simp only [firstZero,Fin.cons_zero,Fin.tail_cons]

/-- The omission event is read from the original entries, not postulated. -/
theorem firstZero_eq_last_iff (H m : ℕ) [NeZero H] (c : Coins H m) :
    firstZero H m c=Fin.last m ↔ ∀ i, c i≠0 := by
  induction m with
  | zero => simp [firstZero]
  | succ m ih =>
    by_cases hz : c 0=0
    · simp [firstZero,hz,Fin.forall_fin_succ]
    · simpa [firstZero,hz,Fin.forall_fin_succ,Fin.tail] using ih (Fin.tail c)

/-- A stopping event means that every earlier raw coin is nonzero and this
specific raw coin is zero. The later coins remain unrestricted. -/
theorem firstZero_eq_iff (H m : ℕ) [NeZero H] (c : Coins H m) (j : Fin m) :
    firstZero H m c=j.castSucc ↔
      (∀ i : Fin m, i.val<j.val → c i≠0) ∧ c j=0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · by_cases hz : c 0=0 <;> simp [firstZero,hz]
    · by_cases hz : c 0=0
      · rw [firstZero,if_pos hz]
        constructor
        · intro he
          have hv := congrArg Fin.val he
          change 0=j.val+1 at hv
          omega
        · rintro ⟨h,_⟩
          exact False.elim (h 0 (by simp) hz)
      · simpa [firstZero,hz,Fin.forall_fin_succ,Fin.tail] using ih (Fin.tail c) j

private theorem sum_coins_succ (H m : ℕ) (f : Coins H (m+1) → ℂ) :
    ∑ c, f c=∑ a : Fin H, ∑ c : Coins H m, f (Fin.cons a c) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin H)).sum_comp f]
  exact Fintype.sum_prod_type _

theorem average_const (H m : ℕ) [NeZero H] (a : ℂ) :
    average H m (fun _ => a)=a := by
  unfold average
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow]
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (cast_ne_zero H),one_pow,one_mul]

theorem average_succ (H m : ℕ) (f : Coins H (m+1) → ℂ) :
    average H (m+1) f=(H:ℂ)⁻¹ * ∑ a : Fin H,
      average H m (fun c => f (Fin.cons a c)) := by
  unfold average
  rw [sum_coins_succ,← Finset.mul_sum,pow_succ]
  ring

private theorem sum_one_distinguished (H : ℕ) [NeZero H] (a b : ℂ) :
    (∑ x : Fin H, if x=0 then a else b)=a+((H:ℂ)-1)*b := by
  have he (x : Fin H) : (if x=0 then a else b)=b+(if x=0 then a-b else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem average_firstZero_succ (H m : ℕ) [NeZero H] (A : Fin (m+2) → ℂ) :
    average H (m+1) (fun c => A (firstZero H (m+1) c))=
      (H:ℂ)⁻¹*A 0+ratio H*average H m (fun c => A (firstZero H m c).succ) := by
  rw [average_succ]
  have he (a : Fin H) :
      average H m (fun c => A (firstZero H (m+1) (Fin.cons a c)))=
        if a=0 then A 0 else average H m (fun c => A (firstZero H m c).succ) := by
    by_cases ha : a=0
    · simp only [firstZero_cons,if_pos ha,average_const]
    · simp only [firstZero_cons,if_neg ha]
  simp_rw [he]
  rw [sum_one_distinguished]
  unfold ratio
  field_simp [cast_ne_zero H]

private noncomputable def geometricSum (H m : ℕ) (A : Fin (m+1) → ℂ) : ℂ :=
  (∑ j : Fin m, ratio H^j.val*(H:ℂ)⁻¹*A j.castSucc)+ratio H^m*A (Fin.last m)

private theorem geometricSum_succ (H m : ℕ) (A : Fin (m+2) → ℂ) :
    geometricSum H (m+1) A=
      (H:ℂ)⁻¹*A 0+ratio H*geometricSum H m (fun j => A j.succ) := by
  unfold geometricSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.castSucc_zero,Fin.val_succ]
  rw [mul_add,Finset.mul_sum,← add_assoc]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.succ.castSucc=j.castSucc.succ := rfl
    rw [hj,pow_succ]
    ring
  · have hl : Fin.last (m+1)=(Fin.last m).succ := rfl
    rw [hl,pow_succ]
    ring

/-- Exact raw-uniform expectation: all stopped branches and the true omitted
mass occur in one identity. This includes m=0 and H=1. -/
theorem uniform_weighted_sum (H m : ℕ) [NeZero H] (A : Fin (m+1) → ℂ) :
    average H m (fun c => A (firstZero H m c))=
      (∑ j : Fin m, ratio H^j.val*(H:ℂ)⁻¹*A j.castSucc)+
        ratio H^m*A (Fin.last m) := by
  change average H m (fun c => A (firstZero H m c))=geometricSum H m A
  induction m with
  | zero => simp [firstZero,geometricSum,average]
  | succ m ih =>
    rw [average_firstZero_succ,geometricSum_succ,ih (fun j => A j.succ)]

/-- Probability of the first zero at a specified actual position. -/
theorem first_zero_mass (H m : ℕ) [NeZero H] (j : Fin m) :
    average H m (fun c => if firstZero H m c=j.castSucc then 1 else 0)=
      ratio H^j.val/(H:ℂ) := by
  have h := uniform_weighted_sum H m (fun k => if k=j.castSucc then (1:ℂ) else 0)
  have hl : Fin.last m≠j.castSucc := (Fin.castSucc_ne_last j).symm
  simpa [mul_ite,Fin.castSucc_inj,hl,div_eq_mul_inv] using h

/-- The literal all-nonzero event has the missing geometric mass. -/
theorem all_live_mass (H m : ℕ) [NeZero H] :
    average H m (fun c => if ∀ i, c i≠0 then 1 else 0)=ratio H^m := by
  have h := uniform_weighted_sum H m (fun k => if k=Fin.last m then (1:ℂ) else 0)
  simpa [firstZero_eq_last_iff,mul_ite,Fin.castSucc_ne_last] using h

/-- Entrywise arbitrary matrix consumer of the same finite uniform law. -/
theorem matrix_uniform_weighted_sum {I K : Type} (H m : ℕ) [NeZero H]
    (A : Fin (m+1) → Matrix I K ℂ) :
    ((H:ℂ)⁻¹)^m • (∑ c : Coins H m, A (firstZero H m c))=
      (∑ j : Fin m, (ratio H^j.val*(H:ℂ)⁻¹) • A j.castSucc)+
        (ratio H^m) • A (Fin.last m) := by
  ext i k
  simpa only [average,Matrix.smul_apply,Matrix.sum_apply,Matrix.add_apply,smul_eq_mul] using
    uniform_weighted_sum H m (fun j => A j i k)

/-- Once the actually omitted branch has zero success corner, its entire
mass disappears; it is not renormalized among the retained branches. -/
theorem matrix_omitted_zero {I K : Type} (H m : ℕ) [NeZero H]
    (A : Fin m → Matrix I K ℂ) :
    ((H:ℂ)⁻¹)^m •
      (∑ c : Coins H m, Fin.lastCases 0 A (firstZero H m c))=
        ∑ j : Fin m, (ratio H^j.val*(H:ℂ)⁻¹) • A j := by
  simpa only [Fin.lastCases_castSucc,Fin.lastCases_last,smul_zero,add_zero] using
    matrix_uniform_weighted_sum H m (Fin.lastCases 0 A)

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricStoppingLaw
