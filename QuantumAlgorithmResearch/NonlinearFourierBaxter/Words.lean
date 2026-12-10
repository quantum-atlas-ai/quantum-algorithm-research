import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace L19

abbrev Word (k : ℕ) := Fin (2 * k + 1) → ℤ

def rotate {k : ℕ} (j : Fin (2 * k + 1)) (t : Word k) : Word k :=
  fun i => t (j + i)

def signed (i : ℕ) (a : ℤ) : ℤ :=
  if i % 2 = 0 then a else -a

def score {k : ℕ} (t : Word k) : ℤ :=
  ∑ i : Fin (2 * k + 1), signed i.val (t i)

def GoodAt {k : ℕ} (t : Word k) (j : Fin (2 * k + 1)) : Prop :=
  ∀ i : Fin (2 * k + 1), i ≠ j →
    if (i - j).val % 2 = 0 then score (rotate i t) < score (rotate j t)
    else score (rotate i t) ≤ score (rotate j t)

noncomputable instance {k : ℕ} (t : Word k) (j : Fin (2 * k + 1)) :
    Decidable (GoodAt t j) := Classical.propDecidable _

@[simp] theorem rotate_zero {k : ℕ} (t : Word k) : rotate 0 t = t := by
  ext i
  simp [rotate]

theorem rotate_rotate {k : ℕ} (i j : Fin (2 * k + 1)) (t : Word k) :
    rotate i (rotate j t) = rotate (j + i) t := by
  ext a
  simp [rotate, add_assoc]

theorem goodAt_rotate {k : ℕ} (t : Word k) (i j : Fin (2 * k + 1)) :
    GoodAt (rotate j t) i ↔ GoodAt t (j + i) := by
  dsimp [GoodAt]
  constructor
  · intro h a ha
    have hs : a - j ≠ i := by
      intro he
      apply ha
      rw [← he]
      abel
    specialize h (a - j) hs
    simp only [rotate_rotate] at h
    convert h using 3 <;> abel_nf
  · intro h a ha
    have hs : j + a ≠ j + i := fun he => ha (add_left_cancel he)
    specialize h (j + a) hs
    simp only [rotate_rotate]
    convert h using 3
    abel_nf

private theorem val_sub {l : ℕ} (i j : Fin l) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else l - j.val + i.val := by
  rw [Fin.sub_def]
  change (l - j.val + i.val) % l = _
  have hi := i.isLt
  have hj := j.isLt
  split
  · rename_i h
    rw [show l - j.val + i.val = l + (i.val - j.val) by omega]
    simpa [Nat.add_mod] using (Nat.mod_eq_of_lt (show i.val - j.val < l by omega))
  · exact Nat.mod_eq_of_lt (by omega)

theorem goodAt_unique {k : ℕ} (t : Word k) {i j : Fin (2 * k + 1)}
    (hi : GoodAt t i) (hj : GoodAt t j) : i = j := by
  by_contra h
  have hsum : (j - i).val + (i - j).val = 2 * k + 1 := by
    rw [val_sub, val_sub]
    have hval : i.val ≠ j.val := fun he => h (Fin.ext he)
    have hil := i.isLt
    have hjl := j.isLt
    split <;> split <;> omega
  have hi' := hi j (Ne.symm h)
  have hj' := hj i h
  split at hi' <;> split at hj' <;> omega

def mass {l : ℕ} (u : ℤ → ℝ) (t : Fin l → ℤ) : ℝ :=
  ∏ i, u (t i)

theorem mass_nonneg {l : ℕ} {u : ℤ → ℝ} (hu : ∀ a, 0 ≤ u a) (t : Fin l → ℤ) :
    0 ≤ mass u t :=
  prod_nonneg fun i _ => hu (t i)

theorem mass_rotate {k : ℕ} (u : ℤ → ℝ) (t : Word k) (j : Fin (2 * k + 1)) :
    mass u (rotate j t) = mass u t := by
  exact Fintype.prod_equiv (Equiv.addLeft j) _ _ fun _ => rfl

def rotationEquiv {k : ℕ} (j : Fin (2 * k + 1)) : Word k ≃ Word k where
  toFun := rotate j
  invFun := rotate (-j)
  left_inv t := by rw [rotate_rotate, add_neg_cancel, rotate_zero]
  right_inv t := by rw [rotate_rotate, neg_add_cancel, rotate_zero]

theorem abs_score_le {k : ℕ} (t : Word k) :
    |score t| ≤ ∑ i, |t i| := by
  unfold score
  calc
    _ ≤ ∑ i : Fin (2 * k + 1), |signed i.val (t i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      unfold signed
      split <;> simp

structure Weight where
  value : ℤ → ℝ
  one_le : ∀ n, 1 ≤ value n
  zero : value 0 = 1
  neg : ∀ n, value (-n) = value n
  add : ∀ a b, value (a + b) ≤ value a * value b

def Weight.unweighted : Weight where
  value := fun _ => 1
  one_le := by simp
  zero := rfl
  neg := by simp
  add := by simp

theorem Weight.nonneg (w : Weight) (n : ℤ) : 0 ≤ w.value n :=
  zero_le_one.trans (w.one_le n)

theorem Weight.sum_le_prod (w : Weight) {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    w.value (∑ i ∈ s, x i) ≤ ∏ i ∈ s, w.value (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (w.add _ _).trans (mul_le_mul_of_nonneg_left ih (w.nonneg _))

theorem Weight.score_le (w : Weight) {k : ℕ} (t : Word k) :
    w.value (score t) ≤ ∏ i, w.value (t i) := by
  unfold score
  refine (w.sum_le_prod univ _).trans_eq ?_
  apply prod_congr rfl
  intro i _
  unfold signed
  split <;> simp [w.neg]

end L19
