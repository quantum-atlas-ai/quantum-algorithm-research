import QuantumAlgorithmResearch.NonlinearFourierBaxter.Words

open scoped BigOperators
open Finset

namespace L19

def atNat {k : ℕ} (t : Word k) (i : ℕ) : ℤ :=
  t ⟨i % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

def signedPrefix {k : ℕ} (t : Word k) (d : ℕ) : ℤ :=
  ∑ i ∈ range d, signed i (atNat t i)

theorem score_eq_prefix {k : ℕ} (t : Word k) : score t = signedPrefix t (2 * k + 1) := by
  unfold score signedPrefix
  calc
    _ = ∑ i : Fin (2 * k + 1), signed i.val (atNat t i.val) := by
      apply sum_congr rfl
      intro i _
      simp only [atNat, Nat.mod_eq_of_lt i.isLt, Fin.eta]
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => signed i (atNat t i)) (2 * k + 1)

private theorem atNat_rotate {k : ℕ} (t : Word k) (j : Fin (2 * k + 1)) (i : ℕ) :
    atNat (rotate j t) i = atNat t (j.val + i) := by
  unfold atNat rotate
  congr 1
  apply Fin.ext
  simp only [Fin.val_add]
  rw [Nat.add_mod_mod]

private theorem atNat_period {k : ℕ} (t : Word k) (i : ℕ) :
    atNat t (2 * k + 1 + i) = atNat t i := by
  unfold atNat
  congr 1
  apply Fin.ext
  simp

private theorem signed_add (d i : ℕ) (a : ℤ) :
    signed (d + i) a = if d % 2 = 0 then signed i a else -signed i a := by
  unfold signed
  by_cases hd : d % 2 = 0 <;> by_cases hi : i % 2 = 0
  · have hh : (d + i) % 2 = 0 := by omega
    simp [hd, hi, hh]
  · have hh : (d + i) % 2 ≠ 0 := by omega
    simp [hd, hi, hh]
  · have hh : (d + i) % 2 ≠ 0 := by omega
    simp [hd, hi, hh]
  · have hh : (d + i) % 2 = 0 := by omega
    simp [hd, hi, hh]

/-- Rotating by an even distance subtracts twice the signed prefix.
An odd distance changes the sign of the remaining suffix instead. -/
theorem score_rotate_cut {k : ℕ} (t : Word k) (j : Fin (2 * k + 1)) :
    score (rotate j t) =
      if j.val % 2 = 0 then score t - 2 * signedPrefix t j.val
      else 2 * signedPrefix t j.val - score t := by
  let L := 2 * k + 1
  let b := L - j.val
  have hj := j.isLt
  have hab : j.val + b = L := by dsimp [b, L]; omega
  have hba : b + j.val = L := by omega
  let R : ℤ := ∑ i ∈ range b, signed i (atNat t (j.val + i))
  have h₁ : score t = signedPrefix t j.val + if j.val % 2 = 0 then R else -R := by
    have hd := congrArg (signedPrefix t) hab.symm
    rw [score_eq_prefix, hd, signedPrefix, sum_range_add]
    change signedPrefix t j.val + _ = signedPrefix t j.val + _
    congr 1
    by_cases hp : j.val % 2 = 0
    · simp [signed_add, hp, R]
    · simp [signed_add, hp, R, sum_neg_distrib]
  have h₂ : score (rotate j t) = R + if b % 2 = 0 then signedPrefix t j.val else -signedPrefix t j.val := by
    have hd := congrArg (signedPrefix (rotate j t)) hba.symm
    rw [score_eq_prefix, hd, signedPrefix, sum_range_add]
    simp only [atNat_rotate]
    change R + _ = R + _
    congr 1
    have hterm (i : ℕ) : atNat t (j.val + (b + i)) = atNat t i := by
      rw [← Nat.add_assoc, hab]
      exact atNat_period t i
    by_cases hp : b % 2 = 0
    · simp [hterm, signed_add, hp, signedPrefix]
    · simp [hterm, signed_add, hp, signedPrefix, sum_neg_distrib]
  have hodd : L % 2 = 1 := by dsimp [L]; omega
  by_cases h : j.val % 2 = 0
  · have hb : b % 2 ≠ 0 := by omega
    rw [h₁, h₂, ite_eq_left h, ite_eq_right hb, ite_eq_left h]
    ring
  · have hb : b % 2 = 0 := by omega
    rw [h₁, h₂, ite_eq_right h, ite_eq_left hb, ite_eq_right h]
    ring

/-- Even cuts are the column conditions, and odd cuts ending an even suffix
are the row conditions of the pinned inverse system. -/
def PathConditions {k : ℕ} (t : Word k) : Prop :=
  ∀ d : ℕ, 0 < d → d < 2 * k + 1 →
    if d % 2 = 0 then 0 < signedPrefix t d else 0 ≤ score t - signedPrefix t d

theorem goodAt_zero_iff_paths {k : ℕ} (t : Word k) :
    GoodAt t 0 ↔ PathConditions t := by
  constructor
  · intro h d hd hl
    let j : Fin (2 * k + 1) := ⟨d, hl⟩
    have hj : j ≠ 0 := by
      intro he
      have hh := congrArg Fin.val he
      change d = 0 at hh
      omega
    have hh := h j hj
    rw [sub_zero, rotate_zero, score_rotate_cut] at hh
    change (if d % 2 = 0 then (if d % 2 = 0 then _ else _) < _ else
      (if d % 2 = 0 then _ else _) ≤ _) at hh
    by_cases hp : d % 2 = 0 <;> simp only [hp, ite_true, ite_false] at hh ⊢ <;> linarith
  · intro h j hj
    have hp : 0 < j.val := by
      by_contra! hzero
      exact hj (Fin.ext (by simpa using Nat.eq_zero_of_le_zero hzero))
    specialize h j.val hp j.isLt
    rw [sub_zero, rotate_zero, score_rotate_cut]
    by_cases he : j.val % 2 = 0 <;> simp only [he, ite_true, ite_false] at h ⊢ <;> linarith

def column {k : ℕ} (t : Word k) (h : ℕ) : ℤ := signedPrefix t (2 * h)

def row {k : ℕ} (t : Word k) (h : ℕ) : ℤ := signedPrefix t (2 * h + 1)

theorem row_column_recursion {k : ℕ} (t : Word k) (h : ℕ) :
    row t h = column t h + atNat t (2 * h) ∧
    column t (h + 1) = row t h - atNat t (2 * h + 1) := by
  constructor
  · unfold row column signedPrefix
    rw [Finset.sum_range_succ]
    simp [signed]
  · unfold row column signedPrefix
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, Finset.sum_range_succ]
    simp [signed, sub_eq_add_neg]

theorem goodAt_zero_iff_projected_paths {k : ℕ} (t : Word k) :
    GoodAt t 0 ↔
      (∀ h : ℕ, h < k → 0 < column t (h + 1)) ∧
      (∀ h : ℕ, h < k → row t h ≤ row t k) := by
  rw [goodAt_zero_iff_paths]
  constructor
  · intro h
    constructor
    · intro j hj
      have hh := h (2 * (j + 1)) (by omega) (by omega)
      simpa [column] using hh
    · intro j hj
      have hh := h (2 * j + 1) (by omega) (by omega)
      have ho : ¬ (2 * j + 1) % 2 = 0 := by omega
      have hp : 0 ≤ row t k - row t j := by
        simpa [ho, row, score_eq_prefix] using hh
      linarith
  · rintro ⟨hc, hr⟩ d hd hlt
    by_cases he : d % 2 = 0
    · rw [ite_eq_left he]
      have hj : d / 2 - 1 < k := by omega
      have hD : d = 2 * (d / 2 - 1 + 1) := by omega
      rw (occs := .pos [1]) [hD]
      exact hc _ hj
    · rw [ite_eq_right he]
      have hj : d / 2 < k := by omega
      have hD : d = 2 * (d / 2) + 1 := by omega
      have hle : signedPrefix t (2 * (d / 2) + 1) ≤ score t := by
        simpa [row, score_eq_prefix] using hr _ hj
      have hle' : signedPrefix t d ≤ score t := (congrArg (signedPrefix t) hD).le.trans hle
      linarith

end L19
