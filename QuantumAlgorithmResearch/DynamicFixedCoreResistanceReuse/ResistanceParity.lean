module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Parity decoding from fixed-core resistance gaps and local acceptance terms

-/

open scoped BigOperators

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ResistanceParity

@[expose] public section

noncomputable section

variable {I U : Type*} [Fintype I] [DecidableEq I]

/-- The sign of the parity of a Boolean word. -/
def paritySign (x : I → Bool) : ℝ :=
  ∏ i, if x i then -1 else 1

/-- The lane reached from lane zero after traversing the first given number of layers. -/
def prefixLane (bits : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => Bool.xor (prefixLane bits i) (bits i)

/-- An active matching edge preserves membership in the source track. -/
theorem track_preserved (bits : ℕ → Bool) (i : ℕ) (a : Bool) :
    (a = prefixLane bits i) ↔ (Bool.xor a (bits i) = prefixLane bits (i + 1)) := by
  change (a = prefixLane bits i) ↔
    (Bool.xor a (bits i) = Bool.xor (prefixLane bits i) (bits i))
  exact Bool.xor_left_inj.symm

/-- The source-track cut crosses exactly one unit spoke per layer. -/
theorem crossing_spokes (bits : ℕ → Bool) (h : ℕ) :
    (∑ i : Fin (h + 1), ∑ a : Bool, if a = prefixLane bits i.val then (1 : ℕ) else 0)
      = h + 1 := by
  simp

/-- Toggle one input coordinate by an involutive permutation of the cube. -/
def flip (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]

/-- A flip toggles exactly one sign in the product. -/
theorem paritySign_flip (i : I) (x : I → Bool) :
    paritySign (flip i x) = -paritySign x := by
  unfold paritySign
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  have split (w : I → Bool) :=
    Finset.mul_prod_erase (Finset.univ : Finset I)
      (fun j => if w j then (-1 : ℝ) else 1) hi
  rw [← split (flip i x), ← split x]
  have he :
      (∏ j ∈ (Finset.univ : Finset I).erase i, if flip i x j then (-1 : ℝ) else 1) =
      ∏ j ∈ (Finset.univ : Finset I).erase i, if x j then (-1 : ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]
  rw [he]
  cases hx : x i <;> simp [flip, hx]

/-- A function reads only the indicated coordinates. -/
def LocalOn (s : Finset I) (f : (I → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

omit [Fintype I] in
/-- Products of local functions read the union of their supports. -/
theorem localOn_mul {s t : Finset I} {f g : (I → Bool) → ℝ}
    (hf : LocalOn s f) (hg : LocalOn t g) :
    LocalOn (s ∪ t) (fun x => f x * g x) := by
  intro x y h
  change f x * g x = f y * g y
  rw [hf x y (fun i hi => h i (Finset.mem_union_left t hi)),
    hg x y (fun i hi => h i (Finset.mem_union_right s hi))]

/-- A missed coordinate cancels the full parity correlation. -/
theorem signed_sum_eq_zero {s : Finset I} {f : (I → Bool) → ℝ}
    (hf : LocalOn s f) {i : I} (hi : i ∉ s) :
    (∑ x : I → Bool, paritySign x * f x) = 0 := by
  classical
  let g : (I → Bool) → ℝ := fun x => paritySign x * f x
  have hpair (x : I → Bool) : g (flip i x) = -g x := by
    have hkeep : f (flip i x) = f x := by
      apply hf
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [flip, hji]
    simp [g, paritySign_flip, hkeep]
  have he : (∑ x, g (flip i x)) = ∑ x, g x := Equiv.sum_comp (flip i) g
  simp only [hpair, Finset.sum_neg_distrib] at he
  change (∑ x, g x) = 0
  linarith

/-- Correctly decoding parity requires a term whose support reaches the full cube. -/
theorem support_lower_bound (terms : Finset U) (support : U → Finset I)
    (f : U → (I → Bool) → ℝ) (b : ℕ)
    (hlocal : ∀ u ∈ terms, LocalOn (support u) (f u))
    (hcard : ∀ u ∈ terms, (support u).card ≤ b)
    (hsuccess : ∀ x, 0 < paritySign x * ∑ u ∈ terms, f u x) :
    Fintype.card I ≤ b := by
  classical
  by_contra hb
  have hb' : b < Fintype.card I := lt_of_not_ge hb
  have hz (u : U) (hu : u ∈ terms) : (∑ x, paritySign x * f u x) = 0 := by
    have hs : support u ≠ Finset.univ := by
      intro h
      have hh := hcard u hu
      rw [h, Finset.card_univ] at hh
      exact (not_le_of_gt hb') hh
    obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hs)
    exact signed_sum_eq_zero (hlocal u hu) hi
  have hzero : (∑ x : I → Bool, paritySign x * ∑ u ∈ terms, f u x) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero hz
  have hpos : 0 < (∑ x : I → Bool, paritySign x * ∑ u ∈ terms, f u x) := by
    exact Finset.sum_pos (fun x _ => hsuccess x) ⟨fun _ => false, Finset.mem_univ _⟩
  exact (ne_of_gt hpos) hzero

/-- The two resistance ranges remain distinguishable by a single threshold. -/
theorem threshold_gap {a r estimate ε : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (_hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 10)
    (happrox : (1 - ε) * r ≤ estimate ∧ estimate ≤ (1 + ε) * r) :
    (r ≤ a / 8 → estimate < a / 2) ∧ (a ≤ r → a / 2 < estimate) := by
  constructor
  · intro h
    have hu := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 11 / 10 by linarith) hr
    have hx := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 11 / 10 by norm_num)
    linarith [happrox.2]
  · intro h
    have hl := mul_le_mul_of_nonneg_right (show 9 / 10 ≤ 1 - ε by linarith) hr
    have hx := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    linarith [happrox.1]

/-- A resistance decoder with local acceptance terms needs support budget at least the input size. -/
theorem resistance_query_degree_bound (terms : Finset U) (support : U → Finset I)
    (f : U → (I → Bool) → ℝ) (R : (I → Bool) → ℝ) (a : ℝ) (d q : ℕ)
    (hlocal : ∀ u ∈ terms, LocalOn (support u) (f u))
    (hcard : ∀ u ∈ terms, (support u).card ≤ 2 * d * q)
    (_ha : 0 < a)
    (hgap : ∀ x, (paritySign x = 1 ∧ R x ≤ a / 8) ∨
      (paritySign x = -1 ∧ a ≤ R x))
    (haccept : ∀ x,
      (R x ≤ a / 8 → 0 < ∑ u ∈ terms, f u x) ∧
      (a ≤ R x → (∑ u ∈ terms, f u x) < 0)) :
    Fintype.card I ≤ 2 * d * q := by
  apply support_lower_bound terms support f (2 * d * q) hlocal hcard
  intro x
  rcases hgap x with ⟨hs, hr⟩ | ⟨hs, hr⟩
  · simpa [hs] using (haccept x).1 hr
  · simp only [hs, neg_mul, one_mul]
    exact neg_pos.mpr ((haccept x).2 hr)

end
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ResistanceParity
