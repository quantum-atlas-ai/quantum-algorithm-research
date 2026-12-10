import Mathlib.Data.Nat.Bitwise
import Lean.Elab.Tactic.Omega
/-! # Disjoint binary-prefix terms of the emitted label comparator -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false

/-- A term emitted when bit `i` of the threshold is one; lower bits are free. -/
def thresholdTerm (q n x i : ℕ) : Prop :=
  i < q ∧ n.testBit i = true ∧ x.testBit i = false ∧
    ∀ j : Fin q, i < j.val → x.testBit j.val = n.testBit j.val

instance (q n x i : ℕ) : Decidable (thresholdTerm q n x i) := by
  unfold thresholdTerm
  infer_instance

private theorem high_bit_false {q x j : ℕ} (hx : x < 2 ^ q) (hj : q ≤ j) :
    x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

theorem thresholdTerm_unique {q n x i j : ℕ}
    (hi : thresholdTerm q n x i) (hj : thresholdTerm q n x j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have he := hi.2.2.2 ⟨j, hj.1⟩ h
    change x.testBit j = n.testBit j at he
    rw [hj.2.1, hj.2.2.1] at he
    contradiction
  · exact h
  · have he := hj.2.2.2 ⟨i, hi.1⟩ h
    change x.testBit i = n.testBit i at he
    rw [hi.2.1, hi.2.2.1] at he
    contradiction

theorem thresholdTerm_lt {q n x i : ℕ} (hn : n < 2 ^ q) (hx : x < 2 ^ q)
    (hi : thresholdTerm q n x i) : x < n := by
  apply Nat.lt_of_testBit i hi.2.2.1 hi.2.1
  intro j hij
  by_cases hj : j < q
  · exact hi.2.2.2 ⟨j, hj⟩ hij
  · rw [high_bit_false hx (by omega), high_bit_false hn (by omega)]

theorem exists_thresholdTerm {q n x : ℕ} (hn : n < 2 ^ q) (hlt : x < n) :
    ∃ i, thresholdTerm q n x i := by
  obtain ⟨i, hi, hh⟩ := Nat.exists_most_significant_bit
    (Nat.xor_ne_zero_iff.mpr (ne_of_lt hlt))
  have high (j : ℕ) (hij : i < j) : x.testBit j = n.testBit j := by
    have h := hh j hij
    rw [Nat.testBit_xor] at h
    cases hxj : x.testBit j <;> cases hnj : n.testBit j <;> simp_all
  have hne : x.testBit i ≠ n.testBit i := by
    intro h
    rw [Nat.testBit_xor, h] at hi
    simp at hi
  have bits : x.testBit i = false ∧ n.testBit i = true := by
    cases hxi : x.testBit i with
    | false =>
      have hni : n.testBit i = true := by cases h : n.testBit i <;> simp_all
      exact ⟨rfl, hni⟩
    | true =>
      have hni : n.testBit i = false := by cases h : n.testBit i <;> simp_all
      exact False.elim (Nat.lt_asymm hlt
        (Nat.lt_of_testBit i hni hxi (fun j hj => (high j hj).symm)))
  have hiq : i < q := by
    by_contra h
    have hf := high_bit_false hn (Nat.le_of_not_gt h)
    rw [bits.2] at hf
    contradiction
  exact ⟨i, hiq, bits.2, bits.1, fun j hij => high j.val hij⟩

/-- Exactly one comparator term fires below `n`; no term fires above it. -/
theorem threshold_unique_iff {q n x : ℕ} (hn : n < 2 ^ q) (hx : x < 2 ^ q) :
    (∃! i, thresholdTerm q n x i) ↔ x < n := by
  constructor
  · rintro ⟨i, hi, _⟩
    exact thresholdTerm_lt hn hx hi
  · intro hlt
    obtain ⟨i, hi⟩ := exists_thresholdTerm hn hlt
    exact ⟨i, hi, fun j hj => thresholdTerm_unique hj hi⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
