module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatDegree
public import Mathlib.Tactic.Ring

/-! Soundness invariants for the actual fixed-fuel rational long division.
No mathematical polynomial division is executed or substituted for the program. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

private theorem rat_terminal_length (a b : BoundaryCayleyRatWords)
    (hb : b ≠ []) (hs : a = [] ∨ a.length < b.length) : a.length < b.length := by
  rcases hs with rfl | h
  · simpa using List.length_pos_iff.mpr hb
  · exact h

/-- The running quotient accumulator is part of the exact invariant. -/
theorem boundary_cayley_rat_div_aux_sound (fuel : ℕ) (a b q : BoundaryCayleyRatWords)
    (d : BoundaryCayleyRatDivision) (ha : boundaryCayleyRatTrim a = a) (hb : b ≠ [])
    (hrun : boundaryCayleyRatDivAux fuel a b q = some d) :
    boundaryCayleyRatPolynomial a + boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial q =
      boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient +
        boundaryCayleyRatPolynomial d.remainder ∧
    boundaryCayleyRatTrim d.remainder = d.remainder ∧ d.remainder.length < b.length := by
  induction fuel generalizing a q d with
  | zero =>
    by_cases hs : a = [] ∨ a.length < b.length
    · rw [boundaryCayleyRatDivAux,if_pos hs] at hrun
      have hd : (⟨q,a⟩ : BoundaryCayleyRatDivision) = d := Option.some.inj hrun
      subst d
      exact ⟨by ring,ha,rat_terminal_length a b hb hs⟩
    · rw [boundaryCayleyRatDivAux,if_neg hs] at hrun
      contradiction
  | succ n ih =>
    by_cases hs : a = [] ∨ a.length < b.length
    · rw [boundaryCayleyRatDivAux,if_pos hs] at hrun
      have hd : (⟨q,a⟩ : BoundaryCayleyRatDivision) = d := Option.some.inj hrun
      subst d
      exact ⟨by ring,ha,rat_terminal_length a b hb hs⟩
    · rw [boundaryCayleyRatDivAux,if_neg hs] at hrun
      let k := a.length-b.length
      let c := a.getLastD 0/b.getLastD 0
      let r := boundaryCayleyRatTrim
        (boundaryCayleyRatSub a (boundaryCayleyRatShift k (boundaryCayleyRatScale c b)))
      let q' := boundaryCayleyRatAdd q (boundaryCayleyRatShift k [c])
      have hr : boundaryCayleyRatTrim r = r :=
        boundary_cayley_rat_trim_idempotent _
      obtain ⟨he,hn,hl⟩ := ih r q' d hr hrun
      refine ⟨?_,hn,hl⟩
      calc
        boundaryCayleyRatPolynomial a + boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial q =
            boundaryCayleyRatPolynomial r + boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial q' := by
          dsimp only [r,q']
          rw [boundary_cayley_rat_trim_polynomial,boundary_cayley_rat_sub_polynomial,
            boundary_cayley_rat_shift_polynomial,boundary_cayley_rat_scale_polynomial,
            boundary_cayley_rat_add_polynomial,boundary_cayley_rat_shift_polynomial]
          simp only [boundaryCayleyRatPolynomial,mul_zero,add_zero]
          ring
        _ = _ := he

/-- Exact identity, nonzero divisor and normalized shorter remainder for an
actual successful run, with NO bounded-degree premise on the original inputs. -/
theorem boundary_cayley_rat_division_core_certificate :
    ∀ (a b : BoundaryCayleyRatWords) (d : BoundaryCayleyRatDivision),
      boundaryCayleyRatDivRun a b = some d →
      boundaryCayleyRatPolynomial b ≠ 0 ∧
      boundaryCayleyRatPolynomial a =
        boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient +
          boundaryCayleyRatPolynomial d.remainder ∧
      boundaryCayleyRatTrim d.remainder = d.remainder ∧
      d.remainder.length < (boundaryCayleyRatTrim b).length := by
  intro a b d hrun
  unfold boundaryCayleyRatDivRun at hrun
  dsimp only at hrun
  by_cases hb : boundaryCayleyRatTrim b = []
  · rw [if_pos hb] at hrun
    contradiction
  · rw [if_neg hb] at hrun
    have hp : boundaryCayleyRatPolynomial b ≠ 0 := by
      intro h
      exact hb ((boundary_cayley_rat_trim_eq_nil_iff b).mpr h)
    obtain ⟨he,hn,hl⟩ := boundary_cayley_rat_div_aux_sound 5
      (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b) [] d
      (boundary_cayley_rat_trim_idempotent a) hb hrun
    refine ⟨hp,?_,hn,hl⟩
    simpa only [boundary_cayley_rat_trim_polynomial,boundaryCayleyRatPolynomial,
      mul_zero,add_zero] using he

/-- Full G2, including polynomial degree reduction on every successful run. -/
theorem boundary_cayley_rat_division_soundness_certificate :
    ∀ (a b : BoundaryCayleyRatWords) (d : BoundaryCayleyRatDivision),
      boundaryCayleyRatDivRun a b = some d →
      boundaryCayleyRatPolynomial b ≠ 0 ∧
      boundaryCayleyRatPolynomial a =
        boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient +
          boundaryCayleyRatPolynomial d.remainder ∧
      boundaryCayleyRatTrim d.remainder = d.remainder ∧
      d.remainder.length < (boundaryCayleyRatTrim b).length ∧
      (boundaryCayleyRatPolynomial d.remainder).degree < (boundaryCayleyRatPolynomial b).degree := by
  intro a b d hrun
  obtain ⟨hp,he,hn,hl⟩ := boundary_cayley_rat_division_core_certificate a b d hrun
  have hb : boundaryCayleyRatTrim b ≠ [] := by
    intro h
    exact hp ((boundary_cayley_rat_trim_eq_nil_iff b).mp h)
  have hlen : d.remainder.length ≤ (boundaryCayleyRatTrim b).length - 1 := by omega
  refine ⟨hp,he,hn,hl,?_⟩
  calc
    (boundaryCayleyRatPolynomial d.remainder).degree <
        (d.remainder.length : WithBot ℕ) := boundary_cayley_rat_degree_lt_length _
    _ ≤ (((boundaryCayleyRatTrim b).length - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hlen
    _ = (boundaryCayleyRatPolynomial b).degree := by
      simpa only [boundary_cayley_rat_trim_polynomial] using
        (boundary_cayley_rat_normalized_degree (boundaryCayleyRatTrim b)
          (boundary_cayley_rat_trim_idempotent b) hb).symm

/-- A normalized dividend of at most fuel words needs at most fuel actual
leading cancellations. Terminal guards are checked before fuel, including 0. -/
theorem boundary_cayley_rat_div_aux_complete (fuel : ℕ) (a b q : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hb : boundaryCayleyRatTrim b = b)
    (hbne : b ≠ []) (hlen : a.length ≤ fuel) :
    ∃ d : BoundaryCayleyRatDivision, boundaryCayleyRatDivAux fuel a b q = some d := by
  induction fuel generalizing a q with
  | zero =>
    have hz : a = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    refine ⟨⟨q,a⟩,?_⟩
    rw [boundaryCayleyRatDivAux,if_pos (Or.inl hz)]
  | succ n ih =>
    by_cases hs : a = [] ∨ a.length < b.length
    · exact ⟨⟨q,a⟩,by rw [boundaryCayleyRatDivAux,if_pos hs]⟩
    · have hane : a ≠ [] := fun h => hs (Or.inl h)
      have hle : b.length ≤ a.length := by omega
      let k := a.length-b.length
      let c := a.getLastD 0/b.getLastD 0
      let r := boundaryCayleyRatTrim
        (boundaryCayleyRatSub a (boundaryCayleyRatShift k (boundaryCayleyRatScale c b)))
      let q' := boundaryCayleyRatAdd q (boundaryCayleyRatShift k [c])
      have hrlt : r.length < a.length := boundary_cayley_rat_cancel_length a b ha hb hane hbne hle
      have hrlen : r.length ≤ n := by omega
      obtain ⟨d,hd⟩ := ih r q' (boundary_cayley_rat_trim_idempotent _) hrlen
      refine ⟨d,?_⟩
      rw [boundaryCayleyRatDivAux,if_neg hs]
      exact hd

/-- Full G3: five cancellations suffice whenever the trimmed dividend has
at most five words, with NO bound on divisor length and no monicity premise. -/
theorem boundary_cayley_rat_division_complete_certificate :
    ∀ a b : BoundaryCayleyRatWords,
      (boundaryCayleyRatTrim a).length ≤ 5 → boundaryCayleyRatPolynomial b ≠ 0 →
      ∃ d : BoundaryCayleyRatDivision, boundaryCayleyRatDivRun a b = some d := by
  intro a b ha hp
  have hb : boundaryCayleyRatTrim b ≠ [] := by
    intro h
    exact hp ((boundary_cayley_rat_trim_eq_nil_iff b).mp h)
  obtain ⟨d,hd⟩ := boundary_cayley_rat_div_aux_complete 5
    (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b) []
    (boundary_cayley_rat_trim_idempotent a) (boundary_cayley_rat_trim_idempotent b) hb ha
  refine ⟨d,?_⟩
  change (if boundaryCayleyRatTrim b = [] then none else
    boundaryCayleyRatDivAux 5 (boundaryCayleyRatTrim a) (boundaryCayleyRatTrim b) []) = some d
  rw [if_neg hb]
  exact hd

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
