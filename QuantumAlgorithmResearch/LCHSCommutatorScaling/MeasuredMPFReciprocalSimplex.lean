module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

public section

/-!

# Reciprocal polynomials from loss-simplex recurrences
-/

set_option autoImplicit false

open Polynomial

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFReciprocalSimplex

/-- On a set of resonant parameters, constant equal-loss faces and
one-reciprocal simplex boundary steps give a polynomial of degree at
most the number of insertions. -/
theorem polynomial_of_simplex_boundary
    {R P Z : Type*} [CommRing R]
    (order : P → ℕ) (u : Z → R) (value : P → Z → R)
    (boundary : ∀ path : P,
      (∃ a : R, ∀ k, value path k = a) ∨
      ∃ left right : P, ∃ a : R,
        order left < order path ∧ order right < order path ∧
        ∀ k, value path k = a * u k * (value right k - value left k)) :
    ∀ path : P, ∃ f : Polynomial R, f.natDegree ≤ order path ∧
      ∀ k, value path k = f.eval (u k) := by
  have bounded : ∀ n : ℕ, ∀ path : P, order path ≤ n →
      ∃ f : Polynomial R, f.natDegree ≤ n ∧ ∀ k, value path k = f.eval (u k) := by
    intro n
    induction n with
    | zero =>
      intro path hp
      rcases boundary path with ⟨a, h⟩ | ⟨left, _, _, hleft, _, _⟩
      · exact ⟨C a, by simp, fun k => by simpa only [eval_C] using h k⟩
      · exact False.elim (Nat.not_lt_zero _ (hleft.trans_le hp))
    | succ n ih =>
      intro path hp
      rcases boundary path with ⟨a, h⟩ | ⟨left, right, a, hleft, hright, hstep⟩
      · exact ⟨C a, by simp, fun k => by simpa only [eval_C] using h k⟩
      · obtain ⟨f, hf, hfe⟩ := ih left (Nat.lt_succ_iff.mp (hleft.trans_le hp))
        obtain ⟨g, hg, hge⟩ := ih right (Nat.lt_succ_iff.mp (hright.trans_le hp))
        refine ⟨C a * (X * (g - f)), ?_, ?_⟩
        · calc
            _ ≤ (X * (g - f)).natDegree := natDegree_C_mul_le _ _
            _ ≤ 1 + n := natDegree_mul_le_of_le natDegree_X_le
              (by simpa only [max_self] using natDegree_sub_le_of_le hg hf)
            _ = n + 1 := Nat.add_comm _ _
        · intro k
          rw [hstep k, hge k, hfe k]
          simp only [eval_mul, eval_sub, eval_C, eval_X, mul_assoc]
  intro path
  exact bounded (order path) path le_rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFReciprocalSimplex
