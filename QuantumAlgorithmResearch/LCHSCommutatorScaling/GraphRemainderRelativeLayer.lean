module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

public section

/-!

# Exact prefix transport and the affine defect of a palindromic layer word
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

/-- The sum of the brackets of earlier and later layers in an ordered word.
This is the affine coefficient of its left logarithmic derivative. -/
def orderedLayerBracket {L : Type*} [LieRing L] : List L → L
  | [] => 0
  | X :: xs => ⁅X, xs.sum⁆ + orderedLayerBracket xs

private theorem orderedLayerBracket_append {L : Type*} [LieRing L] (xs ys : List L) :
    orderedLayerBracket (xs ++ ys) =
      orderedLayerBracket xs + orderedLayerBracket ys + ⁅xs.sum, ys.sum⁆ := by
  induction xs with
  | nil => simp [orderedLayerBracket]
  | cons x xs ih =>
      simp only [List.cons_append, orderedLayerBracket, List.sum_append, List.sum_cons, ih,
        lie_add, add_lie]
      abel

private theorem orderedLayerBracket_reverse {L : Type*} [LieRing L] (xs : List L) :
    orderedLayerBracket xs.reverse = -orderedLayerBracket xs := by
  induction xs with
  | nil => simp [orderedLayerBracket]
  | cons x xs ih =>
      rw [List.reverse_cons, orderedLayerBracket_append, ih, List.sum_reverse]
      have hskew : ⁅xs.sum, x⁆ = -⁅x, xs.sum⁆ := (lie_skew xs.sum x).symm
      simp only [orderedLayerBracket, List.sum_cons, List.sum_nil, add_zero, lie_zero, hskew]
      abel

/-- A palindromic word formed by appending the reverse of its first half
has zero ordered bracket sum, even when different layers do not commute. -/
theorem orderedLayerBracket_palindrome {L : Type*} [LieRing L] (xs : List L) :
    orderedLayerBracket (xs ++ xs.reverse) = 0 := by
  rw [orderedLayerBracket_append, orderedLayerBracket_reverse, List.sum_reverse, lie_self,
    add_neg_cancel, add_zero]

/-- A list of local right-relative replacements, each conjugated by the
preceding exact factors. Each list entry is an exact and implemented pair. -/
@[expose] def prefixRelativeFactors {G : Type*} [Group G] : G → List (G × G) → List G
  | _, [] => []
  | p, (U, V) :: xs => (p * V * U⁻¹ * p⁻¹) :: prefixRelativeFactors (p * U) xs

/-- The relative product of all implemented factors is the ordered product
of local right-relative replacements transported by exact prefixes. -/
theorem prefixRelativeFactors_prod {G : Type*} [Group G]
    (p : G) (xs : List (G × G)) :
    (prefixRelativeFactors p xs).prod =
      p * (xs.map Prod.snd).prod * ((xs.map Prod.fst).prod)⁻¹ * p⁻¹ := by
  induction xs generalizing p with
  | nil => simp [prefixRelativeFactors]
  | cons entry xs ih =>
      rcases entry with ⟨U, V⟩
      simp only [prefixRelativeFactors, List.prod_cons, List.map_cons, ih]
      group

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder
