import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-!
# Distance between finite collections of paired unnormalized states

The list retains multiplicities, and its element type may include arbitrary record
metadata. Both collections use the same Boolean event on those records. No
normalization is imposed on individual states; the event bound requires only that
each collection have total mass one.

All norms below are Hilbert norms through `toEuclidean_fromVec`. In particular,
the supremum norm on the bare amplitude function is never used. The constant-one
event bound follows from the half-L1 bound for equal total masses and finite-sum
Cauchy--Schwarz. These statements concern finite paired collections only.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

variable {I : Type*} [Fintype I] [DecidableEq I] {α : Type*}

private theorem pair_mass_eq_hilbert_sq (w : Qatlib.Foundations.PureStateMath.QState I) :
    branchMass w = ‖toEuclidean_fromVec w‖ ^ 2 := by
  rw [norm_toEuclidean_fromVec_sq]
  rfl

private theorem pair_toEuclidean_sub (a b : Qatlib.Foundations.PureStateMath.QState I) :
    toEuclidean_fromVec (a - b) = toEuclidean_fromVec a - toEuclidean_fromVec b := by
  simp only [toEuclidean_fromVec, WithLp.toLp_sub]

private theorem pair_mass_sub (a b : Qatlib.Foundations.PureStateMath.QState I) :
    branchMass (a - b) = branchMass a + branchMass b - 2 * (Qatlib.Foundations.PureStateMath.Inner a b).re := by
  rw [pair_mass_eq_hilbert_sq, pair_toEuclidean_sub, norm_sub_sq (𝕜 := ℂ),
    inner_euclidean_fromVec, ← pair_mass_eq_hilbert_sq, ← pair_mass_eq_hilbert_sq]
  change branchMass a - 2 * (Qatlib.Foundations.PureStateMath.Inner a b).re + branchMass b = _
  ring

/-- Exact distance identity for a list of paired unnormalized states, with every
occurrence in the list counted separately. -/
theorem poisson_pair_distance_identity (xs : List α) (u v : α → Qatlib.Foundations.PureStateMath.QState I) :
    (xs.map (fun x => branchMass (u x - v x))).sum =
      (xs.map (fun x => branchMass (u x))).sum +
        (xs.map (fun x => branchMass (v x))).sum -
          2 * ((xs.map (fun x => Qatlib.Foundations.PureStateMath.Inner (u x) (v x))).sum).re := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      rw [pair_mass_sub, ih]
      ring

private theorem pair_list_sum_sub (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

private theorem pair_list_abs_sum_le (xs : List α) (f : α → ℝ) :
    |(xs.map f).sum| ≤ (xs.map (fun x => |f x|)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

private theorem pair_event_half_l1 (xs : List α) (d : α → ℝ) (pick : α → Bool)
    (hz : (xs.map d).sum = 0) :
    2 * |(xs.map (fun x => if pick x then d x else 0)).sum| ≤
      (xs.map (fun x => |d x|)).sum := by
  have hsign :
      (xs.map (fun x => if pick x then d x else -d x)).sum =
        2 * (xs.map (fun x => if pick x then d x else 0)).sum - (xs.map d).sum := by
    clear hz
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        cases pick x <;> simp <;> ring
  have hab := pair_list_abs_sum_le xs (fun x => if pick x then d x else -d x)
  have hpoint (x : α) : |if pick x then d x else -d x| = |d x| := by
    cases pick x <;> simp
  simp_rw [hpoint] at hab
  calc
    2 * |(xs.map (fun x => if pick x then d x else 0)).sum| =
        |2 * (xs.map (fun x => if pick x then d x else 0)).sum| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = |(xs.map (fun x => if pick x then d x else -d x)).sum| := by
      rw [hsign, hz, sub_zero]
    _ ≤ (xs.map (fun x => |d x|)).sum := hab

private theorem pair_list_cauchy (xs : List α) (r f g : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfg : ∀ x, r x ^ 2 ≤ f x * g x) :
    (xs.map r).sum ^ 2 ≤ (xs.map f).sum * (xs.map g).sum := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin xs.length))
    (r := fun k => r xs[k.val]) (f := fun k => f xs[k.val])
    (g := fun k => g xs[k.val])
    (fun k _ => hf xs[k.val]) (fun k _ => hg xs[k.val])
    (fun k _ => hfg xs[k.val])
  simpa only [Fin.sum_univ_fun_getElem xs r,
    Fin.sum_univ_fun_getElem xs f, Fin.sum_univ_fun_getElem xs g] using h

private theorem pair_mass_difference_sq (a b : Qatlib.Foundations.PureStateMath.QState I) :
    (branchMass a - branchMass b) ^ 2 ≤
      branchMass (a - b) * (2 * (branchMass a + branchMass b)) := by
  have hreverse :
      |‖toEuclidean_fromVec a‖ - ‖toEuclidean_fromVec b‖| ≤
        ‖toEuclidean_fromVec (a - b)‖ := by
    rw [pair_toEuclidean_sub]
    exact abs_norm_sub_norm_le _ _
  have hreverse_sq :
      (‖toEuclidean_fromVec a‖ - ‖toEuclidean_fromVec b‖) ^ 2 ≤
        ‖toEuclidean_fromVec (a - b)‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hreverse
    simpa only [sq_abs] using h
  have hsum_sq :
      (‖toEuclidean_fromVec a‖ + ‖toEuclidean_fromVec b‖) ^ 2 ≤
        2 * (‖toEuclidean_fromVec a‖ ^ 2 + ‖toEuclidean_fromVec b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖toEuclidean_fromVec a‖ - ‖toEuclidean_fromVec b‖)]
  calc
    (branchMass a - branchMass b) ^ 2 =
        (‖toEuclidean_fromVec a‖ - ‖toEuclidean_fromVec b‖) ^ 2 *
          (‖toEuclidean_fromVec a‖ + ‖toEuclidean_fromVec b‖) ^ 2 := by
      rw [pair_mass_eq_hilbert_sq, pair_mass_eq_hilbert_sq]
      ring
    _ ≤ ‖toEuclidean_fromVec (a - b)‖ ^ 2 *
        (2 * (‖toEuclidean_fromVec a‖ ^ 2 + ‖toEuclidean_fromVec b‖ ^ 2)) :=
      mul_le_mul hreverse_sq hsum_sq (sq_nonneg _) (sq_nonneg _)
    _ = branchMass (a - b) * (2 * (branchMass a + branchMass b)) := by
      rw [pair_mass_eq_hilbert_sq, pair_mass_eq_hilbert_sq, pair_mass_eq_hilbert_sq]

/-- A common event on two paired collections of total mass one differs by at
most their Hilbert distance, with constant one. There is no hypothesis on the
metadata type, no removal of duplicate records, and no normalization of leaves. -/
theorem poisson_pair_event_distance (xs : List α) (u v : α → Qatlib.Foundations.PureStateMath.QState I)
    (pick : α → Bool)
    (hu : (xs.map (fun x => branchMass (u x))).sum = 1)
    (hv : (xs.map (fun x => branchMass (v x))).sum = 1) :
    |(xs.map (fun x => if pick x then branchMass (u x) else 0)).sum -
        (xs.map (fun x => if pick x then branchMass (v x) else 0)).sum| ≤
      Real.sqrt ((xs.map (fun x => branchMass (u x - v x))).sum) := by
  have hz : (xs.map (fun x => branchMass (u x) - branchMass (v x))).sum = 0 := by
    rw [pair_list_sum_sub, hu, hv, sub_self]
  have hevent := pair_event_half_l1 xs
    (fun x => branchMass (u x) - branchMass (v x)) pick hz
  have hevent_eq :
      (xs.map (fun x => if pick x then branchMass (u x) - branchMass (v x) else 0)).sum =
        (xs.map (fun x => if pick x then branchMass (u x) else 0)).sum -
          (xs.map (fun x => if pick x then branchMass (v x) else 0)).sum := by
    have hpoint :
        (fun x => if pick x then branchMass (u x) - branchMass (v x) else 0) =
          (fun x => (if pick x then branchMass (u x) else 0) -
            (if pick x then branchMass (v x) else 0)) := by
      funext x
      cases pick x <;> simp
    rw [hpoint, pair_list_sum_sub]
  rw [hevent_eq] at hevent
  have hcauchy := pair_list_cauchy xs
    (fun x => |branchMass (u x) - branchMass (v x)|)
    (fun x => branchMass (u x - v x))
    (fun x => 2 * (branchMass (u x) + branchMass (v x)))
    (fun x => branchMass_nonneg _)
    (fun x => mul_nonneg (by norm_num) (add_nonneg (branchMass_nonneg _) (branchMass_nonneg _)))
    (fun x => by simpa only [sq_abs] using pair_mass_difference_sq (u x) (v x))
  rw [List.sum_map_mul_left, List.sum_map_add, hu, hv] at hcauchy
  norm_num at hcauchy
  have hnonneg : 0 ≤ (xs.map (fun x => |branchMass (u x) - branchMass (v x)|)).sum :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)).trans hevent
  have hsquare := (sq_le_sq₀
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)) hnonneg).2 hevent
  apply Real.abs_le_sqrt
  nlinarith [sq_abs
    ((xs.map (fun x => if pick x then branchMass (u x) else 0)).sum -
      (xs.map (fun x => if pick x then branchMass (v x) else 0)).sum)]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
