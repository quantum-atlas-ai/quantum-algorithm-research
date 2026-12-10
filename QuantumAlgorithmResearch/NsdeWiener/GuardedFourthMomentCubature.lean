module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Ring

/-!

# Sparse positive rules for finite Wiener residual moments

A finite positive rule can preserve its quartic features and a
separate sixth-moment budget while reducing its support.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

universe u

/-- A convex combination of finite feature vectors has a positive
representation on at most one more atom than the number of features.
All retained atoms come from the input grid. -/
public theorem sparse_guarded_feature_rule
    {I : Type*} [Fintype I] {K : Type} [Fintype K]
    (feature : I → K → ℝ) (prob : I → ℝ)
    (hProb : ∀ i, 0 ≤ prob i) (hMass : ∑ i, prob i = 1) :
    ∃ (J : Type) (_ : Fintype J) (atom : J → I) (weight : J → ℝ),
      Fintype.card J ≤ Fintype.card K + 1 ∧ (∀ j, 0 < weight j) ∧
        (∑ j, weight j) = 1 ∧
        ∀ k, (∑ j, weight j * feature (atom j) k) = ∑ i, prob i * feature i k := by
  classical
  let target : K → ℝ := ∑ i, prob i • feature i
  have ht : target ∈ convexHull ℝ (Set.range feature) :=
    (convex_convexHull ℝ (Set.range feature)).sum_mem
      (fun i _ => hProb i) hMass (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨J, hJ, v, w, hv, hind, hw, hsum, hmatch⟩ :=
    eq_pos_convex_span_of_mem_convexHull ht
  have hPreimage (j : J) : ∃ i, feature i = v j := hv ⟨j, rfl⟩
  let atom (j : J) : I := Classical.choose (hPreimage j)
  have hAtom (j : J) : feature (atom j) = v j := Classical.choose_spec (hPreimage j)
  have hDim : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ Fintype.card K := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (vectorSpan ℝ (Set.range v))
  refine ⟨J, hJ, atom, w, hind.card_le_finrank_succ.trans (Nat.add_le_add_right hDim 1),
    hw, hsum, ?_⟩
  intro k
  calc
    (∑ j, w j * feature (atom j) k) = ∑ j, w j * v j k :=
      Finset.sum_congr rfl (fun j _ => by rw [hAtom j])
    _ = ∑ i, prob i * feature i k := by
      simpa only [target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hmatch k

/-- Matching the stored features matches every linear combination of
them, including readout polynomials expressed in the monomial basis. -/
public theorem guarded_feature_test_eq
    {I J : Type u} {K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (prob : I → ℝ) (weight : J → ℝ) (f : I → K → ℝ) (g : J → K → ℝ)
    (coef : K → ℝ)
    (hMatch : ∀ k, (∑ j, weight j * g j k) = ∑ i, prob i * f i k) :
    (∑ j, weight j * (∑ k, coef k * g j k)) =
      ∑ i, prob i * (∑ k, coef k * f i k) := by
  have hExpand {A : Type u} [Fintype A] (p : A → ℝ) (eval : A → K → ℝ) :
      (∑ a, p a * (∑ k, coef k * eval a k)) =
        ∑ k, coef k * (∑ a, p a * eval a k) := by
    calc
      _ = ∑ a, ∑ k, coef k * (p a * eval a k) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
  rw [hExpand weight g, hExpand prob f]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => coef k * x) (hMatch k))

private theorem guarded_centered_square_sum
    {I : Type*} [Fintype I] (p e : I → ℝ) (x : ℝ)
    (hMass : ∑ i, p i = 1) (hMean : ∑ i, p i * e i = 0) :
    (∑ i, p i * (x + e i) ^ 2) = x ^ 2 + ∑ i, p i * e i ^ 2 := by
  calc
    _ = ∑ i, (x ^ 2 * p i + (2 * x) * (p i * e i) + p i * e i ^ 2) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        hMass, hMean, mul_one, mul_zero, add_zero]

/-- The mixed fourth moment of two independently and unbiasedly
rounded coordinates changes only through their two second moments.
There is no term linear in either rounding error. -/
public theorem guarded_independent_rounding_mixed_fourth
    {I J : Type*} [Fintype I] [Fintype J] (p e : I → ℝ) (q f : J → ℝ) (x y : ℝ)
    (hMassP : ∑ i, p i = 1) (hMeanP : ∑ i, p i * e i = 0)
    (hMassQ : ∑ j, q j = 1) (hMeanQ : ∑ j, q j * f j = 0) :
    let s := ∑ i, p i * e i ^ 2
    let t := ∑ j, q j * f j ^ 2
    (∑ i, ∑ j, (p i * q j) * ((x + e i) ^ 2 * (y + f j) ^ 2)) - x ^ 2 * y ^ 2 =
      y ^ 2 * s + x ^ 2 * t + s * t := by
  have hProduct :
      (∑ i, ∑ j, (p i * q j) * ((x + e i) ^ 2 * (y + f j) ^ 2)) =
        (∑ i, p i * (x + e i) ^ 2) * (∑ j, q j * (y + f j) ^ 2) := by
    rw [Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by ring))
  dsimp only
  rw [hProduct, guarded_centered_square_sum p e x hMassP hMeanP,
    guarded_centered_square_sum q f y hMassQ hMeanQ]
  ring

end QuantumAlgorithmResearch.NsdeWiener
