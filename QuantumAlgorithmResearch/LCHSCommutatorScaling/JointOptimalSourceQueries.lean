module

public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.InputHybrid

import Mathlib.Tactic.NormNum

@[expose] public section

/-!

# Expected source-query cost in a finite adaptive protocol
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open scoped BigOperators Classical ComplexOrder

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries

/-- The sum of actual source-query counts weighted by the baseline path masses.
It is the expected number of source queries when the initial trace is one. -/
noncomputable def expectedSourceQueries {D R : ℕ}
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (ρ : Operator D) : ℝ :=
  ∑ p : Path P, ((pathCharge P p).1 : ℝ) * (Matrix.trace (pathMap O S P p ρ)).re

/-- A local source-channel bound on positive subnormalized states bounds the
finite adaptive record distance by the expected baseline source-query count.
The syntax can stop after different numbers of calls on different records. -/
theorem recordDistance_le_expectedSourceQueries {D R : ℕ}
    (O O₀ : Bool → QuantumChannel D D) (S : ℝ → Fin R) (δ : ℝ)
    (hlocal : ∀ mode (X : Operator D), X.PosSemidef →
      Matrix.traceNorm ((O mode).map X - (O₀ mode).map X) / 2 ≤ δ * (Matrix.trace X).re)
    (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    recordDistance O O₀ S P ρ ρ ≤ δ * expectedSourceQueries O₀ S P ρ := by
  induction P generalizing ρ with
  | halt =>
    simp [recordDistance, expectedSourceQueries, pathMap, pathCharge]
  | query mode next ih =>
    let ρ₁ := (O mode).map ρ
    let ρ₀ := (O₀ mode).map ρ
    have hρ₁ : ρ₁.PosSemidef := (O mode).completelyPositive.positive hρ
    have hρ₀ : ρ₀.PosSemidef := (O₀ mode).completelyPositive.positive hρ
    have htrace : (Matrix.trace ρ₀).re = (Matrix.trace ρ).re :=
      congrArg Complex.re ((O₀ mode).tracePreserving ρ)
    have hcost : expectedSourceQueries O₀ S (.query mode next) ρ =
        (Matrix.trace ρ).re + expectedSourceQueries O₀ S next ρ₀ := by
      unfold expectedSourceQueries
      change (∑ p : Path next, (((pathCharge next p).1 + 1 : ℕ) : ℝ) *
        (Matrix.trace (pathMap O₀ S next p ρ₀)).re) = _
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
      rw [path_mass_total, htrace, add_comm]
    have htriangle : recordDistance O O₀ S next ρ₁ ρ₀ ≤
        recordDistance O O S next ρ₁ ρ₀ + recordDistance O O₀ S next ρ₀ ρ₀ := by
      unfold recordDistance
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun _ _ => abs_sub_le _ _ _)) (by norm_num)
    have hstep : recordDistance O O S next ρ₁ ρ₀ ≤ δ * (Matrix.trace ρ).re := by
      exact (div_le_div_of_nonneg_right
        (full_record_contraction O S next ρ₁ ρ₀ hρ₁ hρ₀) (by norm_num)).trans
        (hlocal mode ρ hρ)
    rw [hcost, mul_add]
    change recordDistance O O₀ S next ρ₁ ρ₀ ≤ _
    exact htriangle.trans (add_le_add hstep (ih ρ₀ hρ₀))
  | @measure n I next ih =>
    unfold recordDistance expectedSourceQueries
    change
      (∑ p : (o : Fin n) × Path (next o),
        |(Matrix.trace (pathMap O S (next p.1) p.2 (I.branch p.1 ρ))).re -
          (Matrix.trace (pathMap O₀ S (next p.1) p.2 (I.branch p.1 ρ))).re|) / 2 ≤
      δ * ∑ p : (o : Fin n) × Path (next o), ((pathCharge (next p.1) p.2).1 : ℝ) *
        (Matrix.trace (pathMap O₀ S (next p.1) p.2 (I.branch p.1 ρ))).re
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum (fun o _ => ih o (I.branch o ρ) ((I.cp o).positive hρ))
  | support a next ih =>
    let I := selector (D := D) (S a)
    unfold recordDistance expectedSourceQueries
    change
      (∑ p : (o : Fin R) × Path (next o),
        |(Matrix.trace (pathMap O S (next p.1) p.2 (I.branch p.1 ρ))).re -
          (Matrix.trace (pathMap O₀ S (next p.1) p.2 (I.branch p.1 ρ))).re|) / 2 ≤
      δ * ∑ p : (o : Fin R) × Path (next o), ((pathCharge (next p.1) p.2).1 : ℝ) *
        (Matrix.trace (pathMap O₀ S (next p.1) p.2 (I.branch p.1 ρ))).re
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum (fun o _ => ih o (I.branch o ρ) ((I.cp o).positive hρ))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries
