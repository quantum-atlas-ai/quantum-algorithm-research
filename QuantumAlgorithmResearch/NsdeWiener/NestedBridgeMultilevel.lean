module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Nested innovations and finite level corrections

The Brownian increment and integrated bridge coordinates split
orthogonally. Reusing the stored ancestor labels gives the exact
finite marginal identity needed by the weak multilevel estimate.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

private theorem haar_pair_identities (p d : ℝ) :
    let z₁ := (Real.sqrt 2 / 2) * (p + d)
    let z₂ := (Real.sqrt 2 / 2) * (p - d)
    z₁ ^ 2 + z₂ ^ 2 = p ^ 2 + d ^ 2 ∧
      (Real.sqrt 2 / 2) * (z₁ + z₂) = p ∧
      (Real.sqrt 2 / 2) * (z₁ - z₂) = d := by
  dsimp only
  have h₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * (p ^ 2 + d ^ 2) := by ring
      _ = _ := by rw [h₂]; ring
  · calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * p := by ring
      _ = _ := by rw [h₂]; ring
  · calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * d := by ring
      _ = _ := by rw [h₂]; ring

/-- Splitting a parent increment and bridge area with two fresh
coordinates preserves their joint Euclidean energy and recovers both
parent coordinates from the child increments and areas. -/
public theorem nested_bridge_split_energy_and_parent
    (p b v t : ℝ) :
    let d := (Real.sqrt 3 * b + v) / 2
    let s := (b - Real.sqrt 3 * v) / 2
    let z₁ := (Real.sqrt 2 / 2) * (p + d)
    let z₂ := (Real.sqrt 2 / 2) * (p - d)
    let a₁ := (Real.sqrt 2 / 2) * (s + t)
    let a₂ := (Real.sqrt 2 / 2) * (s - t)
    (z₁ ^ 2 + z₂ ^ 2) + (a₁ ^ 2 + a₂ ^ 2) = p ^ 2 + b ^ 2 + v ^ 2 + t ^ 2 ∧
      (Real.sqrt 2 / 2) * (z₁ + z₂) = p ∧
      (Real.sqrt 3 * ((Real.sqrt 2 / 2) * (z₁ - z₂)) +
        (Real.sqrt 2 / 2) * (a₁ + a₂)) / 2 = b := by
  let d := (Real.sqrt 3 * b + v) / 2
  let s := (b - Real.sqrt 3 * v) / 2
  let z₁ := (Real.sqrt 2 / 2) * (p + d)
  let z₂ := (Real.sqrt 2 / 2) * (p - d)
  let a₁ := (Real.sqrt 2 / 2) * (s + t)
  let a₂ := (Real.sqrt 2 / 2) * (s - t)
  change (z₁ ^ 2 + z₂ ^ 2) + (a₁ ^ 2 + a₂ ^ 2) = p ^ 2 + b ^ 2 + v ^ 2 + t ^ 2 ∧
    (Real.sqrt 2 / 2) * (z₁ + z₂) = p ∧
    (Real.sqrt 3 * ((Real.sqrt 2 / 2) * (z₁ - z₂)) +
      (Real.sqrt 2 / 2) * (a₁ + a₂)) / 2 = b
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hEnergy : d ^ 2 + s ^ 2 = b ^ 2 + v ^ 2 := by
    calc
      _ = (((Real.sqrt 3) ^ 2 + 1) / 4) * (b ^ 2 + v ^ 2) := by dsimp only [d, s]; ring
      _ = _ := by rw [h₃]; ring
  have hParent : (Real.sqrt 3 * d + s) / 2 = b := by
    calc
      _ = (((Real.sqrt 3) ^ 2 + 1) / 4) * b := by dsimp only [d, s]; ring
      _ = _ := by rw [h₃]; ring
  have hz : z₁ ^ 2 + z₂ ^ 2 = p ^ 2 + d ^ 2 ∧
      (Real.sqrt 2 / 2) * (z₁ + z₂) = p ∧ (Real.sqrt 2 / 2) * (z₁ - z₂) = d :=
    haar_pair_identities p d
  have ha : a₁ ^ 2 + a₂ ^ 2 = s ^ 2 + t ^ 2 ∧
      (Real.sqrt 2 / 2) * (a₁ + a₂) = s ∧ (Real.sqrt 2 / 2) * (a₁ - a₂) = t :=
    haar_pair_identities s t
  refine ⟨?_, hz.2.1, ?_⟩
  · calc
      _ = p ^ 2 + (d ^ 2 + s ^ 2) + t ^ 2 := by rw [hz.1, ha.1]; ring
      _ = _ := by rw [hEnergy]; ring
  · rw [hz.2.2, ha.2.1]
    exact hParent

/-- Reusing ancestor labels in a finite pair makes the expected
correction equal to the standalone fine mean minus the standalone
coarse mean. The fresh weights have exactly unit mass. -/
public theorem nested_record_mean_sub
    {I J : Type*} [Fintype I] [Fintype J]
    (ancestor : I → ℝ) (fresh : J → ℝ) (fine : I × J → ℝ) (coarse : I → ℝ)
    (hFresh : ∑ j, fresh j = 1) :
    (∑ ij : I × J, (ancestor ij.1 * fresh ij.2) * (fine ij - coarse ij.1)) =
      (∑ ij : I × J, (ancestor ij.1 * fresh ij.2) * fine ij) - ∑ i, ancestor i * coarse i := by
  have hCoarse : (∑ ij : I × J, (ancestor ij.1 * fresh ij.2) * coarse ij.1) =
      ∑ i, ancestor i * coarse i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, (ancestor i * coarse i) * fresh j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.mul_sum, hFresh, mul_one]
  simp only [mul_sub, Finset.sum_sub_distrib, hCoarse]

end QuantumAlgorithmResearch.NsdeWiener
