module

public import QuantumAlgorithmResearch.NsdeWiener.NestedBridgeMultilevel

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers for paired bridge and weak mean records
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNestedBridgeMultilevelRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- The standardized split recovers the physical two-half increment
and the integrated parent bridge, including the increment correction
that comes from the midpoint. -/
theorem physical_parent_bridge_recovery (h p b v t : ℝ) :
    let d := (Real.sqrt 3 * b + v) / 2
    let s := (b - Real.sqrt 3 * v) / 2
    let z₁ := (Real.sqrt 2 / 2) * (p + d)
    let z₂ := (Real.sqrt 2 / 2) * (p - d)
    let a₁ := (Real.sqrt 2 / 2) * (s + t)
    let a₂ := (Real.sqrt 2 / 2) * (s - t)
    let delta₁ := Real.sqrt h * z₁
    let delta₂ := Real.sqrt h * z₂
    let j₁ := h * Real.sqrt h * a₁ / (2 * Real.sqrt 3)
    let j₂ := h * Real.sqrt h * a₂ / (2 * Real.sqrt 3)
    delta₁ + delta₂ = Real.sqrt 2 * Real.sqrt h * p ∧
      j₁ + j₂ + (h / 2) * (delta₁ - delta₂) =
        h * Real.sqrt h * Real.sqrt 2 * b / Real.sqrt 3 := by
  let d := (Real.sqrt 3 * b + v) / 2
  let s := (b - Real.sqrt 3 * v) / 2
  let z₁ := (Real.sqrt 2 / 2) * (p + d)
  let z₂ := (Real.sqrt 2 / 2) * (p - d)
  let a₁ := (Real.sqrt 2 / 2) * (s + t)
  let a₂ := (Real.sqrt 2 / 2) * (s - t)
  have hResult := nested_bridge_split_energy_and_parent p b v t
  have hParentZ : (Real.sqrt 2 / 2) * (z₁ + z₂) = p := hResult.2.1
  have hParentA :
      (Real.sqrt 3 * ((Real.sqrt 2 / 2) * (z₁ - z₂)) +
        (Real.sqrt 2 / 2) * (a₁ + a₂)) / 2 = b := hResult.2.2
  have hs₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₃ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hZ : z₁ + z₂ = Real.sqrt 2 * p := by
    calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * (z₁ + z₂) := by rw [hs₂]; ring
      _ = Real.sqrt 2 * ((Real.sqrt 2 / 2) * (z₁ + z₂)) := by ring
      _ = _ := by rw [hParentZ]
  let aSum := Real.sqrt 3 * (z₁ - z₂) + a₁ + a₂
  have hRow : (Real.sqrt 2 / 4) * aSum = b := by
    calc
      _ = (Real.sqrt 3 * ((Real.sqrt 2 / 2) * (z₁ - z₂)) +
        (Real.sqrt 2 / 2) * (a₁ + a₂)) / 2 := by dsimp only [aSum]; ring
      _ = _ := hParentA
  have hA : aSum = 2 * Real.sqrt 2 * b := by
    calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * aSum := by rw [hs₂]; ring
      _ = (2 * Real.sqrt 2) * ((Real.sqrt 2 / 4) * aSum) := by ring
      _ = _ := by rw [hRow]
  change Real.sqrt h * z₁ + Real.sqrt h * z₂ = Real.sqrt 2 * Real.sqrt h * p ∧
    h * Real.sqrt h * a₁ / (2 * Real.sqrt 3) + h * Real.sqrt h * a₂ / (2 * Real.sqrt 3) +
      (h / 2) * (Real.sqrt h * z₁ - Real.sqrt h * z₂) =
    h * Real.sqrt h * Real.sqrt 2 * b / Real.sqrt 3
  constructor
  · calc
      _ = Real.sqrt h * (z₁ + z₂) := by ring
      _ = _ := by rw [hZ]; ring
  · calc
      _ = h * Real.sqrt h * aSum / (2 * Real.sqrt 3) := by
        dsimp only [aSum]
        field_simp [hs₃]
        ring
      _ = _ := by rw [hA]; field_simp [hs₃]

/-- Adding the correction back to the actual ancestor mean returns
the fine mean with two fresh binary detail labels of equal weight. -/
theorem two_detail_labels_cancel_the_coarse_mean
    {I : Type*} [Fintype I]
    (w : I → ℝ) (fine : I × (Fin 2 × Fin 2) → ℝ) (coarse : I → ℝ) :
    (∑ i, w i * coarse i) +
      (∑ ij : I × (Fin 2 × Fin 2), (w ij.1 * (1 / 4)) * (fine ij - coarse ij.1)) =
      ∑ ij : I × (Fin 2 × Fin 2), (w ij.1 * (1 / 4)) * fine ij := by
  let fresh (_ : Fin 2 × Fin 2) : ℝ := 1 / 4
  have hMass : ∑ i, fresh i = 1 := by
    rw [Fintype.sum_prod_type]
    norm_num [fresh, Fin.sum_univ_two]
  have hCorrection := nested_record_mean_sub w fresh fine coarse hMass
  simp only [fresh] at hCorrection
  linarith only [hCorrection]

end QuantumAlgorithmResearchTests.NsdeWienerNestedBridgeMultilevelRegression
