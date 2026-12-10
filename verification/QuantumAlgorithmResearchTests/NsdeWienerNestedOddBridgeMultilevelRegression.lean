module

public import QuantumAlgorithmResearch.NsdeWiener.NestedOddBridgeMultilevel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A strict consumer of the odd bridge split
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNestedOddBridgeMultilevelRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The generated physical child moments recover the coarse odd moment,
with the signed difference of the child bridge areas. The factors in the
child areas and odd moments are their Brownian standard deviations. -/
theorem physical_parent_odd_bridge_recovery (h p₀ p₁ p₂ q₀ q₁ q₂ : ℝ) :
    let d₁ := (1 / 4 : ℝ) * (Real.sqrt 15 * p₂ + q₁)
    let s₁ := (1 / 2 : ℝ) * (p₁ - Real.sqrt 3 * q₀)
    let s₂ := (1 / 4 : ℝ) * (p₂ - Real.sqrt 15 * q₁)
    let l₁ := (Real.sqrt 2 / 2) * (s₁ - d₁)
    let r₁ := (Real.sqrt 2 / 2) * (s₁ + d₁)
    let l₂ := (Real.sqrt 2 / 2) * (s₂ - q₂)
    let r₂ := (Real.sqrt 2 / 2) * (s₂ + q₂)
    let areaUnit := h * Real.sqrt h / (2 * Real.sqrt 3)
    let oddUnit := h ^ 2 * Real.sqrt h / (12 * Real.sqrt 5)
    let areaLeft := -(areaUnit * l₁)
    let areaRight := -(areaUnit * r₁)
    let oddLeft := -(oddUnit * l₂)
    let oddRight := -(oddUnit * r₂)
    oddLeft + oddRight + (h / 2) * (areaRight - areaLeft) =
      -(4 * Real.sqrt 2 * oddUnit * p₂) := by
  let d₁ := (1 / 4 : ℝ) * (Real.sqrt 15 * p₂ + q₁)
  let s₁ := (1 / 2 : ℝ) * (p₁ - Real.sqrt 3 * q₀)
  let s₂ := (1 / 4 : ℝ) * (p₂ - Real.sqrt 15 * q₁)
  let l₁ := (Real.sqrt 2 / 2) * (s₁ - d₁)
  let r₁ := (Real.sqrt 2 / 2) * (s₁ + d₁)
  let l₂ := (Real.sqrt 2 / 2) * (s₂ - q₂)
  let r₂ := (Real.sqrt 2 / 2) * (s₂ + q₂)
  let areaUnit := h * Real.sqrt h / (2 * Real.sqrt 3)
  let oddUnit := h ^ 2 * Real.sqrt h / (12 * Real.sqrt 5)
  have hResult := nested_odd_bridge_split_energy_and_inverse p₀ p₁ p₂ q₀ q₁ q₂
  have hParent : (1 / 4 : ℝ) *
      (Real.sqrt 15 * ((Real.sqrt 2 / 2) * (r₁ - l₁)) +
        (Real.sqrt 2 / 2) * (r₂ + l₂)) = p₂ := hResult.2.2.2.1
  let mixed := (r₂ + l₂) + Real.sqrt 15 * (r₁ - l₁)
  have hRow : (Real.sqrt 2 / 8) * mixed = p₂ := by
    calc
      _ = (1 / 4 : ℝ) * (Real.sqrt 15 * ((Real.sqrt 2 / 2) * (r₁ - l₁)) +
        (Real.sqrt 2 / 2) * (r₂ + l₂)) := by dsimp only [mixed]; ring
      _ = _ := hParent
  have hSquare₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hPhysical : mixed = 4 * Real.sqrt 2 * p₂ := by
    calc
      _ = ((Real.sqrt 2) ^ 2 / 2) * mixed := by rw [hSquare₂]; ring
      _ = (4 * Real.sqrt 2) * ((Real.sqrt 2 / 8) * mixed) := by ring
      _ = _ := by rw [hRow]
  have hSquare₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hNonzero₃ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hNonzero₅ : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hRoots : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
    simpa only [show (3 : ℝ) * 5 = 15 by norm_num] using
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 5
  have hScale₃ : (1 : ℝ) / (4 * Real.sqrt 3) = Real.sqrt 3 / 12 := by
    field_simp [hNonzero₃]
    nlinarith only [hSquare₃]
  have hRatio : (h / 2) * areaUnit = Real.sqrt 15 * oddUnit := by
    calc
      _ = (h ^ 2 * Real.sqrt h) * (1 / (4 * Real.sqrt 3)) := by
        dsimp only [areaUnit]
        field_simp [hNonzero₃]
        ring
      _ = (h ^ 2 * Real.sqrt h) * (Real.sqrt 3 / 12) := by rw [hScale₃]
      _ = _ := by
        dsimp only [oddUnit]
        rw [hRoots]
        field_simp [hNonzero₅]
  change -(oddUnit * l₂) + -(oddUnit * r₂) +
      (h / 2) * (-(areaUnit * r₁) - -(areaUnit * l₁)) =
    -(4 * Real.sqrt 2 * oddUnit * p₂)
  calc
    _ = -(oddUnit * (r₂ + l₂)) - ((h / 2) * areaUnit) * (r₁ - l₁) := by ring
    _ = -(oddUnit * mixed) := by rw [hRatio]; dsimp only [mixed]; ring
    _ = _ := by rw [hPhysical]; ring

end QuantumAlgorithmResearchTests.NsdeWienerNestedOddBridgeMultilevelRegression
