module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Nested odd bridge coordinates

A dyadic Brownian split with increment, bridge area and centered time moment
uses three detail coordinates. The split preserves Euclidean energy and the
coarse coordinates can be recovered from the six child coordinates.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

private theorem normalized_pair_identities (r c p q : ℝ)
    (hNorm : r ^ 2 * (c ^ 2 + 1) = 1) :
    let d := r * (c * p + q)
    let s := r * (p - c * q)
    d ^ 2 + s ^ 2 = p ^ 2 + q ^ 2 ∧ r * (c * d + s) = p ∧ r * (d - c * s) = q := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (r ^ 2 * (c ^ 2 + 1)) * (p ^ 2 + q ^ 2) := by ring
      _ = _ := by rw [hNorm, one_mul]
  · calc
      _ = (r ^ 2 * (c ^ 2 + 1)) * p := by ring
      _ = _ := by rw [hNorm, one_mul]
  · calc
      _ = (r ^ 2 * (c ^ 2 + 1)) * q := by ring
      _ = _ := by rw [hNorm, one_mul]

private theorem haar_identities (s d : ℝ) :
    let l := (Real.sqrt 2 / 2) * (s - d)
    let r := (Real.sqrt 2 / 2) * (s + d)
    l ^ 2 + r ^ 2 = s ^ 2 + d ^ 2 ∧
      (Real.sqrt 2 / 2) * (r + l) = s ∧ (Real.sqrt 2 / 2) * (r - l) = d := by
  have hSquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hNorm : (Real.sqrt 2 / 2) ^ 2 * ((1 : ℝ) ^ 2 + 1) = 1 := by
    rw [div_pow, hSquare]
    norm_num
  dsimp only
  simpa only [one_mul, add_comm] using normalized_pair_identities (Real.sqrt 2 / 2) 1 s d hNorm

/-- The inverse dyadic Legendre transform preserves the energy of the three
parent and three detail coordinates. Applying the forward transform to its
children recovers all six inputs, including the parent's odd bridge moment. -/
public theorem nested_odd_bridge_split_energy_and_inverse
    (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ) :
    let d₀ := (1 / 2 : ℝ) * (Real.sqrt 3 * p₁ + q₀)
    let s₁ := (1 / 2 : ℝ) * (p₁ - Real.sqrt 3 * q₀)
    let d₁ := (1 / 4 : ℝ) * (Real.sqrt 15 * p₂ + q₁)
    let s₂ := (1 / 4 : ℝ) * (p₂ - Real.sqrt 15 * q₁)
    let l₀ := (Real.sqrt 2 / 2) * (p₀ - d₀)
    let r₀ := (Real.sqrt 2 / 2) * (p₀ + d₀)
    let l₁ := (Real.sqrt 2 / 2) * (s₁ - d₁)
    let r₁ := (Real.sqrt 2 / 2) * (s₁ + d₁)
    let l₂ := (Real.sqrt 2 / 2) * (s₂ - q₂)
    let r₂ := (Real.sqrt 2 / 2) * (s₂ + q₂)
    let aᵢ := (Real.sqrt 2 / 2) * (r₁ + l₁)
    let aₒ := (Real.sqrt 2 / 2) * (r₂ + l₂)
    let bᵢ := (Real.sqrt 2 / 2) * (r₀ - l₀)
    let bₒ := (Real.sqrt 2 / 2) * (r₁ - l₁)
    (l₀ ^ 2 + r₀ ^ 2) + (l₁ ^ 2 + r₁ ^ 2) + (l₂ ^ 2 + r₂ ^ 2) =
      p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 ∧
    (Real.sqrt 2 / 2) * (r₀ + l₀) = p₀ ∧
    (1 / 2 : ℝ) * (Real.sqrt 3 * bᵢ + aᵢ) = p₁ ∧
    (1 / 4 : ℝ) * (Real.sqrt 15 * bₒ + aₒ) = p₂ ∧
    (1 / 2 : ℝ) * (bᵢ - Real.sqrt 3 * aᵢ) = q₀ ∧
    (1 / 4 : ℝ) * (bₒ - Real.sqrt 15 * aₒ) = q₁ ∧
    (Real.sqrt 2 / 2) * (r₂ - l₂) = q₂ := by
  let d₀ := (1 / 2 : ℝ) * (Real.sqrt 3 * p₁ + q₀)
  let s₁ := (1 / 2 : ℝ) * (p₁ - Real.sqrt 3 * q₀)
  let d₁ := (1 / 4 : ℝ) * (Real.sqrt 15 * p₂ + q₁)
  let s₂ := (1 / 4 : ℝ) * (p₂ - Real.sqrt 15 * q₁)
  let l₀ := (Real.sqrt 2 / 2) * (p₀ - d₀)
  let r₀ := (Real.sqrt 2 / 2) * (p₀ + d₀)
  let l₁ := (Real.sqrt 2 / 2) * (s₁ - d₁)
  let r₁ := (Real.sqrt 2 / 2) * (s₁ + d₁)
  let l₂ := (Real.sqrt 2 / 2) * (s₂ - q₂)
  let r₂ := (Real.sqrt 2 / 2) * (s₂ + q₂)
  have hThree : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hFifteen : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hNormThree : (1 / 2 : ℝ) ^ 2 * ((Real.sqrt 3) ^ 2 + 1) = 1 := by
    rw [hThree]
    norm_num
  have hNormFifteen : (1 / 4 : ℝ) ^ 2 * ((Real.sqrt 15) ^ 2 + 1) = 1 := by
    rw [hFifteen]
    norm_num
  have hMix₀ : d₀ ^ 2 + s₁ ^ 2 = p₁ ^ 2 + q₀ ^ 2 ∧
      (1 / 2 : ℝ) * (Real.sqrt 3 * d₀ + s₁) = p₁ ∧
      (1 / 2 : ℝ) * (d₀ - Real.sqrt 3 * s₁) = q₀ :=
    normalized_pair_identities (1 / 2) (Real.sqrt 3) p₁ q₀ hNormThree
  have hMix₁ : d₁ ^ 2 + s₂ ^ 2 = p₂ ^ 2 + q₁ ^ 2 ∧
      (1 / 4 : ℝ) * (Real.sqrt 15 * d₁ + s₂) = p₂ ∧
      (1 / 4 : ℝ) * (d₁ - Real.sqrt 15 * s₂) = q₁ :=
    normalized_pair_identities (1 / 4) (Real.sqrt 15) p₂ q₁ hNormFifteen
  have hHaar₀ : l₀ ^ 2 + r₀ ^ 2 = p₀ ^ 2 + d₀ ^ 2 ∧
      (Real.sqrt 2 / 2) * (r₀ + l₀) = p₀ ∧ (Real.sqrt 2 / 2) * (r₀ - l₀) = d₀ :=
    haar_identities p₀ d₀
  have hHaar₁ : l₁ ^ 2 + r₁ ^ 2 = s₁ ^ 2 + d₁ ^ 2 ∧
      (Real.sqrt 2 / 2) * (r₁ + l₁) = s₁ ∧ (Real.sqrt 2 / 2) * (r₁ - l₁) = d₁ :=
    haar_identities s₁ d₁
  have hHaar₂ : l₂ ^ 2 + r₂ ^ 2 = s₂ ^ 2 + q₂ ^ 2 ∧
      (Real.sqrt 2 / 2) * (r₂ + l₂) = s₂ ∧ (Real.sqrt 2 / 2) * (r₂ - l₂) = q₂ :=
    haar_identities s₂ q₂
  change (l₀ ^ 2 + r₀ ^ 2) + (l₁ ^ 2 + r₁ ^ 2) + (l₂ ^ 2 + r₂ ^ 2) =
      p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 ∧
    (Real.sqrt 2 / 2) * (r₀ + l₀) = p₀ ∧
    (1 / 2 : ℝ) * (Real.sqrt 3 * ((Real.sqrt 2 / 2) * (r₀ - l₀)) +
      (Real.sqrt 2 / 2) * (r₁ + l₁)) = p₁ ∧
    (1 / 4 : ℝ) * (Real.sqrt 15 * ((Real.sqrt 2 / 2) * (r₁ - l₁)) +
      (Real.sqrt 2 / 2) * (r₂ + l₂)) = p₂ ∧
    (1 / 2 : ℝ) * ((Real.sqrt 2 / 2) * (r₀ - l₀) -
      Real.sqrt 3 * ((Real.sqrt 2 / 2) * (r₁ + l₁))) = q₀ ∧
    (1 / 4 : ℝ) * ((Real.sqrt 2 / 2) * (r₁ - l₁) -
      Real.sqrt 15 * ((Real.sqrt 2 / 2) * (r₂ + l₂))) = q₁ ∧
    (Real.sqrt 2 / 2) * (r₂ - l₂) = q₂
  refine ⟨?_, hHaar₀.2.1, ?_, ?_, ?_, ?_, hHaar₂.2.2⟩
  · rw [hHaar₀.1, hHaar₁.1, hHaar₂.1]
    calc
      _ = p₀ ^ 2 + (d₀ ^ 2 + s₁ ^ 2) + (d₁ ^ 2 + s₂ ^ 2) + q₂ ^ 2 := by ring
      _ = _ := by rw [hMix₀.1, hMix₁.1]; ring
  · rw [hHaar₀.2.2, hHaar₁.2.1]
    exact hMix₀.2.1
  · rw [hHaar₁.2.2, hHaar₂.2.1]
    exact hMix₁.2.1
  · rw [hHaar₀.2.2, hHaar₁.2.1]
    exact hMix₀.2.2
  · rw [hHaar₁.2.2, hHaar₂.2.1]
    exact hMix₁.2.2

end QuantumAlgorithmResearch.NsdeWiener
