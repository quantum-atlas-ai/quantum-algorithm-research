module

import Mathlib.Tactic.NormNum
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.MatrixRotation
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryBudget
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RareModeMixture

set_option autoImplicit false
set_option warningAsError true

/-!
# Adaptive two-source inverse regressions

The finite expected-charge bound uses the same terminal cost and mass in the
per-slot inequality and the conclusion. The matrix and mixture checks consume
the public interfaces from a separate module.
-/

open QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
open scoped BigOperators

example {Y : Type} (records : Finset Y) (cost : Y → ℕ) (mass : Y → ℝ)
    (horizon : ℕ) (bound : ∀ y ∈ records, cost y ≤ horizon)
    (d C k : ℝ) (dPos : 0 < d) (CPos : 0 < C) (dist : ℕ → ℝ)
    (start : dist 0 ≤ 0)
    (step : ∀ i, dist (i + 1) ≤ dist i +
      (C * d ^ 3) * (∑ y ∈ records, if i < cost y then mass y else 0))
    (separation : k * d ≤ dist horizon) :
    k / C ≤ d ^ 2 * (∑ y ∈ records, (cost y : ℝ) * mass y) :=
  finiteExpectedLower records cost mass horizon bound d C k dPos CPos dist start step separation

example {I : Type} (nodes : Finset I) (weight value : I → ℝ)
    (score cap nodeBound tail : ℝ) (hNodeBound : 0 ≤ nodeBound)
    (hAtNodes : ∀ i ∈ nodes, |value i| ≤ nodeBound)
    (hWeights : (∑ i ∈ nodes, |weight i|) ≤ cap)
    (hTail : |score - ∑ i ∈ nodes, weight i * value i| ≤ tail) :
    score ≤ cap * nodeBound + tail :=
  extrapolateRecord nodes weight value score cap nodeBound tail hNodeBound hAtNodes hWeights hTail

example {Y : Type} (good : Finset Y) (mass signal weight remainder : Y → ℝ)
    (alpha beta cap W E : ℝ) (hMass : 1 / 12 ≤ ∑ y ∈ good, mass y)
    (hBeta : 0 ≤ beta) (hAlpha : 0 ≤ alpha) (hCap : 0 ≤ cap)
    (hLower : ∀ y ∈ good, beta * mass y ≤ signal y)
    (hUpper : ∀ y ∈ good, signal y ≤ cap * alpha * weight y + (cap + 1) * remainder y)
    (hW : (∑ y ∈ good, weight y) ≤ W) (hE : (∑ y ∈ good, remainder y) ≤ E)
    (hStrict : cap * alpha * W + (cap + 1) * E < beta / 12) : False :=
  extrapolationContradiction good mass signal weight remainder alpha beta cap W E
    hMass hBeta hAlpha hCap hLower hUpper hW hE hStrict

example (reference overflow valid hybridBudget : ℝ)
    (hRef : reference ≤ 1 / 24) (hHybrid : hybridBudget ≤ 1 / 48)
    (hOverflow : overflow ≤ reference + hybridBudget)
    (hValid : 2 / 3 - overflow ≤ valid) : 29 / 48 ≤ valid :=
  fineOverflowTransfer reference overflow valid hybridBudget hRef hHybrid hOverflow hValid

example : (3 / 5 : ℝ) ^ 2 + (-(4 / 5) : ℝ) ^ 2 = 1 ∧
    (3 / 5 : ℝ) * (4 / 5 * (1 / 2)) + (-(4 / 5) : ℝ) * (3 / 5 * (1 / 2)) = 0 ∧
    ((4 / 5 : ℝ) * (1 / 2)) ^ 2 + ((3 / 5 : ℝ) * (1 / 2)) ^ 2 = (1 / 2) ^ 2 :=
  rotatedRightGram (1 / 2) (3 / 5) (4 / 5) (by norm_num)

example : (3 / 5 : ℝ) * (1 / 4 * (3 / 5)) + (4 / 5 * (1 / 2)) * (2 / 5) = 1 / 4 ∧
    (-(4 / 5) : ℝ) * (1 / 4 * (3 / 5)) + (3 / 5 * (1 / 2)) * (2 / 5) = 0 :=
  rotatedEndpoint (1 / 4) (1 / 2) (3 / 5) (4 / 5) (2 / 5) (by norm_num) (by norm_num)

example (B h a : ℝ) (hB : 0 < B) (hLower : B / 2 ≤ h) (hUpper : h ≤ B)
    (ha : 0 ≤ a) (haUpper : a ≤ B) :
    a / (2 * B) ≤ (2 * h * a) / (h ^ 2 + a ^ 2) :=
  endpointWitness B h a hB hLower hUpper ha haUpper

example {I R : Type} [CommRing R] (modes : Finset I) (p : I → R) (baseL baseR : R)
    (x y : I → R) (leftContribution rightContribution : R)
    (hLeft : (∑ j ∈ modes, p j * x j) = leftContribution)
    (hRight : (∑ j ∈ modes, p j * y j) = rightContribution) :
    (1 - ∑ j ∈ modes, p j) * (baseL * baseR) +
        (∑ j ∈ modes, p j * ((baseL + x j) * (baseR + y j))) =
      (baseL + leftContribution) * (baseR + rightContribution) +
        ((∑ j ∈ modes, p j * (x j * y j)) - leftContribution * rightContribution) :=
  mixtureEntry modes p baseL baseR x y leftContribution rightContribution hLeft hRight

example {I : Type} (modes : Finset I) (p x : I → ℝ)
    (hNonneg : ∀ j ∈ modes, 0 ≤ p j) (hSum : (∑ j ∈ modes, p j) ≤ 1) :
    0 ≤ (∑ j ∈ modes, p j * x j ^ 2) - (∑ j ∈ modes, p j * x j) ^ 2 :=
  covarianceNonneg modes p x hNonneg hSum

example :
    (∑ j ∈ Finset.range 2,
      ((1 / 2 : ℝ) ^ j / (4 * (1 / 2))) * (1 / ((1 / 2 : ℝ) ^ j * (1 / 2)))) = 2 := by
  trans ((Finset.range 2).card : ℝ) / (4 * (1 / 2) ^ 2)
  · exact expectedBandCharge (Finset.range 2) (fun j => (1 / 2 : ℝ) ^ j) (1 / 2)
      (by norm_num) (fun j _ => pow_pos (by norm_num) j)
  · norm_num
