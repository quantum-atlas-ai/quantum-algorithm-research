module

import QuantumAlgorithmResearch.SinglePairResistance.ResistancePadding
import QuantumAlgorithmResearch.SinglePairResistance.ResistanceWitness
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators
open QuantumAlgorithmResearch.SinglePairResistance

namespace QuantumAlgorithmResearchTests.SinglePairResistanceRoundThree

/-- The square base and a set of distinct pendant slots fit the exact requested size. -/
theorem paddingContract (n q : ℕ) (hq : 4 ≤ q) (hn : 16 * q ≤ n + 2) :
    ∃ f k p : ℕ, n + 2 = 5 * q + f ∧ 11 * q ≤ f ∧
      f = k * k + p ∧ 2 ≤ k ∧ q ≤ k * k ∧ p ≤ k * k :=
  exactPadding n q hq hn

/-- Downward scale selection works at the left endpoint and loses less than a factor four. -/
theorem scaleContract (x : ℝ) (hx : 4 ≤ x) :
    ∃ a : ℕ, 1 ≤ a ∧ (4 : ℝ) ^ a ≤ x ∧ x / 4 < (4 : ℝ) ^ a :=
  powerFourCover x hx

/-- Using the largest allowed precision still leaves the closed readout intervals disjoint. -/
theorem intervalContract (q ε R S : ℝ) (hq : 0 < q)
    (hε : 0 ≤ ε) (hacc : 16 * q ^ 2 * ε ≤ 1) (hR : R ≤ 2) (hS : S ≤ 2)
    (hgap : 9 / (32 * q ^ 2) ≤ R - S) :
    (1 + ε) * S < (1 - ε) * R :=
  paddedWitnessSeparation q ε R S hq hε hacc hR hS hgap

/-- The homogeneous fallback instances separate at the coarsest permitted accuracy. -/
theorem fallbackBoundary : (1 + (1 : ℝ) / 32) * (7 / 4) < (1 - 1 / 32) * 2 :=
  fallbackSeparation (1 / 32) le_rfl

example : ∃ f k p : ℕ, 65 = 5 * 4 + f ∧ 44 ≤ f ∧
    f = k * k + p ∧ 2 ≤ k ∧ 4 ≤ k * k ∧ p ≤ k * k :=
  paddingContract 63 4 (by decide) (by decide)

example (R S : ℝ) (hR : R ≤ 2) (hS : S ≤ 2) (hgap : 9 / 512 ≤ R - S) :
    (1 + 1 / 256) * S < (1 - 1 / 256) * R := by
  apply intervalContract 4 (1 / 256) R S
    (by norm_num) (by norm_num) (by norm_num) hR hS
  norm_num
  exact hgap

/-- One candidate size supplies padding slots and separated readouts for the same solves. -/
theorem paddedReadoutContract {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) {q : ℕ} (hq : 4 ≤ q) (hsize : 16 * q ≤ n + 2) (low : Fin q → V ≃ₗ[ℝ] V)
    (edge : Fin q → V →ₗ[ℝ] ℝ) (read : V →ₗ[ℝ] ℝ)
    (dir high : Fin q → V) (src : V) (currentHigh : Fin q → Bool)
    (R ε : ℝ) (flip : Fin q → ℝ)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / (16 * (q : ℝ) ^ 2))
    (hR : R ≤ 2) (hflip : ∀ i, flip i ≤ 2)
    (hr : ∀ i, 0 ≤ edge i ((low i).symm (dir i)))
    (hr' : ∀ i, edge i ((low i).symm (dir i)) ≤ 2)
    (reciprocity : ∀ i, read ((low i).symm (dir i)) = edge i ((low i).symm src))
    (solve : ∀ i, low i (high i) + ((1 / 2 : ℝ) * edge i (high i)) • dir i = src)
    (readouts : ∀ i, if currentHigh i then (read (high i), read ((low i).symm src)) = (R, flip i)
      else (read ((low i).symm src), read (high i)) = (R, flip i))
    (flow : ∑ i, (if currentHigh i then edge i (high i)
                  else (1 / 2 : ℝ) * edge i ((low i).symm src)) = 1)
    (energy : ∑ i, (if currentHigh i then edge i (high i)
                  else (1 / 2 : ℝ) * edge i ((low i).symm src)) ^ 2 ≤ 2 / (q : ℝ)) :
    (∃ f k p : ℕ, n + 2 = 5 * q + f ∧ 11 * q ≤ f ∧
      f = k * k + p ∧ 2 ≤ k ∧ q ≤ k * k ∧ p ≤ k * k) ∧
    (q : ℝ) / 32 ≤ ((Finset.univ.filter fun i =>
      ∀ y : ℝ, |y - R| ≤ ε * R → ¬ |y - flip i| ≤ ε * flip i).card : ℝ) :=
  ⟨exactPadding n q hq hsize, paddedWitness_card_of_solves (by omega)
    low edge read dir high src currentHigh R ε flip he₀ he₁ hR hflip hr hr'
    reciprocity solve readouts flow energy⟩

/-- The direct graph-size precision uses the current on the input side of every solved flip. -/
theorem directReadoutContract {V : Type*} [AddCommGroup V] [Module ℝ V]
    {q : ℕ} (hq : 4 ≤ q) (low : Fin q → V ≃ₗ[ℝ] V)
    (edge : Fin q → V →ₗ[ℝ] ℝ) (read : V →ₗ[ℝ] ℝ) (dir high : Fin q → V)
    (src : V) (currentHigh : Fin q → Bool) (R : ℝ) (flip : Fin q → ℝ)
    (hR : R < 2) (hflip : ∀ i, flip i < 2)
    (hr : ∀ i, 0 ≤ edge i ((low i).symm (dir i)))
    (hr' : ∀ i, edge i ((low i).symm (dir i)) ≤ 1)
    (reciprocity : ∀ i, read ((low i).symm (dir i)) = edge i ((low i).symm src))
    (solve : ∀ i, low i (high i) + edge i (high i) • dir i = src)
    (readouts : ∀ i, if currentHigh i then (read (high i), read ((low i).symm src)) = (R, flip i)
      else (read ((low i).symm src), read (high i)) = (R, flip i))
    (flow : ∑ i, (if currentHigh i then 2 * edge i (high i) else edge i ((low i).symm src)) = 1)
    (energy : ∑ i, (if currentHigh i then 2 * edge i (high i)
                  else edge i ((low i).symm src)) ^ 2 ≤ 2 / (q : ℝ)) :
    (q : ℝ) / 72 ≤ ((Finset.univ.filter fun i =>
      ∀ y : ℝ, |y - R| ≤ (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) * R →
        ¬ |y - flip i| ≤ (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) * flip i).card : ℝ) := by
  refine directWitness_card hq _ R flip flow energy hR hflip ?_
  have gap := current_gaps_of_solves low edge read dir high src currentHigh 1 R flip
    (by norm_num) hr (by simpa only [one_mul] using hr') reciprocity
    (by simpa only [one_mul] using solve) readouts
  simpa using gap

end QuantumAlgorithmResearchTests.SinglePairResistanceRoundThree
