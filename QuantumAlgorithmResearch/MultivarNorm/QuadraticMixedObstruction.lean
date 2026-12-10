module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedPhysical
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedNorm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Mixed-word normalization obstructions with physical raw inputs

The value 3/5 is a certified lower bound; no optimality on the full domain is claimed.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The two signs give anticommutator and commutator witnesses of norm 3/5. -/
theorem quadratic_mixed_three_fifths (neg : Bool) :
    ‖quadraticMixedTuple neg false * quadraticMixedTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedTuple neg true * quadraticMixedTuple neg false)‖ = 3/5 := by
  have h := quadratic_mixed_norm neg 1 (if neg then (-1 : ℂ) else 1)
  simp only [one_smul] at h
  rw [h]
  cases neg <;> norm_num [quadraticMixedAmplitude]

/-- A uniform norm bound on the original joint domain must include this physical value. -/
theorem quadratic_mixed_uniform_floor (neg : Bool) (B : ℝ)
    (hB : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤ B) :
    3/5 ≤ B := by
  have h := hB (Fin 2) (quadraticMixedTuple neg) (quadratic_mixed_physical neg).1
  simpa only [quadratic_mixed_three_fifths] using h

/-- Taking the maximum of the separate monomial bounds cannot bound the mixed word. -/
theorem quadratic_mixed_half_bound_false (neg : Bool) :
    ¬ (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤ 1/2) := by
  intro h
  have hf := quadratic_mixed_uniform_floor neg (1/2) h
  norm_num at hf

/-- This lower bound applies to all auxiliary dimensions and exact unitary compressions. -/
theorem quadratic_mixed_three_fifths_scale_floor (neg : Bool) (H : Type)
    [Fintype H] [DecidableEq H] (a : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 2) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (quadraticMixedTuple neg false * quadraticMixedTuple neg true +
       (if neg then (-1 : ℂ) else 1) •
         (quadraticMixedTuple neg true * quadraticMixedTuple neg false))) W L R) : 3/5 ≤ a := by
  have h := quadratic_mixed_normalization_floor neg H 1 (if neg then (-1 : ℂ) else 1)
    a ha W L R (by simpa only [one_smul] using he)
  cases neg <;> norm_num [quadraticMixedAmplitude] at h ⊢ <;> exact h

end QuantumAlgorithmResearch.MultivarNorm
