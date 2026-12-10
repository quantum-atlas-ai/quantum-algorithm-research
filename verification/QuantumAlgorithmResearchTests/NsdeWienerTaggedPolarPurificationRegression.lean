module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedPolarPurification

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict consumers for phase-correct tagged purification -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedPolarPurificationRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- For two distinct rational rank-one projections, their spectral sign
returns the positive output direction with no residual branch sign. -/
theorem tilted_seed_direction_is_cleaned_with_positive_phase
    (S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    let P := (LinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    let a := (3 / 5 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (4 / 5 : ℝ) • LinearMap.snd ℝ ℝ ℝ
    let Q := ((3 / 5 : ℝ) • a).prod ((4 / 5 : ℝ) • a)
    (∀ (z : ℝ × ℝ) (c : ℝ), 0 < c → P z + Q z - z = c • z → S z = z) →
    (∀ (z : ℝ × ℝ) (c : ℝ), c < 0 → P z + Q z - z = c • z → S z = -z) →
    S (1, 0) = (3 / 5, 4 / 5) ∧ S (3 / 5, 4 / 5) = (1, 0) := by
  intro P a Q hPos hNeg
  refine projected_overlap_sign_swaps P Q S
    (1, 0) (3 / 5, 4 / 5) (3 / 5) (by norm_num) ?_ ?_ ?_ ?_ hPos hNeg
  all_goals
    apply Prod.ext
    · norm_num [P, Q, a, LinearMap.prod_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Prod.smul_mk, smul_eq_mul]
    · norm_num [P, Q, a, LinearMap.prod_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Prod.smul_mk, smul_eq_mul]

/-- A physical qubit has two Schmidt directions. Branch vector errors
bounded by the norm triangle inequality below cutoff give the concrete
rank-two squared error needed by the tagged preparation. -/
theorem qubit_seed_cleanup_squared_error
    {E : Type*} [NormedAddCommGroup E] (singular : Fin 2 → ℝ)
    (actual target : Fin 2 → E) (cutoff goodError : ℝ)
    (hs : ∀ i, 0 ≤ singular i) (hgood : 0 ≤ goodError)
    (hMass : (∑ i, singular i ^ 2) ≤ 1)
    (hUnitActual : ∀ i, ‖actual i‖ ≤ 1) (hUnitTarget : ∀ i, ‖target i‖ ≤ 1)
    (hLarge : ∀ i, cutoff ≤ singular i → ‖actual i - target i‖ ^ 2 ≤ goodError) :
    (∑ i, singular i ^ 2 * ‖actual i - target i‖ ^ 2) ≤ goodError + 8 * cutoff ^ 2 := by
  have hAll (i : Fin 2) : ‖actual i - target i‖ ^ 2 ≤ 4 := by
    have htwo : ‖actual i - target i‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith only [hUnitActual i, hUnitTarget i])
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htwo 2
      _ = 4 := by norm_num
  have h := polar_schmidt_cutoff_error_le singular
    (fun i => ‖actual i - target i‖ ^ 2) cutoff goodError hs hgood hMass hLarge hAll
  norm_num [Fintype.card_fin] at h
  exact h

end QuantumAlgorithmResearchTests.NsdeWienerTaggedPolarPurificationRegression
