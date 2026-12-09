import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLocal
set_option backward.isDefEq.respectTransparency false
/-! # Disagreement of the ORIGINAL non-grand local trine coupling

The classical output mismatch is computed from the prescribed C array. It is
not the better contraction coefficient of a different shared-random update.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open LocalRecipe
open scoped BigOperators Classical

noncomputable def spinDisagreement (a b : Fin 3) : ℝ := if a = b then 0 else 1

noncomputable def originalLocalDisagreement (x y : Fin 4) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, originalLocalCoupling a b x y * spinDisagreement a b

/-- Exact 16-context table: unequal free symbols cost 3b/4; a free/blocked
pair costs b, including two physically vacant symbols with different context. -/
theorem originalLocalDisagreement_eq (x y : Fin 4) :
    originalLocalDisagreement x y =
      if contextFree x = contextFree y then
        if x = y then 0 else 3 * occupiedMass / 4
      else occupiedMass := by
  fin_cases x <;> fin_cases y <;>
    norm_num +decide [originalLocalDisagreement, originalLocalCoupling, spinDisagreement,
      localProbability, contextFree, Fin.sum_univ_succ] <;> ring

/-- The only two charges needed for graph drift: old local colour disagreement
and change of the actual free/blocked neighborhood predicate. -/
theorem originalLocalDisagreement_le (x y : Fin 4) :
    originalLocalDisagreement x y ≤
      (3 * occupiedMass / 4) * spinDisagreement (contextSpin x) (contextSpin y) +
        occupiedMass * (if contextFree x = contextFree y then 0 else 1) := by
  rw [originalLocalDisagreement_eq]
  have hb := fixed_angle_masses.1
  fin_cases x <;> fin_cases y <;>
    norm_num +decide [spinDisagreement, contextSpin, contextFree] <;> linarith

/-- In a blocked context only vacancy has support. These identities transport
arbitrary output observables over the actual singleton graph fibres. -/
theorem originalLocalCoupling_sum_blocked_right (a : Fin 3) (x : Fin 4) (F : Fin 3 → ℝ) :
    (∑ b : Fin 3, originalLocalCoupling a b x 3 * F b) = originalLocalCoupling a 2 x 3 * F 2 := by
  apply Finset.sum_eq_single 2
  · intro b _ hb
    simp [originalLocalCoupling, hb]
  · simp

theorem originalLocalCoupling_sum_blocked_left (b : Fin 3) (y : Fin 4) (F : Fin 3 → ℝ) :
    (∑ a : Fin 3, originalLocalCoupling a b 3 y * F a) = originalLocalCoupling 2 b 3 y * F 2 := by
  simp_rw [originalLocalCoupling_symmetric]
  exact originalLocalCoupling_sum_blocked_right b y F

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
