module

public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkSpace

/-! # The actual Euclidean evolution and the finite kernel test -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkCriterion

open Matrix QuantumAlgorithmResearch.LCHSNormalizedPreparation
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The finite observations characterize uniform decay of the Euclidean
operator norm of the actual matrix exponential. -/
theorem finite_observations_iff_decay {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef) :
    (∀ v : n → ℂ, (∀ k < Fintype.card n, L *ᵥ (H ^ k *ᵥ v) = 0) → v = 0) ↔
      (∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp (t • (Complex.I • H - L)))‖ ≤ C * Real.exp (-c * t)) := by
  change _ ↔ DissipativeExponentialDecay H L
  rw [exponentiallyStable_iff_darkSpace_eq_bot H L hH hL, (darkSpace H L).eq_bot_iff]
  simp only [mem_darkSpace_iff]

/-- On the single-coordinate system, adding the identity loss removes
the persistent mode of the zero-loss system. -/
theorem single_coordinate_loss :
    DissipativeExponentialDecay (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 ∧
      ¬ DissipativeExponentialDecay (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := 0
  have hH : H.IsHermitian := Matrix.isHermitian_zero
  constructor
  · apply (exponentiallyStable_iff_darkSpace_eq_bot H 1 hH Matrix.PosSemidef.one).mpr
    apply (darkSpace H 1).eq_bot_iff.mpr
    intro v hv
    have hz := (darkSpace_isGreatest H 1).1.1 hv
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v = 0 at hz
    simpa only [Matrix.one_mulVec] using hz
  · intro hd
    have hz := (exponentiallyStable_iff_darkSpace_eq_bot H 0 hH Matrix.PosSemidef.zero).mp hd
    let v : Fin 1 → ℂ := fun _ => 1
    have hv : v ∈ darkSpace H 0 := mem_darkSpace_iff.mpr (fun _ _ => Matrix.zero_mulVec _)
    have hv0 := (darkSpace H 0).eq_bot_iff.mp hz v hv
    exact one_ne_zero (congrFun hv0 (0 : Fin 1))

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkCriterion
