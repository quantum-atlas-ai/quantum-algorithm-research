module

import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.DyadicHardBudget
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.InstrumentDilation
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RotationOracle

open QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

example (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ (ψ : EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin m)))
            (slots : List (QuerySlot (EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin m))))),
            ‖ψ‖ ≤ 1 →
            DyadicRotationAccuracy ⟨0, hm⟩ tail ρ Cfine Crough (fun θ => purifiedState ψ θ slots) →
            1 / (192 * (R + 1)) < (slots.length : ℝ) * ρ ^ 3 ∧
            1 / (128 * R) ≤ (slots.length : ℝ) * ρ ^ 2 := by
  obtain ⟨R, hR, r, hr, h⟩ := dyadic_purified_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hSmall m hm hs
  obtain ⟨tail, ht, hBounds⟩ := h ρ hρ hSmall m hm hs
  let : Nonempty (Fin 3 × (Fin 2 × Fin m)) := ⟨(0, 0, ⟨0, hm⟩)⟩
  exact ⟨tail, ht, fun ψ slots hψ ha => hBounds ψ slots hψ ha⟩

example (I : Fin 3 → FiniteInstrument (Fin 2) (Fin 4) (Fin 5))
    (ψ : EuclideanSpace ℂ (Fin 3 × Fin 2 × Fin 4)) :
    ∃ K : Fin 3 → Fin 2 → (Fin 5 × Fin 4) → Matrix (Fin 5) (Fin 4) ℂ,
      ‖feedForwardLift (E := Fin 2) K‖ ≤ 1 ∧
      ∀ h o, discardAmplitude (fun e i => feedForwardAmplitude K ψ ((h, o), e, i)) =
        (I h).branch o (discardAmplitude (fun e i => ψ (h, e, i))) := by
  classical
  choose K hK using fun h => instrument_kraus_decomposition (I h)
  exact ⟨K, feedForwardLift_contracts I K hK, feedForward_density I K hK ψ⟩

example (θ : ℝ) :
    NormedSpace.exp (θ • rotationGenerator (0 : Fin 3) 2) (EuclideanSpace.single (0 : Fin 3) 1) =
      twoMode 0 2 (Real.cos θ) (Real.sin θ) :=
  rotation_prepares_observation (by decide) θ
