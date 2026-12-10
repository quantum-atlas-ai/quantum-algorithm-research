module

import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.OperationalLowerBound
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.FreeSchedule

open QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

example (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ {I : Type} [Fintype I] {T : ℕ}
            (P : FreeInstrumentSchedule I (Fin 3 × Fin 2) (Fin 4 × Fin m) T),
            DyadicInstrumentAccuracy ⟨0, hm⟩ tail ρ Cfine Crough
              (P.resolveTree.reindex recordLayout) →
            1 / (192 * (R + 1)) < (P.resolveTree.hardBudget : ℝ) * ρ ^ 3 ∧
            1 / (128 * R) ≤ (P.resolveTree.hardBudget : ℝ) * ρ ^ 2 := by
  obtain ⟨R, hR, r, hr, hBounds⟩ := dyadic_recorded_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hs m hm hSpectrum
  obtain ⟨tail, ht, hb⟩ := hBounds ρ hρ hs m hm hSpectrum
  exact ⟨tail, ht, fun P => hb P.resolveTree⟩

example {I : Type} [Fintype I] {m : ℕ} (hm : 0 < m) {T : ℕ}
    (P : FreeInstrumentSchedule I (Fin 3 × Fin 2) (Fin 4 × Fin m) T) :
    ∃ ψ : Amplitudes (Fin 3 × ((Fin 2 × Fin 4) × Fin m)),
      ∃ slots : List (QuerySlot (Amplitudes (Fin 3 × ((Fin 2 × Fin 4) × Fin m)))),
        ‖ψ‖ ≤ 1 ∧ slots.length = P.resolveTree.hardBudget ∧
        ∀ θ y, recordDensity (purifiedState ψ θ slots) y =
          (P.resolveTree.reindex recordLayout).terminalDensity θ y := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let tree := P.resolveTree.reindex recordLayout
  let c := tree.compile T
  refine ⟨c.initial, c.slots, c.initial_bound, ?_, ?_⟩
  · exact tree.compile_hardBudget.trans (P.resolveTree.reindex_hardBudget recordLayout)
  · exact tree.compile_terminalDensity (canonicalRecords P.resolveTree)
