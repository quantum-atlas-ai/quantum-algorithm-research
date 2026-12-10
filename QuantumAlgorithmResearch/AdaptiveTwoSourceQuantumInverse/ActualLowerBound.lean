module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.ActualBudget
import Mathlib.Tactic.Positivity

/-!

# Dyadic query lower bounds for positive-probability executions
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

@[expose] public section

/-- An angle is legal for a source class when its observation admits a true solution
with the required source exponent, norm and noise. -/
def dyadicInputAngles {m : ℕ} (head tail : Fin m) (ν δ : ℝ) : Set ℝ :=
  {θ | ∃ x, AdmissibleDyadic ν δ x (rotationObservation head tail θ)}

variable {Y E H A : Type} [Fintype Y] [Fintype E] [Fintype H] [Fintype A]
  [DecidableEq H] [DecidableEq A] {T m : ℕ}

/-- Exact record preservation transports accuracy on both dyadic source classes to the capped tree. -/
theorem truncate_dyadicInstrumentAccuracy
    (P : InstrumentTree (Y × (E × Fin m)) H A T) (head tail : Fin m) (ρ Cfine Crough : ℝ)
    {Q : ℕ} (hQ : P.RunBudget
      (dyadicInputAngles head tail 1 (ρ ^ 3) ∪ dyadicInputAngles head tail (1 / 4) (ρ ^ 3)) Q) :
    DyadicInstrumentAccuracy head tail ρ Cfine Crough (P.truncate Q) ↔
      DyadicInstrumentAccuracy head tail ρ Cfine Crough P := by
  unfold DyadicInstrumentAccuracy
  apply and_congr
  · exact forall_congr' fun θ => forall_congr' fun x => forall_congr' fun hx =>
      P.truncate_terminalAccuracy hQ θ (Or.inl ⟨x, hx⟩) _ _
  · exact forall_congr' fun θ => forall_congr' fun x => forall_congr' fun hx =>
      P.truncate_terminalAccuracy hQ θ (Or.inr ⟨x, hx⟩) _ _

omit [DecidableEq A] in
/-- The smooth legal angles contain the open interval used in the dyadic construction.
A cap on the actual smooth executions therefore also bounds the rough executions. -/
theorem dyadic_runBudget_of_smooth
    {I : Type} [Fintype I] (P : InstrumentTree I H A T)
    {head tail : Fin m} (hne : head ≠ tail) (hhead : head.val = 0) {ρ : ℝ} (hρ : 0 < ρ)
    {Q : ℕ} (hQ : P.RunBudget (dyadicInputAngles head tail 1 (ρ ^ 3)) Q) :
    P.RunBudget Set.univ Q := by
  apply P.runBudget_of_open_interval (b := 4 * ρ ^ 3) (by positivity)
  apply InstrumentTree.RunBudget.mono (P := P) hQ _ le_rfl
  intro θ hθ
  exact ⟨_, smooth_rotation_admissible hne hhead 1 (ρ ^ 3) θ
    (abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩)⟩

/-- The dyadic hard mode forces the two bounds on actual positive-probability query
counts. A common cap on both classes suffices, as does a cap on the smooth class
alone by analytic continuation. For two class-specific caps use their maximum. -/
theorem dyadic_recorded_run_query_lower (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ {I Y K W : Type} [Fintype I] [Fintype Y] [Fintype K] [Fintype W]
            [DecidableEq Y] [DecidableEq K] [DecidableEq W]
            [Nonempty Y] [Nonempty K] [Nonempty W]
            {T : ℕ} (P : InstrumentTree I (Y × K) (W × Fin m) T) (Q : ℕ),
            DyadicInstrumentAccuracy ⟨0, hm⟩ tail ρ Cfine Crough (P.reindex recordLayout) →
            let fine := dyadicInputAngles ⟨0, hm⟩ tail 1 (ρ ^ 3)
            let rough := dyadicInputAngles ⟨0, hm⟩ tail (1 / 4) (ρ ^ 3)
            let lower := 1 / (192 * (R + 1)) < (Q : ℝ) * ρ ^ 3 ∧
              1 / (128 * R) ≤ (Q : ℝ) * ρ ^ 2
            (P.RunBudget (fine ∪ rough) Q → lower) ∧ (P.RunBudget fine Q → lower) := by
  obtain ⟨R, hR, r, hr, hBounds⟩ := dyadic_recorded_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hSmall m hm hs
  obtain ⟨tail, ht, hLower⟩ := hBounds ρ hρ hSmall m hm hs
  refine ⟨tail, ht, ?_⟩
  intro I Y K W _ _ _ _ _ _ _ _ _ _ T P Q hAcc fine rough lower
  have hJoint (hQ : P.RunBudget (fine ∪ rough) Q) : lower := by
    let tree := P.reindex recordLayout
    have hb := (P.reindex_runBudget recordLayout (fine ∪ rough) Q).mpr hQ
    have hAcc' := (truncate_dyadicInstrumentAccuracy tree ⟨0, hm⟩ tail ρ Cfine Crough hb).mpr hAcc
    rw [← P.truncate_reindex] at hAcc'
    obtain ⟨h₁, h₂⟩ := hLower (P.truncate Q) hAcc'
    have hle : ((P.truncate Q).hardBudget : ℝ) ≤ Q :=
      Nat.cast_le.mpr (P.truncate_hardBudget_le Q)
    exact ⟨h₁.trans_le (mul_le_mul_of_nonneg_right hle (by positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  refine ⟨hJoint, ?_⟩
  intro hQ
  have hne : (⟨0, hm⟩ : Fin m) ≠ tail := fun he => (Nat.ne_of_gt ht) (congrArg Fin.val he).symm
  exact hJoint (InstrumentTree.RunBudget.mono P
    (dyadic_runBudget_of_smooth P hne rfl hρ hQ) (Set.subset_univ _) le_rfl)

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
