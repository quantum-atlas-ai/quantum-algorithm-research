import QuantumAlgorithmResearch.LCHSCommutatorScaling.CriticalFrontend
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Regression & Consumer Tests for Critical-Window Rational Front End (`CriticalFrontend`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `CriticalFrontend.lean`.
2. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
3. Concrete consumer instantiations at the critical point (`a = 2, ω = 2, t = 3`) and
   near-critical integer Horner steps (`A_u = 1, D_u = 2, N = 2`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSCriticalFrontendRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Independent Theorem Signature Checks -/

def CriticalRadiusRoughBoundsStatement : Prop :=
  ∀ {a ω t d : ℝ},
    0 ≤ a → 0 ≤ ω → |d| ≤ 2 * a * |t| →
    1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ≤ 1 + 4 * a * |t| ∧
    1 + 4 * a * |t| ≤ criticalScheduleRadius a ω t

theorem criticalRadiusRoughBounds_holds : CriticalRadiusRoughBoundsStatement :=
  @critical_radius_rough_bounds

def CriticalIdealMassBoundsStatement : Prop :=
  ∀ {a ω t c h d S : ℝ},
    0 ≤ a → 0 ≤ ω →
    c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    |c| ≤ 2 → |S| ≤ 2 →
    h = ω * t * S → d = a * t * S →
    |c| + |h| + |d| ≤ 2 * criticalEnvelopeH a ω t ∧
    |c| + |h| + |d| ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d

theorem criticalIdealMassBounds_holds : CriticalIdealMassBoundsStatement :=
  @critical_ideal_mass_bounds

def CriticalEnvelopeLeFiveHalvesRadiusStatement : Prop :=
  ∀ {a ω t d S : ℝ},
    0 ≤ a → 0 ≤ ω →
    (ω * |t|) ^ 2 ≤ (a * |t|) ^ 2 + 1 →
    (4 / 5 : ℝ) ≤ S →
    d = a * t * S →
    criticalEnvelopeH a ω t ≤ (5 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d

theorem criticalEnvelopeLeFiveHalvesRadius_holds : CriticalEnvelopeLeFiveHalvesRadiusStatement :=
  @critical_envelope_le_five_halves_radius

def CriticalTailBoundLeTwoInvPowStatement : Prop :=
  ∀ N : ℕ, criticalTailBound N ≤ (2 : ℝ)⁻¹ ^ N

theorem criticalTailBoundLeTwoInvPow_holds : CriticalTailBoundLeTwoInvPowStatement :=
  criticalTailBound_le_two_inv_pow

def CriticalCoefficientErrorAndMassBoundsStatement : Prop :=
  ∀ {a ω t d δ β ε₀ : ℝ} {p_c : ℕ},
    0 ≤ a → 0 ≤ ω → 0 < ε₀ → ε₀ ≤ 1 →
    16 * criticalScheduleRadius a ω t * criticalEnvelopeH a ω t / ε₀ ≤ (2 : ℝ) ^ p_c →
    δ ≤ criticalRoundedError (criticalEnvelopeH a ω t) p_c →
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d - δ ≤ β →
    β ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d + δ →
    β ≤ 2 * criticalEnvelopeH a ω t + δ →
    δ ≤ ε₀ / (8 * criticalScheduleRadius a ω t) ∧
    ε₀ / (8 * criticalScheduleRadius a ω t) < 1 / 8 ∧
    (7 / 8 : ℝ) < β ∧
    β ≤ criticalScheduleRadius a ω t + 1 ∧
    β ≤ 2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d

theorem criticalCoefficientErrorAndMassBounds_holds :
    CriticalCoefficientErrorAndMassBoundsStatement :=
  @critical_coefficient_error_and_mass_bounds

def CriticalBlockErrorBoundStatement : Prop :=
  ∀ {a ω t d δ β ε₀ : ℝ} {b_c : ℕ},
    0 ≤ a → 0 ≤ ω → 0 < ε₀ →
    0 ≤ δ →
    δ ≤ ε₀ / (8 * criticalScheduleRadius a ω t) →
    0 ≤ β →
    β ≤ criticalScheduleRadius a ω t + 1 →
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ≤ criticalScheduleRadius a ω t →
    1024 * criticalScheduleRadius a ω t * (criticalScheduleRadius a ω t + 1) / ε₀ ≤ (2 : ℝ) ^ b_c →
    criticalBlockError δ β b_c ≤ ε₀ / (4 * criticalScheduleRadius a ω t) ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d * criticalBlockError δ β b_c ≤ ε₀ / 4

theorem criticalBlockErrorBound_holds : CriticalBlockErrorBoundStatement :=
  @critical_block_error_bound

def CriticalHornerInitPosStatement : Prop :=
  ∀ N : ℕ,
    0 < (criticalHornerInit N).E_star ∧
    0 < (criticalHornerInit N).O_star ∧
    0 < (criticalHornerInit N).J

theorem criticalHornerInitPos_holds : CriticalHornerInitPosStatement :=
  criticalHornerInit_pos

def CriticalHornerStepPosStatement : Prop :=
  ∀ {A_u D_u : ℤ} {j : ℕ} {st : CriticalHornerState},
    0 < D_u →
    (0 < st.E_star ∧ 0 < st.O_star ∧ 0 < st.J) →
    0 < (criticalHornerStep A_u D_u j st).E_star ∧
    0 < (criticalHornerStep A_u D_u j st).O_star ∧
    0 < (criticalHornerStep A_u D_u j st).J

theorem criticalHornerStepPos_holds : CriticalHornerStepPosStatement :=
  @criticalHornerStep_pos

def CriticalHornerStepRationalRecurrenceStatement : Prop :=
  ∀ {A_u D_u : ℤ} (j : ℕ) (st : CriticalHornerState),
    D_u ≠ 0 → st.J ≠ 0 →
    let st' := criticalHornerStep A_u D_u j st
    (st'.V : ℚ) / (st'.J : ℚ) =
      ((A_u : ℚ) / (D_u : ℚ)) * ((st.V : ℚ) / (st.J : ℚ)) + (st'.E_star : ℚ) ∧
    (st'.Z : ℚ) / (st'.J : ℚ) =
      ((A_u : ℚ) / (D_u : ℚ)) * ((st.Z : ℚ) / (st.J : ℚ)) + (st'.O_star : ℚ)

theorem criticalHornerStepRationalRecurrence_holds :
    CriticalHornerStepRationalRecurrenceStatement :=
  @criticalHornerStep_rational_recurrence

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Critical-point instantiation (`a = 2, ω = 2, t = 3`, where `c = 1, S = 1, h = 6, d = 6`):
checks `criticalEnvelopeH 2 2 3 = 13`, `criticalScheduleRadius 2 2 3 = 52`,
the propagator radius bounds, ideal mass bounds, and `H ≤ (5 / 2) R(d)`. -/
theorem critical_point_propagator_consumer :
    criticalEnvelopeH 2 2 3 = 13 ∧
    criticalScheduleRadius 2 2 3 = 52 ∧
    (1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 6 ∧ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 6 ≤ 25 ∧ (25 : ℝ) ≤ criticalScheduleRadius 2 2 3) ∧
    (|(1 : ℝ)| + |(6 : ℝ)| + |(6 : ℝ)| ≤ 2 * criticalEnvelopeH 2 2 3 ∧
     |(1 : ℝ)| + |(6 : ℝ)| + |(6 : ℝ)| ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 6) ∧
    criticalEnvelopeH 2 2 3 ≤ (5 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 6 := by
  have hH : criticalEnvelopeH 2 2 3 = 13 := by
    unfold criticalEnvelopeH
    norm_num
  have hRc : criticalScheduleRadius 2 2 3 = 52 := by
    unfold criticalScheduleRadius
    rw [hH]
    norm_num
  have h_rough := critical_radius_rough_bounds (a := 2) (ω := 2) (t := 3) (d := 6)
    (by norm_num) (by norm_num) (by norm_num)
  have h_mass := critical_ideal_mass_bounds (a := 2) (ω := 2) (t := 3)
    (c := 1) (h := 6) (d := 6) (S := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_env := critical_envelope_le_five_halves_radius (a := 2) (ω := 2) (t := 3)
    (d := 6) (S := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : (1 : ℝ) + 4 * 2 * |(3 : ℝ)| = 25 := by norm_num
  refine ⟨hH, hRc, ?_, h_mass, h_env⟩
  refine ⟨h_rough.1, ?_, ?_⟩
  · linarith [h_rough.2.1]
  · linarith [h_rough.2.2]

/-- Near-critical Horner consumer (`A_u = 1, D_u = 2, N = 2`):
evaluates `criticalHornerInit 2` followed by `criticalHornerStep 1 2 1` and
`criticalHornerStep 1 2 0`, verifying positivity and exact rational Horner recurrences. -/
theorem near_critical_horner_consumer :
    let st0 := criticalHornerInit 2
    let st1 := criticalHornerStep 1 2 1 st0
    let st2 := criticalHornerStep 1 2 0 st1
    st0 = ⟨5, 1, 5, 1, 1⟩ ∧
    st1 = ⟨60, 20, 125, 41, 2⟩ ∧
    st2 = ⟨120, 120, 605, 521, 4⟩ ∧
    (0 < st2.E_star ∧ 0 < st2.O_star ∧ 0 < st2.J) ∧
    ((st2.V : ℚ) / (st2.J : ℚ) =
      ((1 : ℚ) / (2 : ℚ)) * ((st1.V : ℚ) / (st1.J : ℚ)) + (st2.E_star : ℚ) ∧
     (st2.Z : ℚ) / (st2.J : ℚ) =
      ((1 : ℚ) / (2 : ℚ)) * ((st1.Z : ℚ) / (st1.J : ℚ)) + (st2.O_star : ℚ)) := by
  dsimp only
  have h0_pos := criticalHornerInit_pos 2
  have h1_pos := criticalHornerStep_pos (A_u := 1) (D_u := 2) (j := 1) (by decide) h0_pos
  have h2_pos := criticalHornerStep_pos (A_u := 1) (D_u := 2) (j := 0) (by decide) h1_pos
  have h_rec := criticalHornerStep_rational_recurrence (A_u := 1) (D_u := 2) 0
    (criticalHornerStep 1 2 1 (criticalHornerInit 2)) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, h2_pos, h_rec⟩

/-! ## Section 3: Axiom Audit -/

#print axioms one_le_criticalEnvelopeH
#print axioms four_le_criticalScheduleRadius
#print axioms critical_radius_rough_bounds
#print axioms critical_ideal_mass_bounds
#print axioms critical_envelope_le_five_halves_radius
#print axioms two_pow_succ_le_even_factorial
#print axioms criticalTailBound_le_two_inv_pow
#print axioms critical_coefficient_error_and_mass_bounds
#print axioms critical_block_error_bound
#print axioms criticalHornerInit_pos
#print axioms criticalHornerStep_pos
#print axioms criticalHornerStep_rational_recurrence
#print axioms critical_point_propagator_consumer
#print axioms near_critical_horner_consumer

end QuantumAlgorithmResearchTests.LCHSCriticalFrontendRegression
