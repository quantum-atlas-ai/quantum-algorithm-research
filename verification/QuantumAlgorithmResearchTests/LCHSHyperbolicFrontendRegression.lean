import QuantumAlgorithmResearch.LCHSCommutatorScaling.HyperbolicFrontend
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Three Phase Regimes, Hyperbolic Frontend Schedule, and `C¹`-Matched Kernel Tail Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `HyperbolicFrontendModel.lean` and `HyperbolicFrontend.lean`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSHyperbolicFrontendRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Theorem `regime:phase-diagram` (`phase_regimes.tex`):
critical hyperboloid identity, critical radius/condition sandwich, critical sub-exponential
physical norm bound, hyperbolic hyperboloid identity, and hyperbolic radius/condition
sandwich with gap rationalization `a - μ = ω² / (a + μ)`. -/
def PhaseRegimesSpec : Prop :=
  (∀ a t : ℝ, (1 : ℝ) ^ 2 + (a * t) ^ 2 - (a * t) ^ 2 = 1) ∧
  (∀ a t : ℝ, 0 ≤ a → 0 ≤ t →
    (1 + a * t ≤ criticalRadius a t ∧ criticalRadius a t ≤ 1 + 2 * a * t) ∧
    ((1 + a * t) ^ 2 ≤ criticalConditionFactor a t ∧
      criticalConditionFactor a t ≤ (1 + 2 * a * t) ^ 2)) ∧
  (∀ a γ t : ℝ, 0 < γ → γ < a → 0 ≤ t →
    Real.exp (-a * t) * criticalRadius a t ≤
      (1 + 2 * a / (Real.exp 1 * (a - γ))) * Real.exp (-γ * t)) ∧
  (∀ a ω μ t : ℝ, 0 < μ → μ ^ 2 = a ^ 2 - ω ^ 2 →
    (Real.cosh (μ * t)) ^ 2 + (ω * (Real.sinh (μ * t) / μ)) ^ 2 -
      (a * (Real.sinh (μ * t) / μ)) ^ 2 = 1) ∧
  (∀ a ω μ t : ℝ, 0 ≤ ω → ω < a → 0 < μ → μ ^ 2 = a ^ 2 - ω ^ 2 → 0 ≤ t →
    let R_t := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sinh (μ * t) / μ))
    (Real.exp (μ * t) ≤ R_t ∧ R_t ≤ (a / μ) * Real.exp (μ * t)) ∧
    (Real.exp (2 * μ * t) ≤ R_t ^ 2 ∧ R_t ^ 2 ≤ (a / μ) ^ 2 * Real.exp (2 * μ * t)) ∧
    a - μ = ω ^ 2 / (a + μ))

theorem phaseRegimesSpec_holds : PhaseRegimesSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a t
    exact (critical_hyperboloid_identity a t).1
  · intro a t ha ht
    exact critical_condition_sandwich ha ht
  · intro a γ t hγ hγa ht
    exact critical_subexponential_physical_norm_bound hγ hγa ht
  · intro a ω μ t hμ hsq
    exact hyperbolic_hyperboloid_identity t hμ hsq
  · intro a ω μ t hω hωa hμ hsq ht
    exact hyperbolic_radius_and_condition_sandwich hω hωa hμ hsq ht

/-- Literal specification of Lemmas `hyper:conditioning-bounds` and `hyper:tail-error`
(`hyperbolic_frontend.tex`): schedule radius and degree bounds (`e^v ≤ 4^m`,
`R_t ≤ H 4^m ≤ R_h`, `N ≤ 3 p_h`) and truncation tail / total coefficient error bounds
(`4 m ≤ k₀`, `k₀ - 4 m = 2 m + 2 p_h + 2`, `(4 / 3) 4^m / 4^{k₀ - 4 m} ≤ 2^{-p_h}`,
`δ ≤ ε₀ / (8 R_h) < 1 / 8`). -/
def HyperbolicFrontendScheduleAndTailSpec : Prop :=
  Real.exp 1 ≤ 4 ∧
  (∀ (v H R_t : ℝ) (m p_h : ℕ),
    0 ≤ v → v ≤ (m : ℝ) → 1 ≤ H →
    (Real.exp v ≤ R_t ∧ R_t ≤ H * Real.exp v) →
    2 * m + 7 ≤ p_h →
    Real.exp v ≤ (4 : ℝ) ^ m ∧
    R_t ≤ H * (4 : ℝ) ^ m ∧
    H * (4 : ℝ) ^ m ≤ 4 * H * (4 : ℝ) ^ m ∧
    R_t ≤ 4 * H * (4 : ℝ) ^ m ∧
    3 * m + p_h ≤ 3 * p_h) ∧
  (∀ (m p_h : ℕ) (H ε₀ δ : ℝ),
    1 ≤ m → 1 ≤ H → 0 < ε₀ → ε₀ < 1 →
    δ ≤ 2 * H * (2 : ℝ)⁻¹ ^ p_h →
    16 * (4 * H * (4 : ℝ) ^ m) * H / ε₀ ≤ (2 : ℝ) ^ p_h →
    let k₀ := 2 * (3 * m + p_h) + 2
    4 * m ≤ k₀ ∧
    k₀ - 4 * m = 2 * m + 2 * p_h + 2 ∧
    (4 / 3 : ℝ) * (4 : ℝ) ^ m / (4 : ℝ) ^ (k₀ - 4 * m) ≤ (2 : ℝ)⁻¹ ^ p_h ∧
    δ ≤ ε₀ / (8 * (4 * H * (4 : ℝ) ^ m)) ∧
    ε₀ / (8 * (4 * H * (4 : ℝ) ^ m)) < 1 / 8)

theorem hyperbolicFrontendScheduleAndTailSpec_holds :
    HyperbolicFrontendScheduleAndTailSpec := by
  refine ⟨exp_one_le_four, ?_, ?_⟩
  · intro v H R_t m p_h hv0 hvm hH hR hph
    simpa [hyperbolicScheduleRadius, hyperbolicTruncationDegree] using
      hyperbolic_schedule_radius_bounds hv0 hvm hH hR hph
  · intro m p_h H ε₀ δ hm hH hε0 hε1 hδ hprec
    have hprec' : 16 * hyperbolicScheduleRadius H m * H / ε₀ ≤ (2 : ℝ) ^ p_h := by
      simpa [hyperbolicScheduleRadius] using hprec
    simpa [hyperbolicScheduleRadius, hyperbolicTruncationDegree] using
      hyperbolic_tail_error_bound hm hH hε0 hε1 hδ hprec'

/-- Literal specification of the `C¹`-matched kernel tail `L¹` second-derivative bound:
positivity of `|κ'(T_*)|` and `4 |κ'(T_*)|`, the `L¹` splitting identity
`2 T_* (|κ'(T_*)| / T_*) + 2 |κ'(T_*)| = 4 |κ'(T_*)|`, and the extensive `O(N)` tail bound. -/
def C1MatchedKernelTailSpec : Prop :=
  (∀ T_star : ℝ, 0 < T_star →
    0 < Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star)) ∧
    0 < 4 * (Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star)))) ∧
  (∀ T_star : ℝ, 0 < T_star →
    2 * T_star * (c1MatchedTailSlopeAbs T_star / T_star) +
      2 * c1MatchedTailSlopeAbs T_star = c1MatchedSecondDerivL1 T_star) ∧
  (∀ T_star normX C N : ℝ, 0 < T_star → normX ≤ Real.exp (-1) * C * N →
    c1MatchedSecondDerivL1 T_star * normX ≤
      (4 * Real.exp (-1) * Real.exp (-2 * Real.pi * T_star) /
        (1 - Real.exp (-2 * Real.pi * T_star))) * C * N)

theorem c1MatchedKernelTailSpec_holds : C1MatchedKernelTailSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro T_star hT
    simpa [c1MatchedTailSlopeAbs, c1MatchedSecondDerivL1] using c1MatchedSecondDerivL1_pos hT
  · intro T_star hT
    exact c1MatchedSecondDerivL1_splitting_identity hT
  · intro T_star normX C N hT hX
    exact c1MatchedSecondDerivL1_extensive_bound hT hX

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete critical-regime consumer at `a = 2, t = 3, γ = 1`:
`7 ≤ criticalRadius 2 3 ≤ 13`, `49 ≤ criticalConditionFactor 2 3 ≤ 169`, and
`exp(-6) * criticalRadius 2 3 ≤ (1 + 4 / exp 1) * exp(-3)`. -/
theorem concrete_critical_regime_consumer :
    (1 : ℝ) ^ 2 + ((2 : ℝ) * 3) ^ 2 - ((2 : ℝ) * 3) ^ 2 = 1 ∧
    (7 ≤ criticalRadius 2 3 ∧ criticalRadius 2 3 ≤ 13) ∧
    (49 ≤ criticalConditionFactor 2 3 ∧ criticalConditionFactor 2 3 ≤ 169) ∧
    Real.exp (-6) * criticalRadius 2 3 ≤
      (1 + 4 / Real.exp 1) * Real.exp (-3) := by
  have hsand := critical_condition_sandwich (a := 2) (t := 3) (by norm_num) (by norm_num)
  have hsub := critical_subexponential_physical_norm_bound
    (a := 2) (γ := 1) (t := 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(critical_hyperboloid_identity 2 3).1, ?_, ?_, ?_⟩
  · constructor <;> linarith [hsand.1.1, hsand.1.2]
  · constructor <;> linarith [hsand.2.1, hsand.2.2]
  · have hlhs : (-6 : ℝ) = -(2 : ℝ) * 3 := by norm_num
    have hrhs : (1 + 4 / Real.exp 1) * Real.exp (-3) =
        (1 + 2 * 2 / (Real.exp 1 * (2 - 1))) * Real.exp (-1 * 3) := by
      congr 1 <;> ring_nf
    rw [hlhs, hrhs]
    exact hsub

/-- Concrete hyperbolic Pythagorean triple `(a, ω, μ) = (5, 3, 4)` at `t = 1`:
`4² = 5² - 3²`, `exp 4 ≤ R_1 ≤ (5 / 4) * exp 4`, `exp 8 ≤ R_1² ≤ (25 / 16) * exp 8`,
and `5 - 4 = 3² / (5 + 4)`. -/
theorem concrete_hyperbolic_pythagorean_consumer :
    (Real.cosh 4) ^ 2 + (3 * (Real.sinh 4 / 4)) ^ 2 -
      (5 * (Real.sinh 4 / 4)) ^ 2 = 1 ∧
    (let R_1 := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (5 * (Real.sinh 4 / 4))
     (Real.exp 4 ≤ R_1 ∧ R_1 ≤ (5 / 4) * Real.exp 4) ∧
     (Real.exp 8 ≤ R_1 ^ 2 ∧ R_1 ^ 2 ≤ (25 / 16) * Real.exp 8) ∧
     (5 : ℝ) - 4 = 3 ^ 2 / (5 + 4)) := by
  have hhyp := hyperbolic_hyperboloid_identity
    (a := 5) (ω := 3) (μ := 4) 1 (by norm_num) (by norm_num)
  have hsand := hyperbolic_radius_and_condition_sandwich
    (a := 5) (ω := 3) (μ := 4) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only at hsand ⊢
  rw [mul_one] at hhyp hsand
  have h8 : (2 : ℝ) * 4 * 1 = 8 := by norm_num
  have h25 : ((5 : ℝ) / 4) ^ 2 = 25 / 16 := by norm_num
  rw [h8, h25] at hsand
  exact ⟨hhyp, hsand⟩

/-- Concrete hyperbolic schedule & `C¹`-matched tail consumer at `m = 2, p_h = 18, H = 9, ε₀ = 1 / 2`:
`hyperbolicScheduleRadius 9 2 = 576`, `hyperbolicTruncationDegree 2 18 = 24 ≤ 54`,
`k₀ = 50`, `k₀ - 8 = 42`, `(4 / 3) * 4^2 / 4^42 ≤ 2^{-18}`, and `c1MatchedSecondDerivL1 1 > 0`. -/
theorem concrete_hyperbolic_schedule_and_c1_tail_consumer :
    hyperbolicScheduleRadius 9 2 = 576 ∧
    hyperbolicTruncationDegree 2 18 = 24 ∧
    hyperbolicTruncationDegree 2 18 ≤ 3 * 18 ∧
    (4 / 3 : ℝ) * (4 : ℝ) ^ 2 / (4 : ℝ) ^ (2 * hyperbolicTruncationDegree 2 18 + 2 - 4 * 2) ≤
      (2 : ℝ)⁻¹ ^ 18 ∧
    0 < c1MatchedSecondDerivL1 1 ∧
    2 * (1 : ℝ) * (c1MatchedTailSlopeAbs 1 / 1) + 2 * c1MatchedTailSlopeAbs 1 =
      c1MatchedSecondDerivL1 1 := by
  have htail := hyperbolic_tail_error_bound
    (m := 2) (p_h := 18) (H := 9) (ε₀ := 1 / 2) (δ := 0)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by positivity)
    (by
      unfold hyperbolicScheduleRadius
      norm_num)
  refine ⟨?_, by rfl, by decide, htail.2.2.1, (c1MatchedSecondDerivL1_pos (by norm_num)).2,
    c1MatchedSecondDerivL1_splitting_identity (by norm_num)⟩
  unfold hyperbolicScheduleRadius
  norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms critical_hyperboloid_identity
#print axioms critical_condition_sandwich
#print axioms critical_subexponential_physical_norm_bound
#print axioms hyperbolic_hyperboloid_identity
#print axioms hyperbolic_radius_and_condition_sandwich
#print axioms exp_one_le_four
#print axioms hyperbolic_schedule_radius_bounds
#print axioms hyperbolic_tail_error_bound
#print axioms c1MatchedSecondDerivL1_pos
#print axioms c1MatchedSecondDerivL1_splitting_identity
#print axioms c1MatchedSecondDerivL1_extensive_bound
#print axioms phaseRegimesSpec_holds
#print axioms hyperbolicFrontendScheduleAndTailSpec_holds
#print axioms c1MatchedKernelTailSpec_holds
#print axioms concrete_critical_regime_consumer
#print axioms concrete_hyperbolic_pythagorean_consumer
#print axioms concrete_hyperbolic_schedule_and_c1_tail_consumer

end QuantumAlgorithmResearchTests.LCHSHyperbolicFrontendRegression
