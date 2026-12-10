module

public import QuantumAlgorithmResearch.NsdeWiener.WienerSprintBridge

import Mathlib.Tactic.NormNum

/-! # Strict consumers of the Gaussian fiber law and the continuous Volterra tail -/

public section

namespace QuantumAlgorithmResearchTests.WienerSprintBridgeRegression

open MeasureTheory QuantumAlgorithmResearch.NsdeWiener

/-- An independent standard Gaussian gives the checked interval mass for a
bridge event with measurable, path-dependent endpoint windows. -/
theorem bridge_gaussian_fibers {B : Type*} [MeasurableSpace B] (μ : Measure B)
    (good : Set B) (lo hi : B → ℝ) (T A : ℝ) (hT : 0 < T) (hA : 0 < A)
    (hA2 : A ≤ T ^ (3 / 2 : ℝ) / 2) (hGood : MeasurableSet good)
    (hEvent : MeasurableSet {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)})
    (hEndpoint : ∀ b ∈ good, -2 ≤ lo b ∧ lo b ≤ hi b ∧ hi b ≤ 0 ∧ hi b - lo b = 1 / A) :
    μ good * ENNReal.ofReal
        ((2 * T ^ (-(3 / 2 : ℝ))) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) ≤
      (μ.prod (ProbabilityTheory.gaussianReal 0 1))
        {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)} := by
  apply gaussian_bridge_product_mass μ good lo hi _ hGood hEvent
  intro b hb
  obtain ⟨hL, hO, hR, hW⟩ := hEndpoint b hb
  exact ⟨hL, hO, hR, hW.symm ▸ bridge_interval_width A T hA hT hA2⟩

/-- In the independent endpoint model the same measurable event gives a
continuous normalized population lower bound under the original measure. -/
theorem bridge_product_population {B : Type*} [MeasurableSpace B] (μ : Measure B)
    [IsProbabilityMeasure μ] (good : Set B) (lo hi : B → ℝ) (T A : ℝ) (hT : 0 < T)
    (hA : 0 < A) (hA2 : A ≤ T ^ (3 / 2 : ℝ) / 2) (hGood : MeasurableSet good)
    (hEvent : MeasurableSet {z : B × ℝ | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)})
    (hEndpoint : ∀ b ∈ good, -2 ≤ lo b ∧ lo b ≤ hi b ∧ hi b ≤ 0 ∧ hi b - lo b = 1 / A)
    (x H : B × ℝ → ℝ) (floor cap : ℝ) (hf : 0 ≤ floor) (hc : 0 < cap)
    (hH : ∀ z, 0 < H z)
    (hAxis : ∀ z : B × ℝ, z.1 ∈ good → z.2 ∈ Set.Ioc (lo z.1) (hi z.1) →
      floor ≤ x z ^ 2 ∧ H z ≤ cap)
    (hIntegrable : Integrable (fun z => x z ^ 2 / H z) (μ.prod (ProbabilityTheory.gaussianReal 0 1))) :
    μ.real good * ((2 * T ^ (-(3 / 2 : ℝ))) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))) *
        (floor / cap) ≤ ∫ z, x z ^ 2 / H z ∂(μ.prod (ProbabilityTheory.gaussianReal 0 1)) := by
  let event : Set (B × ℝ) := {z | z.1 ∈ good ∧ z.2 ∈ Set.Ioc (lo z.1) (hi z.1)}
  let ν := μ.prod (ProbabilityTheory.gaussianReal 0 1)
  let massFloor := (2 * T ^ (-(3 / 2 : ℝ))) * (Real.exp (-2) / Real.sqrt (2 * Real.pi))
  have hm : μ good * ENNReal.ofReal massFloor ≤ ν event :=
    bridge_gaussian_fibers μ good lo hi T A hT hA hA2 hGood hEvent hEndpoint
  have hm' := ENNReal.toReal_mono (measure_ne_top ν event) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [massFloor]; positivity)] at hm'
  refine (mul_le_mul_of_nonneg_right hm' (div_nonneg hf hc.le)).trans ?_
  exact continuous_axis_population_lower ν event x H floor cap hEvent hf hH
    (fun z hz => hAxis z hz.1 hz.2) hIntegrable

/-- The same continuous reference exponent controls the complete Volterra
integral from zero to the terminal time and hence the feedback loss. -/
theorem feedback_under_bridge_envelope
    (x S D : ℝ → ℝ) (T eta : ℝ) (hT : 1024 ≤ T) (hx : Continuous x) (hS : Continuous S)
    (hD : ∀ t, 0 ≤ D t) (hScale : eta * Real.exp (S T) ≤ Real.exp 1 * Real.sqrt T)
    (hVolterra : ∀ t ∈ Set.Icc 0 T, |x t| = eta * Real.exp (S t - D t))
    (hEarly : ∀ t ∈ Set.Icc 0 (3 * T / 4), S t - S T ≤ -(T ^ (3 / 2 : ℝ)) / 16)
    (hLate : ∀ t ∈ Set.Icc (3 * T / 4) T, S t - S T ≤ -(Real.sqrt T / 8) * (T - t)) :
    (∫ t in 0..T, (1 - Real.exp (-(T - t))) * (x t) ^ 2) ≤
      17 * (Real.exp 1) ^ 2 := by
  exact volterra_loss_bound x S D T eta ((by norm_num : (0 : ℝ) < 1024).trans_le hT)
    hD hx hS hScale hVolterra (volterra_tail_bound S T hT hS hEarly hLate)

end QuantumAlgorithmResearchTests.WienerSprintBridgeRegression
