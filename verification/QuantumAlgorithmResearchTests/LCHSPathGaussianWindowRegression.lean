import QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow
/-!
# Bounded-Component and Uniform Open-Path Output-Window Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `PathGaussianWindowModel.lean` and `PathGaussianWindow.lean`
(Proposition `prop:bounded-component-window` and Theorem `thm:uniform-open-path-window` of
`output_window_scaling.tex`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSPathGaussianWindowRegression

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Proposition `prop:bounded-component-window`:
component Schur channel sum sandwich, single/multi-component quadratic decay dominance,
product survival lower bound, and logarithmic polynomial-window criterion. -/
def BoundedComponentWindowSpec : Prop :=
  (∀ (C : Finset (Fin 3)) (channelWeight : Fin 3 → ℝ) (d_min d_max : ℝ),
    (∀ v ∈ C, d_min ≤ channelWeight v) →
    (∀ v ∈ C, channelWeight v ≤ d_max) →
    (C.card : ℝ) * d_min ≤ componentSchurCoeff C channelWeight ∧
    componentSchurCoeff C channelWeight ≤ (C.card : ℝ) * d_max) ∧
  (∀ (c2 η C3 ω : ℝ) (m_bad : ℕ),
    0 ≤ c2 → 0 ≤ η → C3 * |ω| ≤ (1 / 2) * c2 * η →
    0 ≤ (1 / 2) * c2 * η * ω ^ 2 ∧
    (1 / 2) * c2 * η * ω ^ 2 ≤ componentDecayExponent c2 η C3 ω ∧
    badComponentsTotalExponent c2 η m_bad ω ≤
      (m_bad : ℝ) * componentDecayExponent c2 η C3 ω) ∧
  (∀ (R : ℕ) (survival : Fin R → ℝ) (η₀ c p_log_N ω : ℝ) (m_bad : ℕ),
    0 ≤ η₀ → (∀ r : Fin R, η₀ ≤ survival r) →
    η₀ ^ R ≤ (∏ r : Fin R, survival r) ∧
    (Real.exp (-p_log_N) ≤ Real.exp (-c * (m_bad : ℝ) * ω ^ 2) ↔
      c * (m_bad : ℝ) * ω ^ 2 ≤ p_log_N))

theorem boundedComponentWindowSpec_holds : BoundedComponentWindowSpec :=
  ⟨fun C channelWeight _ _ hmin hmax =>
     componentSchurCoeff_sandwich C channelWeight hmin hmax,
   fun _ _ _ _ m_bad hc2 hη hω => component_decay_dominance m_bad hc2 hη hω,
   fun R survival _ _ _ _ m_bad hη0 hsurv =>
     component_product_survival_and_window_iff R survival m_bad hη0 hsurv⟩

/-- Literal specification of the open-path single-particle perturbation and iterated Schwarz
product bounds (Theorem `thm:uniform-open-path-window`, lines 218–294). -/
def OpenPathPerturbationAndSchwarzSpec : Prop :=
  (∀ c_T T zMax : ℝ,
    0 < c_T → 0 < T → zMax ≤ pathDiskRadius c_T T →
    0 < pathDiskRadius c_T T ∧
    pathDiskRadius c_T T ≤ 1 / 4 ∧
    pathDiskRadius c_T T ≤ c_T / (12 * T) ∧
    T * pathDiagonalDefectNorm zMax ≤ c_T / 6) ∧
  (∀ (N : ℕ) (ω r_T : ℝ),
    3 ≤ N → 0 < r_T → |ω| ≤ r_T →
    schwarzProductFactor N (fun _ => ω) r_T = (|ω| / r_T) ^ N ∧
    0 ≤ (|ω| / r_T) ^ N ∧
    (|ω| / r_T) ^ N ≤ (|ω| / r_T) ^ 3)

theorem openPathPerturbationAndSchwarzSpec_holds :
    OpenPathPerturbationAndSchwarzSpec :=
  ⟨fun _ _ _ hc hT hz => pathDiskRadius_pos_and_defect_bound hc hT hz,
   fun N _ _ hN hr hω => schwarz_uniform_product_bound N hN hr hω⟩

/-- Literal specification of the open-path quadratic coefficient `Θ_N = 2 d₂ + (N - 2) d₄`
and uniform-in-`N` decay exponent bound (Theorem `thm:uniform-open-path-window`,
lines 301–314). -/
def OpenPathThetaAndUniformDecaySpec : Prop :=
  (∀ (N : ℕ) (d2 d4 : ℝ), 2 ≤ N →
    (N : ℝ) * min d2 d4 ≤ openPathTheta N d2 d4 ∧
    openPathTheta N d2 d4 ≤ (N : ℝ) * max d2 d4 ∧
    openPathTheta 2 d2 d4 = 2 * d2 ∧
    openPathTheta 3 d2 d4 = pathThetaP3 d2 d4 ∧
    openPathTheta 6 d2 d4 = pathThetaP6 d2 d4 ∧
    2 * openPathTheta 3 d2 d4 - openPathTheta 6 d2 d4 = 2 * (d2 - d4)) ∧
  (∀ (N : ℕ) (d2 d4 C_T_prime ω : ℝ),
    2 ≤ N → C_T_prime * |ω| ≤ (1 / 2) * min d2 d4 →
    ((1 / 2) * min d2 d4) * (N : ℝ) * ω ^ 2 ≤
      openPathDecayExponent N d2 d4 C_T_prime ω ∧
    ((1 / 4) * min d2 d4) * (N : ℝ) * ω ^ 2 ≤
      (1 / 2) * openPathDecayExponent N d2 d4 C_T_prime ω)

theorem openPathThetaAndUniformDecaySpec_holds :
    OpenPathThetaAndUniformDecaySpec :=
  ⟨openPathTheta_sandwich_and_special_values,
   fun N _ _ _ _ hN hω => openPath_uniform_decay_exponent_bound N hN hω⟩

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete bounded-component consumer on `Fin 3` (`channelWeight = ![1 / 3, 1 / 5, 1 / 3]`,
`d_min = 1 / 5, d_max = 1 / 3`) and decay dominance at `c2 = 1 / 2, η = 1 / 5, C3 = 1,
ω = 1 / 20, m_bad = 6`. -/
noncomputable def sampleComponentWeights : Fin 3 → ℝ := ![1 / 3, 1 / 5, 1 / 3]

theorem concrete_bounded_component_consumer :
    (3 : ℝ) * (1 / 5) ≤ componentSchurCoeff Finset.univ sampleComponentWeights ∧
    componentSchurCoeff Finset.univ sampleComponentWeights ≤ (3 : ℝ) * (1 / 3) ∧
    badComponentsTotalExponent (1 / 2) (1 / 5) 6 (1 / 20) ≤
      (6 : ℝ) * componentDecayExponent (1 / 2) (1 / 5) 1 (1 / 20) ∧
    (3 / 4 : ℝ) ^ 2 ≤ (∏ _r : Fin 2, (3 / 4 : ℝ)) := by
  have hmin : ∀ v ∈ (Finset.univ : Finset (Fin 3)), (1 / 5 : ℝ) ≤ sampleComponentWeights v := by
    intro v _
    fin_cases v <;> norm_num [sampleComponentWeights]
  have hmax : ∀ v ∈ (Finset.univ : Finset (Fin 3)), sampleComponentWeights v ≤ (1 / 3 : ℝ) := by
    intro v _
    fin_cases v <;> norm_num [sampleComponentWeights]
  have hsand := componentSchurCoeff_sandwich Finset.univ sampleComponentWeights hmin hmax
  have hdom := (component_decay_dominance 6
    (c2 := 1 / 2) (η := 1 / 5) (C3 := 1) (ω := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num [abs_of_pos])).2.2
  have hprod := (component_product_survival_and_window_iff 2 (fun _ => (3 / 4 : ℝ))
    (η₀ := 3 / 4) (c := 1) (p_log_N := 1) (ω := 1) 6
    (by norm_num) (fun _ => le_rfl)).1
  simpa using And.intro hsand.1 (And.intro hsand.2 (And.intro hdom hprod))

/-- Concrete polydisk radius & iterated Schwarz product consumer at `c_T = 1 / 20, T = 1,
zMax = 1 / 240`, and `N = 5, ω = 1 / 8, r_T = 1 / 4`:
`pathDiskRadius (1 / 20) 1 = 1 / 240`, `1 * pathDiagonalDefectNorm (1 / 240) ≤ 1 / 120`, and
`schwarzProductFactor 5 (fun _ => 1 / 8) (1 / 4) = 1 / 32 ≤ 1 / 8`. -/
theorem concrete_disk_radius_and_schwarz_consumer :
    pathDiskRadius (1 / 20) 1 = 1 / 240 ∧
    (1 : ℝ) * pathDiagonalDefectNorm (1 / 240) ≤ (1 / 20 : ℝ) / 6 ∧
    schwarzProductFactor 5 (fun _ => (1 / 8 : ℝ)) (1 / 4) = 1 / 32 ∧
    (|(1 / 8 : ℝ)| / (1 / 4)) ^ 5 ≤ (|(1 / 8 : ℝ)| / (1 / 4)) ^ 3 := by
  have hrad : pathDiskRadius (1 / 20) 1 = 1 / 240 := by
    unfold pathDiskRadius
    norm_num
  have hdef := (pathDiskRadius_pos_and_defect_bound
    (c_T := 1 / 20) (T := 1) (zMax := 1 / 240)
    (by norm_num) (by norm_num) (by rw [hrad])).2.2.2
  have hsch := schwarz_uniform_product_bound 5
    (ω := 1 / 8) (r_T := 1 / 4) (by decide) (by norm_num) (by norm_num [abs_of_pos])
  have heval : (|(1 / 8 : ℝ)| / (1 / 4)) ^ 5 = 1 / 32 := by
    norm_num [abs_of_pos]
  exact ⟨hrad, hdef, hsch.1.trans heval, hsch.2.2⟩

/-- Concrete open-path `Θ_N` and uniform decay consumer at `N = 2, 3, 6, 10`,
`d2 = 1 / 3, d4 = 1 / 5, C_T_prime = 1, ω = 1 / 10`:
`openPathTheta 2 (1 / 3) (1 / 5) = 2 / 3`,
`openPathTheta 3 (1 / 3) (1 / 5) = 13 / 15`,
`openPathTheta 6 (1 / 3) (1 / 5) = 22 / 15`,
`openPathTheta 10 (1 / 3) (1 / 5) = 34 / 15`,
`2 ≤ openPathTheta 10 (1 / 3) (1 / 5) ≤ 10 / 3`, and
`((1 / 4) * min (1 / 3) (1 / 5)) * 10 * (1 / 10)² ≤ (1 / 2) * openPathDecayExponent 10 (1 / 3) (1 / 5) 1 (1 / 10)`. -/
theorem concrete_openPath_theta_and_decay_consumer :
    openPathTheta 2 (1 / 3) (1 / 5) = 2 / 3 ∧
    openPathTheta 3 (1 / 3) (1 / 5) = 13 / 15 ∧
    openPathTheta 6 (1 / 3) (1 / 5) = 22 / 15 ∧
    openPathTheta 10 (1 / 3) (1 / 5) = 34 / 15 ∧
    (10 : ℝ) * min (1 / 3) (1 / 5) ≤ openPathTheta 10 (1 / 3) (1 / 5) ∧
    openPathTheta 10 (1 / 3) (1 / 5) ≤ (10 : ℝ) * max (1 / 3) (1 / 5) ∧
    ((1 / 4 : ℝ) * min (1 / 3) (1 / 5)) * (10 : ℝ) * (1 / 10 : ℝ) ^ 2 ≤
      (1 / 2) * openPathDecayExponent 10 (1 / 3) (1 / 5) 1 (1 / 10) := by
  have htheta := openPathTheta_sandwich_and_special_values 10 (1 / 3) (1 / 5) (by decide)
  have hdec := (openPath_uniform_decay_exponent_bound 10
    (d2 := 1 / 3) (d4 := 1 / 5) (C_T_prime := 1) (ω := 1 / 10)
    (by decide) (by norm_num [abs_of_pos])).2
  refine ⟨?_, ?_, ?_, ?_, htheta.1, htheta.2.1, hdec⟩
  · unfold openPathTheta; norm_num
  · unfold openPathTheta; norm_num
  · unfold openPathTheta; norm_num
  · unfold openPathTheta; norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms componentSchurCoeff_sandwich
#print axioms component_decay_dominance
#print axioms component_product_survival_and_window_iff
#print axioms pathDiskRadius_pos_and_defect_bound
#print axioms schwarz_uniform_product_bound
#print axioms openPathTheta_sandwich_and_special_values
#print axioms openPath_uniform_decay_exponent_bound
#print axioms boundedComponentWindowSpec_holds
#print axioms openPathPerturbationAndSchwarzSpec_holds
#print axioms openPathThetaAndUniformDecaySpec_holds
#print axioms concrete_bounded_component_consumer
#print axioms concrete_disk_radius_and_schwarz_consumer
#print axioms concrete_openPath_theta_and_decay_consumer

end QuantumAlgorithmResearchTests.LCHSPathGaussianWindowRegression
