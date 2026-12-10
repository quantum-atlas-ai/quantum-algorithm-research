import QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow
/-!
# Regularized Core Flow, Scale-Lipschitz Filter, and Tail-Residual Regression Tests

Strict consumer regression suite for `RegularizedCoreFlowModel.lean` and
`RegularizedCoreFlow.lean`:
1. Independently restated literal specifications for Proposition
   `prop:regularized-core-flow-fixed-point` of `sections/general_graph_normal_form.tex`
   (compact-support derivative kernel properties, scale-Lipschitz local filter and
   three-substep Dyson contraction, Picard-regularized connected-core trajectory
   remainders and suppressed Picard defect, and anchored commutator-tail residual
   decomposition).
2. Concrete compact-kernel and scale-Lipschitz consumer (`kernel_and_scale_lipschitz_consumer`)
   at `T_* = 1 / 4`, `t = 1 / 8`, `Δ = 3`, `μ = 2`, `μ' = 1`, `w_μ = 1 / 24`.
3. Concrete Picard-regularized trajectory and commutator-tail residual consumer
   (`regularized_trajectory_and_tail_consumer`) at `C_m = 6`, `C_tail = 4`, `ω = 1 / 2`,
   `T_* = 1`, `m = 2`, `N = 10`, `L_F = 1 / 3`, `C_{tail, m} = 5`, `C_sup = 8`.
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSRegularizedCoreFlow

open QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the compact-support derivative kernel
`κ_{1, loc, T_*}(t) = |t| / (exp(2 π |t|) - 1) - (t^2 / T_*) / (exp(2 π T_*) - 1)`
(`general_graph_normal_form.tex`, Eq. `eq:compact-positive-derivative-kernel`). -/
def CompactKernelSpec : Prop :=
  (∀ T_star t : ℝ, compactLocalDerivKernel T_star (-t) = compactLocalDerivKernel T_star t) ∧
  (∀ T_star : ℝ, 0 < T_star →
    compactLocalDerivKernel T_star T_star = 0 ∧
    compactLocalDerivKernel T_star (-T_star) = 0) ∧
  (∀ T_star t : ℝ,
    (t ^ 2 / T_star) / (Real.exp (2 * Real.pi * T_star) - 1) ≤
      |t| / (Real.exp (2 * Real.pi * |t|) - 1) →
    0 ≤ compactLocalDerivKernel T_star t) ∧
  (∀ T_star t : ℝ, 0 < T_star →
    compactLocalDerivKernel T_star t ≤ |t| / (Real.exp (2 * Real.pi * |t|) - 1))

theorem compact_kernel_spec_holds : CompactKernelSpec :=
  ⟨compactLocalDerivKernel_even,
   fun _ hT => ⟨compactLocalDerivKernel_boundary_pos hT, compactLocalDerivKernel_boundary_neg hT⟩,
   fun _ _ hsec => compactLocalDerivKernel_nonneg hsec,
   fun _ _ hT => compactLocalDerivKernel_le_full hT⟩

/-- Independently restated specification of the scale-Lipschitz local filter bound
and its three-substep Dyson contraction
(`general_graph_normal_form.tex`, Eq. `eq:scale-lipschitz-filter-and-flow-bound`). -/
def ScaleLipschitzFlowSpec : Prop :=
  (∀ (Δ : ℕ) (T_star μ μ_prime : ℝ),
    0 < T_star → μ_prime < μ →
    0 < localFilterScaleLipschitzFactor Δ T_star μ μ_prime) ∧
  (∀ (Δ : ℕ) (T_star μ μ_prime x₁ x₂ dW₁ dW₂ : ℝ),
    0 ≤ T_star → μ_prime < μ → 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ dW₁ → dW₁ ≤ dW₂ →
    0 ≤ localFilterDiffBound Δ T_star μ μ_prime x₁ dW₁ ∧
    localFilterDiffBound Δ T_star μ μ_prime x₁ dW₁ ≤
      localFilterDiffBound Δ T_star μ μ_prime x₂ dW₂) ∧
  (∀ (Δ : ℕ) (T_star μ μ_prime w_μ : ℝ),
    12 * ((Δ : ℝ) + 1) * T_star * w_μ / (μ - μ_prime) ≤ 1 / 2 →
    localFilterScaleLipschitzFactor Δ T_star μ μ_prime * w_μ ≤ 1 / (6 * Real.exp 1))

theorem scale_lipschitz_flow_spec_holds : ScaleLipschitzFlowSpec :=
  ⟨fun Δ _ _ _ hT hμ => localFilterScaleLipschitzFactor_pos Δ hT hμ,
   fun Δ _ _ _ _ _ _ _ hT hμ hx₁ hx dW₁ hdW =>
     ⟨localFilterDiffBound_nonneg Δ hT hμ hx₁ dW₁,
      localFilterDiffBound_mono Δ hT hμ hx₁ hx dW₁ hdW⟩,
   fun Δ _ _ _ _ hdyson => localFilterScaleLipschitzFactor_mul_w_le Δ hdyson⟩

/-- Independently restated specification of the Picard-regularized connected-core
trajectory remainder and suppressed Picard defect
(`general_graph_normal_form.tex`, Eqs. `eq:regularized-trajectory-core-and-operator-bounds`
and `eq:regularized-trajectory-picard-defect`). -/
def RegularizedCorePicardSpec : Prop :=
  (∀ (C_m C_tail T_star : ℝ) (m : ℕ),
    regularizedTrajectoryCoreRemainder C_m C_tail 0 T_star m = 0) ∧
  (∀ (C_m C_tail ω T_star : ℝ) (m : ℕ),
    1 ≤ m → 0 ≤ C_m → 0 ≤ C_tail →
    Real.exp (-2 * Real.pi * T_star) ≤ |ω| ^ (m - 1) →
    regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m ≤
      (C_m / ((m : ℝ) + 1) + C_tail / 2) * |ω| ^ (m + 1)) ∧
  (∀ (L_F C_m C_tail ω T_star picardRegCore diffCore : ℝ) (m : ℕ),
    0 ≤ L_F →
    picardRegCore ≤ flowScaleLipschitzBound L_F diffCore →
    diffCore ≤ regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m →
    picardRegCore ≤ regularizedTrajectoryPicardDefectBound L_F C_m C_tail ω T_star m)

theorem regularized_core_picard_spec_holds : RegularizedCorePicardSpec :=
  ⟨regularizedTrajectoryCoreRemainder_zero,
   fun _ _ _ _ _ hm hCm hCtail htail =>
     regularizedTrajectoryCoreRemainder_le_combined_pow hm hCm hCtail htail,
   fun _ _ _ _ _ _ _ m hL hlip hrem =>
     regularizedTrajectory_suppressed_picard_defect m hL hlip hrem⟩

/-- Independently restated specification of the anchored commutator-tail residual
decomposition (`general_graph_normal_form.tex`,
Eqs. `eq:generator-remainder-regularized-decomposition` and
`eq:anchored-normal-form-tail-defect-bounds`). -/
def GeneratorRemainderDecompositionSpec : Prop :=
  (∀ (C_tail_m C_sup ω T_star : ℝ) (N : ℕ),
    0 < T_star → 0 ≤ C_tail_m → 0 ≤ C_sup →
    0 ≤ anchoredTailDefectGlobalBound C_tail_m C_sup ω T_star N ∧
    anchoredTailDefectGlobalBound C_tail_m C_sup 0 T_star N = 0) ∧
  (∀ (C_m C_tail ω T_star deltaHNorm regDiffGlobalNorm deltaHRegNorm : ℝ) (m N : ℕ),
    deltaHNorm ≤ regDiffGlobalNorm + deltaHRegNorm →
    regDiffGlobalNorm ≤ regularizedTrajectoryGlobalRemainder C_m C_tail ω T_star m N →
    deltaHNorm ≤
      regularizedTrajectoryGlobalRemainder C_m C_tail ω T_star m N + deltaHRegNorm)

theorem generator_remainder_decomposition_spec_holds :
    GeneratorRemainderDecompositionSpec :=
  ⟨fun _ _ _ _ N hT hCt hCs =>
     ⟨anchoredTailDefectGlobalBound_nonneg N hT hCt hCs,
      anchoredTailDefectGlobalBound_zero N hT hCs⟩,
   fun _ _ _ _ _ _ _ m N htri hreg =>
     generator_remainder_regularized_decomposition m N htri hreg⟩

/-! ## 2. Concrete Kernel and Scale-Lipschitz Consumer -/

/-- Concrete instantiation of the compact derivative kernel at `T_* = 1 / 4`,
`t = 1 / 8` and the scale-Lipschitz local filter factor at `Δ = 3`, `T_* = 1 / 4`,
`μ = 2`, `μ' = 1`, `w_μ = 1 / 24` (where `12 * (Δ + 1) * T_* * w_μ / (μ - μ') = 1 / 2`). -/
theorem kernel_and_scale_lipschitz_consumer :
    compactLocalDerivKernel (1 / 4) (1 / 4) = 0 ∧
    compactLocalDerivKernel (1 / 4) (-(1 / 4)) = 0 ∧
    compactLocalDerivKernel (1 / 4) (-(1 / 8)) =
      compactLocalDerivKernel (1 / 4) (1 / 8) ∧
    compactLocalDerivKernel (1 / 4) (1 / 8) ≤
      |(1 / 8 : ℝ)| / (Real.exp (2 * Real.pi * |(1 / 8 : ℝ)|) - 1) ∧
    0 < localFilterScaleLipschitzFactor 3 (1 / 4) 2 1 ∧
    localFilterScaleLipschitzFactor 3 (1 / 4) 2 1 * (1 / 24) ≤
      1 / (6 * Real.exp 1) := by
  have hT : (0 : ℝ) < 1 / 4 := by norm_num
  have h_pos_bd := compactLocalDerivKernel_boundary_pos hT
  have h_neg_bd := compactLocalDerivKernel_boundary_neg hT
  have h_even := compactLocalDerivKernel_even (1 / 4) (1 / 8)
  have h_le := compactLocalDerivKernel_le_full (t := 1 / 8) hT
  have h_lf_pos := localFilterScaleLipschitzFactor_pos 3 (T_star := 1 / 4)
    (μ := 2) (μ_prime := 1) hT (by norm_num)
  have h_dyson :
      12 * ((3 : ℝ) + 1) * (1 / 4) * (1 / 24) / (2 - 1) ≤ 1 / 2 := by
    norm_num
  have h_contr := localFilterScaleLipschitzFactor_mul_w_le 3 h_dyson
  exact ⟨h_pos_bd, h_neg_bd, h_even, h_le, h_lf_pos, h_contr⟩

/-! ## 3. Concrete Regularized Trajectory and Tail-Residual Consumer -/

/-- Concrete instantiation of the Picard-regularized trajectory remainder,
suppressed Picard defect, and anchored commutator-tail residual bounds at
`C_m = 6`, `C_tail = 4`, `ω = 1 / 2`, `T_* = 1`, `m = 2`, `N = 10`, `L_F = 1 / 3`,
`C_{tail, m} = 5`, `C_sup = 8`. -/
theorem regularized_trajectory_and_tail_consumer :
    0 ≤ regularizedTrajectoryCoreRemainder 6 4 (1 / 2) 1 2 ∧
    0 ≤ regularizedTrajectoryGlobalRemainder 6 4 (1 / 2) 1 2 10 ∧
    regularizedTrajectoryCoreRemainder 6 4 0 1 2 = 0 ∧
    0 ≤ anchoredTailDefectGlobalBound 5 8 (1 / 2) 1 10 ∧
    anchoredTailDefectGlobalBound 5 8 0 1 10 = 0 := by
  have h_core_nonneg := regularizedTrajectoryCoreRemainder_nonneg
    (C_m := 6) (C_tail := 4) (ω := 1 / 2) (T_star := 1) 2
    (by norm_num) (by norm_num)
  have h_glob_nonneg := regularizedTrajectoryGlobalRemainder_nonneg
    (C_m := 6) (C_tail := 4) (ω := 1 / 2) (T_star := 1) 2 10
    (by norm_num) (by norm_num)
  have h_core_zero := regularizedTrajectoryCoreRemainder_zero 6 4 1 2
  have h_tail_nonneg := anchoredTailDefectGlobalBound_nonneg
    (C_tail_m := 5) (C_sup := 8) (ω := 1 / 2) (T_star := 1) 10
    (by norm_num) (by norm_num) (by norm_num)
  have h_tail_zero := anchoredTailDefectGlobalBound_zero
    (C_tail_m := 5) (C_sup := 8) (T_star := 1) 10
    (by norm_num) (by norm_num)
  exact ⟨h_core_nonneg, h_glob_nonneg, h_core_zero, h_tail_nonneg, h_tail_zero⟩

/-! ## 4. Axiom Audit -/

#print axioms compactLocalDerivKernel_even
#print axioms compactLocalDerivKernel_boundary_pos
#print axioms compactLocalDerivKernel_boundary_neg
#print axioms compactLocalDerivKernel_nonneg
#print axioms compactLocalDerivKernel_le_full
#print axioms localFilterScaleLipschitzFactor_pos
#print axioms localFilterDiffBound_mono
#print axioms localFilterScaleLipschitzFactor_mul_w_le
#print axioms regularizedTrajectoryCoreRemainder_zero
#print axioms regularizedTrajectoryCoreRemainder_le_combined_pow
#print axioms regularizedTrajectory_suppressed_picard_defect
#print axioms anchoredTailDefectGlobalBound_nonneg
#print axioms anchoredTailDefectGlobalBound_zero
#print axioms generator_remainder_regularized_decomposition
#print axioms compact_kernel_spec_holds
#print axioms scale_lipschitz_flow_spec_holds
#print axioms regularized_core_picard_spec_holds
#print axioms generator_remainder_decomposition_spec_holds
#print axioms kernel_and_scale_lipschitz_consumer
#print axioms regularized_trajectory_and_tail_consumer

end Qatlib.Tests.LCHSRegularizedCoreFlow
