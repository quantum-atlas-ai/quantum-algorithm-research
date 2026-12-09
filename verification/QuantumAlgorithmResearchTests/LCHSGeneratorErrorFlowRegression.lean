import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow
/-!
# Regression & Consumer Tests for Generator-Error Flow (`GeneratorErrorFlow`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `GeneratorErrorFlow.lean`.
2. Concrete consumer instantiations for the `κ_1(t)` tail bounds, the unconditional
   generator-error flow Riccati differential bound, and the connected-core locality of
   the inner trajectory `Y_{[m]}(ω, s)`.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSGeneratorErrorFlowRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow

/-! ## Section 1: Independent Theorem Signature Checks -/

def Kappa1TailSimpleBoundPosStatement : Prop :=
  ∀ T_star : ℝ, 0 < kappa1TailSimpleBound T_star

theorem kappa1TailSimpleBoundPos_holds : Kappa1TailSimpleBoundPosStatement :=
  kappa1TailSimpleBound_pos

def Kappa1TailRationalBoundPosStatement : Prop :=
  ∀ {T_star : ℝ}, 0 < T_star → 0 < kappa1TailRationalBound T_star

theorem kappa1TailRationalBoundPos_holds : Kappa1TailRationalBoundPosStatement :=
  @kappa1TailRationalBound_pos

def Kappa1TailExactLeRationalStatement : Prop :=
  ∀ {T_star kappaTStar li2Val : ℝ},
    0 ≤ T_star →
    kappaTStar ≤
      Real.exp (-2 * Real.pi * T_star) /
        (2 * Real.pi * (1 - Real.exp (-2 * Real.pi * T_star))) →
    li2Val ≤
      Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star)) →
    kappa1TailExact T_star kappaTStar li2Val ≤ kappa1TailRationalBound T_star

theorem kappa1TailExactLeRational_holds : Kappa1TailExactLeRationalStatement :=
  @kappa1TailExact_le_rational

def Kappa1TailSimpleBoundAntiStatement : Prop :=
  ∀ {T_1 T_2 : ℝ}, T_1 ≤ T_2 → kappa1TailSimpleBound T_2 ≤ kappa1TailSimpleBound T_1

theorem kappa1TailSimpleBoundAnti_holds : Kappa1TailSimpleBoundAntiStatement :=
  @kappa1TailSimpleBound_anti

def ErrorFlowCommutatorBoundNonnegStatement : Prop :=
  ∀ {commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ},
    0 ≤ commCMinus → 0 ≤ doubleCommHm →
    0 ≤ doubleCommDeltaH → 0 ≤ supTrajComm →
    0 ≤ deltaHNorm → 0 ≤ y0Norm →
    0 ≤ errorFlowCommutatorBound
          commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm

theorem errorFlowCommutatorBoundNonneg_holds : ErrorFlowCommutatorBoundNonnegStatement :=
  @errorFlowCommutatorBound_nonneg

def ErrorFlowTotalBoundNonnegStatement : Prop :=
  ∀ {picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ},
    0 ≤ picardNorm → 0 ≤ commCMinus → 0 ≤ doubleCommHm →
    0 ≤ doubleCommDeltaH → 0 ≤ supTrajComm →
    0 ≤ deltaHNorm → 0 ≤ y0Norm →
    0 ≤ errorFlowTotalBound
          picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm

theorem errorFlowTotalBoundNonneg_holds : ErrorFlowTotalBoundNonnegStatement :=
  @errorFlowTotalBound_nonneg

def ErrorFlowTotalBoundMonoStatement : Prop :=
  ∀ {picard₁ picard₂ cM₁ cM₂ dHm₁ dHm₂ dDH₁ dDH₂ sup₁ sup₂ T_star deltaHNorm y0Norm : ℝ},
    picard₁ ≤ picard₂ → cM₁ ≤ cM₂ →
    dHm₁ ≤ dHm₂ → dDH₁ ≤ dDH₂ → sup₁ ≤ sup₂ →
    errorFlowTotalBound picard₁ cM₁ dHm₁ dDH₁ sup₁ T_star deltaHNorm y0Norm ≤
      errorFlowTotalBound picard₂ cM₂ dHm₂ dDH₂ sup₂ T_star deltaHNorm y0Norm

theorem errorFlowTotalBoundMono_holds : ErrorFlowTotalBoundMonoStatement :=
  @errorFlowTotalBound_mono

def ErrorFlowTotalBoundLeRiccatiStatement : Prop :=
  ∀ {picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm
     L_minus L_hm L_traj L_quad T_star deltaHNorm y0Norm : ℝ},
    commCMinus ≤ L_minus * deltaHNorm →
    doubleCommHm ≤ L_hm * deltaHNorm →
    doubleCommDeltaH ≤ L_quad * deltaHNorm ^ 2 →
    supTrajComm ≤ L_traj * deltaHNorm →
    errorFlowTotalBound
        picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm ≤
      picardNorm +
        errorFlowRiccatiRate L_minus L_hm L_traj T_star y0Norm * deltaHNorm +
        (1 / 12) * L_quad * deltaHNorm ^ 2

theorem errorFlowTotalBoundLeRiccati_holds : ErrorFlowTotalBoundLeRiccatiStatement :=
  @errorFlowTotalBound_le_riccati

def InnerTrajectoryCoreBoundNonnegStatement : Prop :=
  ∀ {ρ y0CoreNorm : ℝ},
    ρ < 1 → 0 ≤ y0CoreNorm → 0 ≤ innerTrajectoryCoreBound ρ y0CoreNorm

theorem innerTrajectoryCoreBoundNonneg_holds : InnerTrajectoryCoreBoundNonnegStatement :=
  @innerTrajectoryCoreBound_nonneg

def InnerTrajectoryCoreBoundLeTwoMulStatement : Prop :=
  ∀ {ρ y0CoreNorm : ℝ},
    ρ ≤ 1 / 2 → 0 ≤ y0CoreNorm →
    innerTrajectoryCoreBound ρ y0CoreNorm ≤ 2 * y0CoreNorm

theorem innerTrajectoryCoreBoundLeTwoMul_holds : InnerTrajectoryCoreBoundLeTwoMulStatement :=
  @innerTrajectoryCoreBound_le_two_mul

def InnerTrajectoryGlobalNormBoundStatement : Prop :=
  ∀ {ρ μ_double_prime y0CoreNorm trajGlobalNorm trajCoreNorm : ℝ} (N : ℕ),
    ρ ≤ 1 / 2 → 0 ≤ y0CoreNorm →
    trajGlobalNorm ≤ Real.exp (-μ_double_prime) * trajCoreNorm * (N : ℝ) →
    trajCoreNorm ≤ innerTrajectoryCoreBound ρ y0CoreNorm →
    trajGlobalNorm ≤ innerTrajectoryGlobalBound μ_double_prime y0CoreNorm N

theorem innerTrajectoryGlobalNormBound_holds : InnerTrajectoryGlobalNormBoundStatement :=
  @innerTrajectory_global_norm_bound

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- `κ_1(t)` tail bound and Riccati generator-error flow consumer at
`T_1 = 1, T_2 = 2, picardNorm = 1 / 4, deltaHNorm = 2, y0Norm = 3`. -/
theorem kappa1_tail_and_riccati_consumer :
    0 < kappa1TailSimpleBound 1 ∧
    0 < kappa1TailRationalBound 1 ∧
    kappa1TailSimpleBound 2 ≤ kappa1TailSimpleBound 1 ∧
    0 ≤ errorFlowTotalBound (1 / 4) 2 6 12 6 1 2 3 ∧
    errorFlowTotalBound (1 / 4) 2 6 12 6 1 2 3 ≤
      (1 / 4) + errorFlowRiccatiRate 1 3 3 1 3 * 2 + (1 / 12) * 3 * (2 : ℝ) ^ 2 := by
  refine ⟨kappa1TailSimpleBound_pos 1,
    kappa1TailRationalBound_pos (by norm_num),
    kappa1TailSimpleBound_anti (by norm_num),
    errorFlowTotalBound_nonneg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    errorFlowTotalBound_le_riccati
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Connected-core inner trajectory locality consumer at
`ρ = 1 / 2, y0CoreNorm = 5, μ'' = 1, N = 25`. -/
theorem inner_trajectory_locality_consumer {trajGlobalNorm trajCoreNorm : ℝ}
    (h_glob : trajGlobalNorm ≤ Real.exp (-1) * trajCoreNorm * (25 : ℝ))
    (h_core : trajCoreNorm ≤ innerTrajectoryCoreBound (1 / 2) 5) :
    0 ≤ innerTrajectoryCoreBound (1 / 2) 5 ∧
    innerTrajectoryCoreBound (1 / 2) 5 ≤ 10 ∧
    trajGlobalNorm ≤ innerTrajectoryGlobalBound 1 5 25 := by
  have h_nonneg := innerTrajectoryCoreBound_nonneg (ρ := 1 / 2) (y0CoreNorm := 5)
    (by norm_num) (by norm_num)
  have h_two := innerTrajectoryCoreBound_le_two_mul (ρ := 1 / 2) (y0CoreNorm := 5)
    (by norm_num) (by norm_num)
  have h_ext := innerTrajectory_global_norm_bound 25
    (ρ := 1 / 2) (μ_double_prime := 1) (y0CoreNorm := 5)
    (by norm_num) (by norm_num) h_glob h_core
  refine ⟨h_nonneg, ?_, h_ext⟩
  linarith

/-! ## Section 3: Axiom Audit -/

#print axioms kappa1TailSimpleBound_pos
#print axioms kappa1TailRationalBound_pos
#print axioms kappa1TailExact_le_rational
#print axioms kappa1TailSimpleBound_anti
#print axioms errorFlowCommutatorBound_nonneg
#print axioms errorFlowTotalBound_nonneg
#print axioms errorFlowTotalBound_mono
#print axioms errorFlowTotalBound_le_riccati
#print axioms innerTrajectoryCoreBound_nonneg
#print axioms innerTrajectoryCoreBound_le_two_mul
#print axioms innerTrajectory_global_norm_bound
#print axioms kappa1_tail_and_riccati_consumer
#print axioms inner_trajectory_locality_consumer

end QuantumAlgorithmResearchTests.LCHSGeneratorErrorFlowRegression
