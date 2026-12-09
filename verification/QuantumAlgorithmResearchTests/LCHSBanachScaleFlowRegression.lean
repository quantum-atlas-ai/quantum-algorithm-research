import QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow
/-!
# Regression & Consumer Tests for Banach-Scale Flow (`BanachScaleFlow`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `BanachScaleFlow.lean`.
2. Concrete consumer instantiations for Ovsyannikov step-splitting, Dyson contraction at
   `ρ = 1/2`, and the finite-horizon right-logarithmic flow map extensive `O(N)` bound.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSBanachScaleFlowRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow

/-! ## Section 1: Independent Theorem Signature Checks -/

def OvsyannikovStepWidthPosStatement : Prop :=
  ∀ {μ μ' : ℝ} {k : ℕ}, μ' < μ → 1 ≤ k → 0 < ovsyannikovStepWidth μ μ' k

theorem ovsyannikovStepWidthPos_holds : OvsyannikovStepWidthPosStatement :=
  @ovsyannikovStepWidth_pos

def MulOvsyannikovStepWidthStatement : Prop :=
  ∀ (μ μ' : ℝ) {k : ℕ}, 1 ≤ k → (k : ℝ) * ovsyannikovStepWidth μ μ' k = μ - μ'

theorem mulOvsyannikovStepWidth_holds : MulOvsyannikovStepWidthStatement :=
  @mul_ovsyannikovStepWidth

def SuccPowLeExpOneMulPowStatement : Prop :=
  ∀ k : ℕ, ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k

theorem succPowLeExpOneMulPow_holds : SuccPowLeExpOneMulPowStatement :=
  succ_pow_le_exp_one_mul_pow

def PowSelfLeExpMulFactorialStatement : Prop :=
  ∀ k : ℕ, (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ)

theorem powSelfLeExpMulFactorial_holds : PowSelfLeExpMulFactorialStatement :=
  pow_self_le_exp_mul_factorial

def FactorialPowerRatioLeOneStatement : Prop :=
  ∀ k : ℕ, factorialPowerRatio k ≤ 1

theorem factorialPowerRatioLeOne_holds : FactorialPowerRatioLeOneStatement :=
  factorialPowerRatio_le_one

def OvsyannikovSymBoundLeScaleBoundStatement : Prop :=
  ∀ {Δ μ μ' w_μ w_μ' x_μ x_μ' : ℝ},
    0 ≤ Δ → μ' < μ →
    0 ≤ w_μ' → w_μ' ≤ w_μ →
    0 ≤ x_μ' → x_μ' ≤ x_μ →
    ovsyannikovSymBound Δ μ μ' w_μ w_μ' x_μ x_μ' ≤
      ovsyannikovScaleBound Δ μ μ' w_μ x_μ

theorem ovsyannikovSymBoundLeScaleBound_holds : OvsyannikovSymBoundLeScaleBoundStatement :=
  @ovsyannikovSymBound_le_scaleBound

def OvsyannikovIteratedSimplexTermEqStatement : Prop :=
  ∀ (Δ T_star μ μ' w_μ : ℝ) (k : ℕ),
    ovsyannikovIteratedSimplexTerm Δ T_star μ μ' w_μ k =
      factorialPowerRatio k * (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k

theorem ovsyannikovIteratedSimplexTermEq_holds : OvsyannikovIteratedSimplexTermEqStatement :=
  ovsyannikovIteratedSimplexTerm_eq

def OvsyannikovIteratedSimplexTermLeDysonRatioPowStatement : Prop :=
  ∀ {Δ T_star μ μ' w_μ : ℝ} (k : ℕ),
    0 ≤ ovsyannikovDysonRatio Δ T_star μ μ' w_μ →
    ovsyannikovIteratedSimplexTerm Δ T_star μ μ' w_μ k ≤
      (ovsyannikovDysonRatio Δ T_star μ μ' w_μ) ^ k

theorem ovsyannikovIteratedSimplexTermLeDysonRatioPow_holds :
    OvsyannikovIteratedSimplexTermLeDysonRatioPowStatement :=
  @ovsyannikovIteratedSimplexTerm_le_dysonRatio_pow

def BanachScalePartialDysonFilterSumLeBoundStatement : Prop :=
  ∀ {ρ x_μ : ℝ},
    0 ≤ ρ → ρ < 1 → 0 ≤ x_μ →
    ∀ K : ℕ, banachScalePartialDysonFilterSum ρ x_μ K ≤ banachScaleDysonFilterBound ρ x_μ

theorem banachScalePartialDysonFilterSumLeBound_holds :
    BanachScalePartialDysonFilterSumLeBoundStatement :=
  @banachScalePartialDysonFilterSum_le_bound

def BanachScaleDysonFilterBoundLeOneSixthStatement : Prop :=
  ∀ {ρ x_μ : ℝ},
    ρ ≤ 1 / 2 → 0 ≤ x_μ →
    banachScaleDysonFilterBound ρ x_μ ≤ (1 / 6 : ℝ) * x_μ

theorem banachScaleDysonFilterBoundLeOneSixth_holds :
    BanachScaleDysonFilterBoundLeOneSixthStatement :=
  @banachScaleDysonFilterBound_le_one_sixth

def OuterDoubleCommFactorLeFourPerturbedAdLossFactorSqStatement : Prop :=
  ∀ {Δ T ν_2 w_μ : ℝ},
    0 ≤ Δ → 0 ≤ T → 0 < ν_2 → 0 ≤ w_μ →
    outerDoubleCommFactor Δ T ν_2 w_μ ≤ 4 * (perturbedAdLossFactor Δ T ν_2 w_μ) ^ 2

theorem outerDoubleCommFactorLeFourPerturbedAdLossFactorSq_holds :
    OuterDoubleCommFactorLeFourPerturbedAdLossFactorSqStatement :=
  @outerDoubleCommFactor_le_four_perturbedAdLossFactor_sq

def FiniteHorizonFlowCoreBoundNonnegStatement : Prop :=
  ∀ {Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ : ℝ},
    0 ≤ Δ → 0 ≤ T → 0 < ν_1 → 0 < ν_2 →
    0 ≤ w_μ → ρ < 1 →
    0 ≤ cPlus_μ'' → 0 ≤ cMinus_μ → 0 ≤ cPlus_μ →
    0 ≤ finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ

theorem finiteHorizonFlowCoreBoundNonneg_holds : FiniteHorizonFlowCoreBoundNonnegStatement :=
  @finiteHorizonFlowCoreBound_nonneg

def FiniteHorizonFlowCoreBoundMonoWStatement : Prop :=
  ∀ {Δ T ν_1 ν_2 w₁ w₂ ρ cPlus_μ'' cMinus_μ cPlus_μ : ℝ},
    0 ≤ Δ → 0 ≤ T → 0 < ν_1 → 0 < ν_2 →
    0 ≤ w₁ → w₁ ≤ w₂ → ρ < 1 →
    0 ≤ cMinus_μ → 0 ≤ cPlus_μ →
    finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w₁ ρ cPlus_μ'' cMinus_μ cPlus_μ ≤
      finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w₂ ρ cPlus_μ'' cMinus_μ cPlus_μ

theorem finiteHorizonFlowCoreBoundMonoW_holds : FiniteHorizonFlowCoreBoundMonoWStatement :=
  @finiteHorizonFlowCoreBound_mono_w

def FiniteHorizonFlowExtensiveOperatorNormBoundStatement : Prop :=
  ∀ {Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ μ'' yNorm yCore N : ℝ},
    1 ≤ μ'' → 0 ≤ N → 0 ≤ yCore →
    yNorm ≤ Real.exp (-μ'') * yCore * N →
    yCore ≤ finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ →
    yNorm ≤
      Real.exp (-1) *
        finiteHorizonFlowCoreBound Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ * N

theorem finiteHorizonFlowExtensiveOperatorNormBound_holds :
    FiniteHorizonFlowExtensiveOperatorNormBoundStatement :=
  @finiteHorizonFlow_extensive_operator_norm_bound

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Step-splitting and Dyson contraction consumer at `Δ = 3, T_* = 1 / 32, μ = 2, μ' = 1, w_μ = 1`
(where `ρ = 1 / 2` and `x_μ = 6`): verifies step-width positivity, factorial-power cancellation,
the `k = 2` simplex Dyson bound, and the partial Dyson filter contraction `≤ (1 / 6) * 6 = 1`. -/
theorem banach_scale_dyson_contraction_consumer :
    0 < ovsyannikovStepWidth 2 1 3 ∧
    (3 : ℝ) * ovsyannikovStepWidth 2 1 3 = 1 ∧
    factorialPowerRatio 3 ≤ 1 ∧
    ovsyannikovDysonRatio 3 (1 / 32) 2 1 1 = 1 / 2 ∧
    ovsyannikovIteratedSimplexTerm 3 (1 / 32) 2 1 1 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
    banachScalePartialDysonFilterSum (1 / 2) 6 4 ≤ 1 := by
  have h_pos : 0 < ovsyannikovStepWidth 2 1 3 :=
    ovsyannikovStepWidth_pos (by norm_num) (by decide)
  have h_mul : (3 : ℝ) * ovsyannikovStepWidth 2 1 3 = 1 :=
    (mul_ovsyannikovStepWidth 2 1 (k := 3) (by decide)).trans (by norm_num)
  have h_fac := factorialPowerRatio_le_one 3
  have h_rho : ovsyannikovDysonRatio 3 (1 / 32) 2 1 1 = 1 / 2 := by
    unfold ovsyannikovDysonRatio
    norm_num
  have h_iter : ovsyannikovIteratedSimplexTerm 3 (1 / 32) 2 1 1 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h := ovsyannikovIteratedSimplexTerm_le_dysonRatio_pow
      (Δ := 3) (T_star := 1 / 32) (μ := 2) (μ' := 1) (w_μ := 1) 2
      (by rw [h_rho]; norm_num)
    rwa [h_rho] at h
  have h_sum_le := banachScalePartialDysonFilterSum_le_bound
    (ρ := 1 / 2) (x_μ := 6) (by norm_num) (by norm_num) (by norm_num) 4
  have h_sixth := banachScaleDysonFilterBound_le_one_sixth
    (ρ := 1 / 2) (x_μ := 6) (by norm_num) (by norm_num)
  refine ⟨h_pos, h_mul, h_fac, h_rho, h_iter, ?_⟩
  linarith

/-- Finite-horizon right-logarithmic flow map consumer at `Δ = 3, T = 1, ν_1 = 1, ν_2 = 1, ρ = 1 / 2`:
verifies nonnegativity, monotonicity in `w_μ` from `w₁ = 1 / 2` to `w₂ = 1`, and the extensive
global operator-norm bound at `μ'' = 3 / 2 ≥ 1`. -/
theorem finite_horizon_flow_extensive_consumer {yNorm yCore N : ℝ}
    (hN : 0 ≤ N) (hyCore0 : 0 ≤ yCore)
    (hyNorm : yNorm ≤ Real.exp (-(3 / 2 : ℝ)) * yCore * N)
    (hyCore : yCore ≤ finiteHorizonFlowCoreBound 3 1 1 1 (1 / 2) (1 / 2) 2 1 2) :
    0 ≤ finiteHorizonFlowCoreBound 3 1 1 1 (1 / 2) (1 / 2) 2 1 2 ∧
    finiteHorizonFlowCoreBound 3 1 1 1 (1 / 2) (1 / 2) 2 1 2 ≤
      finiteHorizonFlowCoreBound 3 1 1 1 1 (1 / 2) 2 1 2 ∧
    yNorm ≤ Real.exp (-1) * finiteHorizonFlowCoreBound 3 1 1 1 1 (1 / 2) 2 1 2 * N := by
  have h_nonneg := finiteHorizonFlowCoreBound_nonneg
    (Δ := 3) (T := 1) (ν_1 := 1) (ν_2 := 1) (w_μ := 1 / 2) (ρ := 1 / 2)
    (cPlus_μ'' := 2) (cMinus_μ := 1) (cPlus_μ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_mono := finiteHorizonFlowCoreBound_mono_w
    (Δ := 3) (T := 1) (ν_1 := 1) (ν_2 := 1) (w₁ := 1 / 2) (w₂ := 1) (ρ := 1 / 2)
    (cPlus_μ'' := 2) (cMinus_μ := 1) (cPlus_μ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_ext := finiteHorizonFlow_extensive_operator_norm_bound
    (μ'' := 3 / 2) (by norm_num) hN hyCore0 hyNorm (hyCore.trans h_mono)
  exact ⟨h_nonneg, h_mono, h_ext⟩

/-! ## Section 3: Axiom Audit -/

#print axioms ovsyannikovStepWidth_pos
#print axioms mul_ovsyannikovStepWidth
#print axioms succ_pow_le_exp_one_mul_pow
#print axioms pow_self_le_exp_mul_factorial
#print axioms factorialPowerRatio_nonneg
#print axioms factorialPowerRatio_le_one
#print axioms ovsyannikovScaleLossFactor_pos
#print axioms ovsyannikovSymBound_le_scaleBound
#print axioms zeroFieldAdLossBound_le_double
#print axioms ovsyannikovIteratedSimplexTerm_eq
#print axioms ovsyannikovIteratedSimplexTerm_le_dysonRatio_pow
#print axioms one_sub_mul_geom_sum
#print axioms geom_sum_le_inv_one_sub
#print axioms banachScalePartialDysonFilterSum_le_bound
#print axioms banachScaleDysonFilterBound_le_one_sixth
#print axioms outerDoubleCommFactor_le_four_perturbedAdLossFactor_sq
#print axioms finiteHorizonFlowCoreBound_nonneg
#print axioms finiteHorizonFlowCoreBound_mono_w
#print axioms finiteHorizonFlow_extensive_operator_norm_bound
#print axioms banach_scale_dyson_contraction_consumer
#print axioms finite_horizon_flow_extensive_consumer

end QuantumAlgorithmResearchTests.LCHSBanachScaleFlowRegression
