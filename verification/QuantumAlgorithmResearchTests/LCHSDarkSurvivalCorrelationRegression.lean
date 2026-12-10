import QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation
/-!
# Global Bit-Flip Parity Diagonalization, Dark Survival Transfer, and Edge-Correlation Dressing — Regression Tests

Strict consumer regression suite for `DarkSurvivalCorrelationModel.lean` and
`DarkSurvivalCorrelation.lean`:
1. Independently restated literal specifications for Proposition
   `prop:dark-survival-and-pauli-correlation-transfer` of `sections/general_graph_normal_form.tex`
   (global bit-flip parity block diagonalization and high-order geometric parity-splitting
   suppression, Peierls–Bogoliubov dark survival ordering and end-to-end survival probability
   transfer, and first-order Duhamel bright-subspace leakage with two-point `Z_u Z_v`
   cut-edge frustration dressing).
2. Concrete parity-splitting and dark survival transfer consumer
   (`parity_splitting_and_survival_consumer`).
3. Concrete bright-subspace leakage and two-point cut-dressing consumer
   (`bright_leakage_and_cut_dressing_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSDarkSurvivalCorrelation

open QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of global bit-flip parity diagonalization and
high-order geometric parity-splitting suppression
(`general_graph_normal_form.tex`, Eqs. `eq:global-bit-flip-parity-commutation` and
`eq:schur-parity-splitting-geometric-bound`). -/
def ParityDiagonalizationAndSplittingSpec : Prop :=
  (∀ a_pm : ℝ, a_pm = -a_pm → a_pm = 0) ∧
  (∀ a00 a01 : ℝ, (a00 + a01) - (a00 - a01) = 2 * a01) ∧
  (∀ (T dStar N ω normHdb normWbb : ℝ) (rStar : ℕ),
    0 < T → 0 ≤ dStar → 0 ≤ N → 0 ≤ normWbb →
    0 ≤ schurParitySplittingBound T dStar N ω normHdb normWbb rStar ∧
    schurParitySplittingBound T dStar N ω normHdb normWbb rStar ≤
      (normHdb ^ 2 / T) * (normWbb / (4 * T)) ^ rStar) ∧
  (∀ (T dStar N ω normHdb normWbb : ℝ) (rStar : ℕ),
    0 < T → 0 ≤ dStar → 0 ≤ N → 0 ≤ normWbb → normWbb ≤ 2 * T →
    schurParitySplittingBound T dStar N ω normHdb normWbb rStar ≤
      (normHdb ^ 2 / T) * (1 / 2 : ℝ) ^ rStar)

theorem parity_diagonalization_and_splitting_spec_holds :
    ParityDiagonalizationAndSplittingSpec :=
  ⟨fun _ h => parityOffDiag_eq_zero h,
   parityEigenvalueDiff_eq_two_offDiag,
   fun _ _ _ _ _ _ rStar hT hd hN hW =>
     ⟨schurParitySplittingBound_nonneg rStar hT hd hN hW,
      schurParitySplittingBound_le_inv_T rStar hT hd hN hW⟩,
   fun _ _ _ _ _ _ rStar hT hd hN hW0 hWle =>
     schurParitySplittingBound_geometric_decay rStar hT hd hN hW0 hWle⟩

/-- Independently restated specification of Peierls–Bogoliubov dark survival ordering
and end-to-end survival probability transfer
(`general_graph_normal_form.tex`, Eqs. `eq:peierls-bogoliubov-dark-survival-ordering`
and `eq:end-to-end-dark-survival-transfer`). -/
def DarkSurvivalTransferSpec : Prop :=
  (∀ dStar N ω lambda_Schur lambda_dd normHdd τ_m : ℝ,
    (dStar / 4) * N * ω ^ 2 ≤ lambda_Schur →
    lambda_Schur ≤ lambda_dd →
    lambda_dd ≤ normHdd →
    Real.exp (-lambda_dd) ≤ τ_m →
    τ_m ≤ Real.exp (-(dStar / 4) * N * ω ^ 2) →
    Real.exp (-normHdd) ≤ Real.exp (-lambda_dd) ∧
    Real.exp (-lambda_dd) ≤ min τ_m (Real.exp (-lambda_Schur)) ∧
    max τ_m (Real.exp (-lambda_Schur)) ≤ Real.exp (-(dStar / 4) * N * ω ^ 2)) ∧
  (∀ T dStar N ω normDeltaH normHdb τ_exact τ_m τ_dd : ℝ,
    |τ_exact - τ_m| ≤
      ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH →
    |τ_m - τ_dd| ≤
      ((2 * T - 1 + Real.exp (-2 * T)) / (4 * T ^ 2)) *
        Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2 →
    |τ_exact - τ_dd| ≤ endToEndSurvivalTransferDD T dStar N ω normDeltaH normHdb) ∧
  (∀ T dStar N ω normDeltaH normHdb normHdd normDeltaS τ_exact τ_m τ_Schur : ℝ,
    |τ_exact - τ_m| ≤
      ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH →
    |τ_m - τ_Schur| ≤
      (normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2) *
        (1 + normHdd + normHdb + normDeltaS) *
        Real.exp (-(dStar / 4) * N * ω ^ 2) →
    |τ_exact - τ_Schur| ≤
      endToEndSurvivalTransferSchur T dStar N ω normDeltaH normHdb normHdd normDeltaS)

theorem dark_survival_transfer_spec_holds : DarkSurvivalTransferSpec :=
  ⟨fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 =>
     peierls_bogoliubov_dark_survival_ordering h1 h2 h3 h4 h5,
   fun _ _ _ _ _ _ _ _ _ hgen hdec => endToEnd_dark_survival_transfer_dd hgen hdec,
   fun _ _ _ _ _ _ _ _ _ _ _ hgen hschur =>
     endToEnd_dark_survival_transfer_schur hgen hschur⟩

/-- Independently restated specification of first-order Duhamel bright-subspace leakage
and two-point `Z_u Z_v` cut-edge frustration dressing
(`general_graph_normal_form.tex`, Eqs. `eq:bright-leakage-duhamel-bound` and
`eq:two-point-zz-cut-dressing-bound`). -/
def BrightLeakageAndCutDressingSpec : Prop :=
  (∀ T : ℝ, 0 < T →
    0 ≤ brightLeakageKernel T ∧
    brightLeakageKernel T ≤ 1 / (4 * T ^ 2)) ∧
  (∀ μ C_core T dStar N ω normHdb : ℝ,
    0 < T → normHdb ^ 2 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N →
    brightLeakageBound T dStar N ω normHdb ≤
      (Real.exp (-2 * μ) * C_core ^ 2 / (2 * T ^ 2)) * N *
        Real.exp (-(dStar / 4) * N * ω ^ 2)) ∧
  (∀ T dStar N ω normWbb : ℝ,
    0 < T → 0 ≤ dStar → 0 ≤ N → 0 ≤ normWbb →
    0 ≤ cutDressingCoeff T dStar N ω normWbb ∧
    cutDressingCoeff T dStar N ω normWbb ≤
      1 / (4 * T ^ 2) + (normWbb + (dStar / 4) * N * ω ^ 2) / (8 * T ^ 3)) ∧
  (∀ T dStar N ω normWbb normHdb τ_m : ℝ,
    0 < T → 0 ≤ dStar → 0 ≤ N → 0 ≤ normWbb → 0 < τ_m →
    0 ≤ normalizedCutDressingBound T dStar N ω normWbb normHdb τ_m)

theorem bright_leakage_and_cut_dressing_spec_holds :
    BrightLeakageAndCutDressingSpec :=
  ⟨fun T hT => ⟨brightLeakageKernel_nonneg T, brightLeakageKernel_le_inv_four_T_sq hT⟩,
   fun _ _ _ _ _ _ _ hT hhdb => brightLeakageBound_le_extensive hT hhdb,
   fun _ _ _ _ _ hT hd hN hW =>
     ⟨cutDressingCoeff_nonneg hT hd hN hW,
      cutDressingCoeff_le_inv_T_powers hT hd hN hW⟩,
   fun _ _ _ _ _ _ _ hT hd hN hW hτ =>
     normalizedCutDressingBound_nonneg hT hd hN hW hτ⟩

/-! ## 2. Concrete Parity-Splitting and Dark Survival Transfer Consumer -/

/-- Concrete instantiation at `T = 2`, `dStar = 4`, `N = 8`, `ω = 1 / 2`,
`normHdb = 1`, `normWbb = 2`, `rStar = 3`, `normDeltaH = 1 / 4`, `normHdd = 3`,
`normDeltaS = 1`. -/
theorem parity_splitting_and_survival_consumer :
    (5 + 3 : ℝ) - (5 - 3) = 2 * 3 ∧
    0 ≤ schurParitySplittingBound 2 4 8 (1 / 2) 1 2 3 ∧
    schurParitySplittingBound 2 4 8 (1 / 2) 1 2 3 ≤ 1 / 16 ∧
    0 ≤ endToEndSurvivalTransferDD 2 4 8 (1 / 2) (1 / 4) 1 ∧
    0 ≤ endToEndSurvivalTransferSchur 2 4 8 (1 / 2) (1 / 4) 1 3 1 := by
  have h_diff := parityEigenvalueDiff_eq_two_offDiag 5 3
  have h_sp_nonneg := schurParitySplittingBound_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normHdb := 1) (normWbb := 2) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_sp_geom := schurParitySplittingBound_geometric_decay
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normHdb := 1) (normWbb := 2) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_sp_val : schurParitySplittingBound 2 4 8 (1 / 2) 1 2 3 ≤ 1 / 16 := by
    linarith
  have h_dd_nonneg := endToEndSurvivalTransferDD_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normDeltaH := 1 / 4) (normHdb := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_schur_nonneg := endToEndSurvivalTransferSchur_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (normDeltaH := 1 / 4) (normHdb := 1) (normHdd := 3) (normDeltaS := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_diff, h_sp_nonneg, h_sp_val, h_dd_nonneg, h_schur_nonneg⟩

/-! ## 3. Concrete Bright-Leakage and Two-Point Cut-Dressing Consumer -/

/-- Concrete instantiation at `T = 2`, `dStar = 4`, `N = 8`, `ω = 1 / 2`,
`normWbb = 2`, `normHdb = 1`, `τ_m = 1 / 2`. -/
theorem bright_leakage_and_cut_dressing_consumer :
    0 ≤ brightLeakageKernel 2 ∧
    brightLeakageKernel 2 ≤ 1 / 16 ∧
    0 ≤ cutDressingCoeff 2 4 8 (1 / 2) 2 ∧
    cutDressingCoeff 2 4 8 (1 / 2) 2 ≤ 1 / 8 ∧
    0 ≤ normalizedCutDressingBound 2 4 8 (1 / 2) 2 1 (1 / 2) := by
  have h_ker_nonneg := brightLeakageKernel_nonneg 2
  have h_ker_le : brightLeakageKernel 2 ≤ 1 / 16 := by
    have h := brightLeakageKernel_le_inv_four_T_sq (T := 2) (by norm_num)
    linarith
  have h_cut_nonneg := cutDressingCoeff_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normWbb := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_cut_le : cutDressingCoeff 2 4 8 (1 / 2) 2 ≤ 1 / 8 := by
    have h := cutDressingCoeff_le_inv_T_powers
      (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2) (normWbb := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h_norm_nonneg := normalizedCutDressingBound_nonneg
    (T := 2) (dStar := 4) (N := 8) (ω := 1 / 2)
    (normWbb := 2) (normHdb := 1) (τ_m := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_ker_nonneg, h_ker_le, h_cut_nonneg, h_cut_le, h_norm_nonneg⟩

/-! ## 4. Axiom Audit -/

#print axioms parityOffDiag_eq_zero
#print axioms parityEigenvalueDiff_eq_two_offDiag
#print axioms schurParitySplittingBound_nonneg
#print axioms schurParitySplittingBound_le_inv_T
#print axioms schurParitySplittingBound_geometric_decay
#print axioms peierls_bogoliubov_dark_survival_ordering
#print axioms endToEndSurvivalTransferDD_nonneg
#print axioms endToEndSurvivalTransferSchur_nonneg
#print axioms endToEnd_dark_survival_transfer_dd
#print axioms endToEnd_dark_survival_transfer_schur
#print axioms brightLeakageKernel_nonneg
#print axioms brightLeakageKernel_le_inv_four_T_sq
#print axioms brightLeakageBound_le_extensive
#print axioms cutDressingCoeff_nonneg
#print axioms cutDressingCoeff_le_inv_T_powers
#print axioms normalizedCutDressingBound_nonneg
#print axioms parity_diagonalization_and_splitting_spec_holds
#print axioms dark_survival_transfer_spec_holds
#print axioms bright_leakage_and_cut_dressing_spec_holds
#print axioms parity_splitting_and_survival_consumer
#print axioms bright_leakage_and_cut_dressing_consumer

end Qatlib.Tests.LCHSDarkSurvivalCorrelation
