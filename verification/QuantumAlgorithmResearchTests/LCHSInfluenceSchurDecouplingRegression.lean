import QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling
/-!
# Connected-Core Pauli Influence Bounds, Anchored-Remainder Flow, and Schur Decoupling — Regression Tests

Strict consumer regression suite for `InfluenceSchurDecouplingModel.lean` and
`InfluenceSchurDecoupling.lean`:
1. Independently restated literal specifications for Proposition
   `prop:influence-flow-and-schur-decoupling` of `sections/general_graph_normal_form.tex`
   (unconditional single-site and two-site Pauli influence bounds on `{B_μ}_{μ>0}` and on the
   Picard-regularized shift `Φ_{[m], T_*}(ω)`, order-`(m + 1)` forcing suppression in the
   anchored-remainder flow inequality, and disjoint-core `O(√N |ω|^2)` dark-bright coupling
   with extensive Schur-complement shift).
2. Concrete connected-core influence and anchored-remainder flow consumer
   (`core_influence_and_flow_consumer`).
3. Concrete disjoint-core orthogonality and dark Schur-complement shift consumer
   (`disjoint_core_and_schur_shift_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSInfluenceSchurDecoupling

open QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling
open scoped BigOperators

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the unconditional connected-core and
regularized-shift Pauli influence bounds
(`general_graph_normal_form.tex`, Eqs. `eq:core-operator-influence-bounds` and
`eq:regularized-shift-influence-bounds`). -/
def CoreAndRegularizedShiftInfluenceSpec : Prop :=
  (∀ Delta mu C_core N : ℝ,
    0 ≤ Delta → 0 < mu → 0 ≤ C_core → 0 ≤ N →
    0 ≤ coreXYInfluenceBound mu C_core N ∧
    coreXYInfluenceBound mu C_core N ≤ coreSiteInfluenceBound Delta mu C_core N ∧
    0 ≤ corePairInfluenceBound Delta mu C_core N) ∧
  (∀ (V : Finset ℕ) (w_in w_bd : ℕ → ℝ) (Delta mu C_core : ℝ),
    (∀ v ∈ V, w_in v ≤ Real.exp (-mu) * C_core) →
    (∀ v ∈ V, w_bd v ≤ Delta * Real.exp (-mu) * C_core) →
    (∑ v ∈ V, ((3 / 2) * w_in v + w_bd v)) ≤
      coreSiteInfluenceBound Delta mu C_core (V.card : ℝ)) ∧
  (∀ (Delta mu_pp C_m C_tail omega T_star N : ℝ) (m : ℕ),
    0 ≤ Delta → 0 < mu_pp → 0 ≤ N → 1 ≤ m → 0 ≤ C_m → 0 ≤ C_tail →
    Real.exp (-2 * Real.pi * T_star) ≤ |omega| ^ (m - 1) →
    regularizedShiftSiteInfluenceBound Delta mu_pp C_m C_tail omega T_star N m ≤
      coreSiteInfluenceBound Delta mu_pp
        ((C_m / ((m : ℝ) + 1) + C_tail / 2) * |omega| ^ (m + 1)) N ∧
    regularizedShiftPairInfluenceBound Delta mu_pp C_m C_tail omega T_star N m ≤
      corePairInfluenceBound Delta mu_pp
        ((C_m / ((m : ℝ) + 1) + C_tail / 2) * |omega| ^ (m + 1)) N)

theorem core_and_regularized_shift_influence_spec_holds :
    CoreAndRegularizedShiftInfluenceSpec :=
  ⟨fun _ _ _ _ hD hmu hC hN =>
     ⟨coreXYInfluenceBound_nonneg hC hN,
      coreXYInfluenceBound_le_coreSiteInfluenceBound hD hC hN,
      corePairInfluenceBound_nonneg hmu hC hN⟩,
   fun V w_in w_bd _ _ _ hin hbd =>
     site_influence_sum_le_coreSiteInfluenceBound V w_in w_bd hin hbd,
   fun _ _ _ _ _ _ _ _ hD hmu hN hm hCm hCtail htail =>
     regularizedShift_influence_order_m_plus_one_reduction hD hmu hN hm hCm hCtail htail⟩

/-- Independently restated specification of the anchored-remainder flow inequality and
order-`(m + 1)` forcing suppression
(`general_graph_normal_form.tex`, Eq. `eq:anchored-remainder-influence-flow-inequality`). -/
def AnchoredRemainderFlowSuppressionSpec : Prop :=
  (∀ (K1 K2 K3 N omega T_star Sigma_site Sigma_pair Q_quad delta_H Y0 : ℝ) (m : ℕ),
    0 ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 ≤ N →
    0 ≤ Sigma_site → 0 ≤ Sigma_pair → 0 ≤ Q_quad → 0 ≤ delta_H → 0 ≤ Y0 →
    0 ≤ anchoredRemainderFlowRHS K1 K2 K3 N omega T_star
          Sigma_site Sigma_pair Q_quad delta_H Y0 m) ∧
  (∀ (K1 K2 K3 N omega T_star s₁ s₂ p₁ p₂ Q_quad delta_H Y0 : ℝ) (m : ℕ),
    0 ≤ K2 → 0 ≤ K3 → s₁ ≤ s₂ → p₁ ≤ p₂ →
    anchoredRemainderFlowRHS K1 K2 K3 N omega T_star s₁ p₁ Q_quad delta_H Y0 m ≤
      anchoredRemainderFlowRHS K1 K2 K3 N omega T_star s₂ p₂ Q_quad delta_H Y0 m) ∧
  (∀ (K1 K2 K3 N omega T_star Y0 : ℝ) (m : ℕ),
    anchoredRemainderFlowRHS K1 K2 K3 N omega T_star 0 0 0 0 Y0 m =
      K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|)) ∧
  (∀ (K1 N omega T_star : ℝ) (m : ℕ),
    0 ≤ K1 → 0 ≤ N → Real.exp (-Real.pi * T_star) ≤ |omega| ^ m →
    K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) ≤
      2 * K1 * N * |omega| ^ (m + 1))

theorem anchored_remainder_flow_suppression_spec_holds :
    AnchoredRemainderFlowSuppressionSpec :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ m hK1 hK2 hK3 hN hS1 hS2 hQ hdH hY0 =>
     anchoredRemainderFlowRHS_nonneg m hK1 hK2 hK3 hN hS1 hS2 hQ hdH hY0,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ m hK2 hK3 hs hp =>
     anchoredRemainderFlowRHS_mono m hK2 hK3 hs hp,
   anchoredRemainderFlowRHS_at_zero_remainder,
   fun _ _ _ _ _ hK1 hN hhor =>
     anchoredRemainder_forcing_horizon_suppression hK1 hN hhor⟩

/-- Independently restated specification of disjoint-core excitation orthogonality,
`O(√N |ω|^2)` dark-bright coupling, and the extensive dark Schur-complement shift
(`general_graph_normal_form.tex`, Eqs. `eq:disjoint-core-orthogonality-sqrt-n-bound`
and `eq:dark-schur-complement-extensive-shift`). -/
def DisjointCoreAndDarkSchurShiftSpec : Prop :=
  (∀ (V : Finset ℕ) (s : ℕ → ℝ) (mu C_core : ℝ),
    (∀ v ∈ V, 0 ≤ s v) →
    (∀ v ∈ V, s v ≤ Real.exp (-mu) * C_core) →
    (∑ v ∈ V, (s v) ^ 2) ≤ darkBrightSingleStateSqBound mu C_core (V.card : ℝ)) ∧
  (∀ mu C_core N : ℝ, 0 ≤ N →
    (darkBrightCouplingBound mu C_core N) ^ 2 =
      2 * darkBrightSingleStateSqBound mu C_core N) ∧
  (∀ mu C_core T d_star N omega : ℝ,
    0 < T → 0 ≤ d_star → 0 ≤ N →
    0 ≤ darkSchurShiftBound mu C_core T d_star N omega ∧
    darkSchurShiftBound mu C_core T d_star N omega ≤
      Real.exp (-2 * mu) * C_core ^ 2 / T * N) ∧
  (∀ mu C_core T d_star N omega lambda_dd S_dark shift : ℝ,
    S_dark = lambda_dd - shift →
    0 ≤ shift →
    shift ≤ darkSchurShiftBound mu C_core T d_star N omega →
    d_star / 4 * N * omega ^ 2 ≤ lambda_dd - shift →
    d_star / 4 * N * omega ^ 2 ≤ S_dark ∧
    S_dark ≤ lambda_dd ∧
    lambda_dd - S_dark ≤ darkSchurShiftBound mu C_core T d_star N omega)

theorem disjoint_core_and_dark_schur_shift_spec_holds :
    DisjointCoreAndDarkSchurShiftSpec :=
  ⟨fun V s _ _ hs0 hs => disjointCore_bright_sum_sq_le_singleStateSqBound V s hs0 hs,
   fun mu C_core _ hN => darkBrightCouplingBound_sq_eq_two_mul_singleStateSqBound mu C_core hN,
   fun _ _ _ _ _ _ hT hd hN =>
     ⟨darkSchurShiftBound_nonneg hT hd hN, darkSchurShiftBound_le_inv_T hT hd hN⟩,
   fun _ _ _ _ _ _ _ _ _ hS hsh0 hshle hcoerc =>
     darkSchur_two_sided_eigenvalue_ordering hS hsh0 hshle hcoerc⟩

/-! ## 2. Concrete Core-Influence and Anchored-Remainder Flow Consumer -/

/-- Concrete instantiation of the connected-core Pauli influence bounds and
anchored-remainder flow RHS at `Delta = 3`, `mu = 1`, `C_core = 2`, `N = 8`,
`K1 = 2`, `K2 = 3`, `K3 = 4`, `omega = 1 / 2`, `T_star = 1`, `m = 2`. -/
theorem core_influence_and_flow_consumer :
    0 ≤ coreXYInfluenceBound 1 2 8 ∧
    coreXYInfluenceBound 1 2 8 ≤ coreSiteInfluenceBound 3 1 2 8 ∧
    0 ≤ corePairInfluenceBound 3 1 2 8 ∧
    anchoredRemainderFlowRHS 2 3 4 8 (1 / 2) 1 0 0 0 0 5 2 =
      2 * 8 * (|(1 / 2 : ℝ)| ^ (2 + 1) + Real.exp (-Real.pi * 1) * |(1 / 2 : ℝ)|) ∧
    0 ≤ anchoredRemainderFlowRHS 2 3 4 8 (1 / 2) 1 1 2 3 1 5 2 ∧
    anchoredRemainderFlowRHS 2 3 4 8 (1 / 2) 1 1 2 3 1 5 2 ≤
      anchoredRemainderFlowRHS 2 3 4 8 (1 / 2) 1 4 6 3 1 5 2 := by
  have h_xy_nonneg := coreXYInfluenceBound_nonneg (mu := 1) (C_core := 2) (N := 8)
    (by norm_num) (by norm_num)
  have h_xy_le_site := coreXYInfluenceBound_le_coreSiteInfluenceBound
    (Delta := 3) (mu := 1) (C_core := 2) (N := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have h_pair_nonneg := corePairInfluenceBound_nonneg
    (Delta := 3) (mu := 1) (C_core := 2) (N := 8)
    (by norm_num) (by norm_num) (by norm_num)
  have h_zero := anchoredRemainderFlowRHS_at_zero_remainder 2 3 4 8 (1 / 2) 1 5 2
  have h_rhs_nonneg := anchoredRemainderFlowRHS_nonneg
    (K1 := 2) (K2 := 3) (K3 := 4) (N := 8) (omega := 1 / 2) (T_star := 1)
    (Sigma_site := 1) (Sigma_pair := 2) (Q_quad := 3) (delta_H := 1) (Y0 := 5) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_rhs_mono := anchoredRemainderFlowRHS_mono
    (K1 := 2) (K2 := 3) (K3 := 4) (N := 8) (omega := 1 / 2) (T_star := 1)
    (s₁ := 1) (s₂ := 4) (p₁ := 2) (p₂ := 6) (Q_quad := 3) (delta_H := 1) (Y0 := 5) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_xy_nonneg, h_xy_le_site, h_pair_nonneg, h_zero, h_rhs_nonneg, h_rhs_mono⟩

/-! ## 3. Concrete Disjoint-Core and Dark Schur-Complement Shift Consumer -/

/-- Concrete instantiation of the disjoint-core coupling bound and dark Schur-complement
shift at `mu = 1`, `C_core = 2`, `T = 2`, `d_star = 4`, `N = 9`, `omega = 1 / 3`. -/
theorem disjoint_core_and_schur_shift_consumer :
    (darkBrightCouplingBound 1 2 9) ^ 2 =
      2 * darkBrightSingleStateSqBound 1 2 9 ∧
    0 ≤ darkSchurShiftBound 1 2 2 4 9 (1 / 3) ∧
    darkSchurShiftBound 1 2 2 4 9 (1 / 3) ≤
      Real.exp (-2 * 1) * (2 : ℝ) ^ 2 / 2 * 9 := by
  have h_sq := darkBrightCouplingBound_sq_eq_two_mul_singleStateSqBound 1 2 (N := 9)
    (by norm_num)
  have h_nonneg := darkSchurShiftBound_nonneg
    (mu := 1) (C_core := 2) (T := 2) (d_star := 4) (N := 9) (omega := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h_le := darkSchurShiftBound_le_inv_T
    (mu := 1) (C_core := 2) (T := 2) (d_star := 4) (N := 9) (omega := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_sq, h_nonneg, h_le⟩

/-! ## 4. Axiom Audit -/

#print axioms coreXYInfluenceBound_nonneg
#print axioms coreSiteInfluenceBound_nonneg
#print axioms corePairInfluenceBound_nonneg
#print axioms coreSiteInfluenceBound_mono_C_core
#print axioms corePairInfluenceBound_mono_C_core
#print axioms coreXYInfluenceBound_le_coreSiteInfluenceBound
#print axioms site_influence_sum_le_coreSiteInfluenceBound
#print axioms regularizedShiftCoreRemainder_le_combined_pow
#print axioms regularizedShift_influence_order_m_plus_one_reduction
#print axioms anchoredRemainderFlowRHS_nonneg
#print axioms anchoredRemainderFlowRHS_mono
#print axioms anchoredRemainderFlowRHS_at_zero_remainder
#print axioms anchoredRemainder_forcing_horizon_suppression
#print axioms disjointCore_bright_sum_sq_le_singleStateSqBound
#print axioms darkBrightCouplingBound_sq_eq_two_mul_singleStateSqBound
#print axioms darkSchurShiftBound_nonneg
#print axioms darkSchurShiftBound_le_inv_T
#print axioms darkSchur_two_sided_eigenvalue_ordering
#print axioms core_and_regularized_shift_influence_spec_holds
#print axioms anchored_remainder_flow_suppression_spec_holds
#print axioms disjoint_core_and_dark_schur_shift_spec_holds
#print axioms core_influence_and_flow_consumer
#print axioms disjoint_core_and_schur_shift_consumer

end Qatlib.Tests.LCHSInfluenceSchurDecoupling
