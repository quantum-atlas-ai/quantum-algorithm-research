import QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Pauli-Twirl Operator-Norm Commutator Reduction, Weight Shells, and Dark-Subspace Block — Regression Tests

Strict consumer regression suite for `PauliWeightShellsModel.lean` and
`PauliWeightShells.lean`:
1. Independently restated literal specifications for Proposition
   `prop:pauli-weight-shells-and-dark-schur` of `sections/general_graph_normal_form.tex`
   (single-site Pauli commutator vs projection two-sided equivalence, connected-core
   commutator Fubini reduction, higher-order Pauli weight-shell Parseval double counting
   and two-point correlation hierarchy, and dark-subspace scalar block / bright-subspace
   spectral gap).
2. Concrete single-site Pauli twirl and connected-core commutator consumer
   (`single_site_and_core_commutator_consumer`).
3. Concrete higher-order Pauli weight-shell, two-point hierarchy, and dark/bright spectral
   gap consumer (`weight_shell_and_dark_gap_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSPauliWeightShells

open QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliWeightShells
open scoped BigOperators

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the single-site Pauli commutator vs projection
operator-norm equivalence (`general_graph_normal_form.tex`, Eq. `eq:single-site-pauli-twirl-equivalence`). -/
def SingleSitePauliTwirlEquivalenceSpec : Prop :=
  (∀ cX cY cZ : ℝ, 0 ≤ cX → 0 ≤ cY → 0 ≤ cZ →
    0 ≤ singleSitePauliMaxCommutator cX cY cZ) ∧
  (∀ cX cY cZ : ℝ,
    singleSitePauliProjUpperBound cX cY cZ ≤
      (3 / 4) * singleSitePauliMaxCommutator cX cY cZ) ∧
  (∀ cX cY cZ p_v : ℝ,
    singleSitePauliProjLowerBound cX cY cZ ≤ p_v →
    p_v ≤ singleSitePauliProjUpperBound cX cY cZ →
    ((1 / 2) * singleSitePauliMaxCommutator cX cY cZ ≤ p_v ∧
      p_v ≤ (3 / 4) * singleSitePauliMaxCommutator cX cY cZ) ∧
    ((4 / 3) * p_v ≤ singleSitePauliMaxCommutator cX cY cZ ∧
      singleSitePauliMaxCommutator cX cY cZ ≤ 2 * p_v)) ∧
  (∀ pZ cZ p_v : ℝ,
    pZ = cZ / 2 → cZ ≤ 2 * p_v → pZ ≤ p_v ∧ cZ = 2 * pZ)

theorem single_site_pauli_twirl_equivalence_spec_holds :
    SingleSitePauliTwirlEquivalenceSpec :=
  ⟨fun _ _ _ hcX hcY hcZ => singleSitePauliMaxCommutator_nonneg hcX hcY hcZ,
   singleSitePauliProjUpperBound_le_three_fourths_max,
   fun _ _ _ _ hlow hup => singleSitePauliProj_two_sided_equivalence hlow hup,
   fun _ _ _ hpZ hcZ => dephasingProj_eq_half_commutator_le_pauliProj hpZ hcZ⟩

/-- Independently restated specification of the unconditional connected-core operator-norm
commutator reduction (`general_graph_normal_form.tex`, Eq. `eq:operator-norm-core-commutator-via-pauli-twirl`). -/
def ConnectedCoreCommutatorReductionSpec : Prop :=
  (∀ (cores : Finset (Finset ℕ)) (V_set : Finset ℕ)
     (w : Finset ℕ → ℝ) (p z : ℕ → ℝ) (mu C_core : ℝ) (Delta : ℕ),
    (∀ Q ∈ cores, Q ⊆ V_set) →
    (∀ v ∈ V_set, 0 ≤ p v) →
    (∀ v ∈ V_set, 0 ≤ z v) →
    (∀ v ∈ V_set, (cores.filter (fun Q => v ∈ Q)).sum w ≤ Real.exp (-mu) * C_core) →
    cores.sum (fun Q => 2 * w Q * (Q.sum p + Q.sum (fun u => ((Delta : ℝ) / 2) * z u))) ≤
      anisotropicCoreCommutatorBound mu C_core Delta (V_set.sum p) (V_set.sum z)) ∧
  (∀ (mu C_core siteProjSum zCommSum : ℝ) (Delta : ℕ),
    0 ≤ C_core → zCommSum ≤ 2 * siteProjSum →
    anisotropicCoreCommutatorBound mu C_core Delta siteProjSum zCommSum ≤
      isotropicCoreCommutatorBound mu C_core Delta siteProjSum) ∧
  (∀ (mu C_core siteProjSum deltaSum : ℝ) (Delta : ℕ),
    0 ≤ C_core → siteProjSum ≤ (3 / 4) * deltaSum →
    isotropicCoreCommutatorBound mu C_core Delta siteProjSum ≤
      pauliDerivationCoreCommutatorBound mu C_core Delta deltaSum)

theorem connected_core_commutator_reduction_spec_holds :
    ConnectedCoreCommutatorReductionSpec :=
  ⟨connectedCore_commutator_sum_le_anisotropic,
   fun _ _ _ _ Delta hC hz => anisotropic_le_isotropic_core_commutator Delta hC hz,
   fun _ _ _ _ Delta hC hsite => isotropic_le_pauliDerivation_core_commutator Delta hC hsite⟩

/-- Independently restated specification of the higher-order Pauli weight-shell Parseval
identity and two-point correlation hierarchy
(`general_graph_normal_form.tex`, Eqs. `eq:higher-order-pauli-parseval-binomial`–`eq:two-point-correlation-hierarchy`). -/
def HigherOrderPauliWeightShellSpec : Prop :=
  (∀ (P_set : Finset ℕ) (subsets_r : Finset (Finset ℕ))
     (supp : ℕ → Finset ℕ) (w : ℕ → ℝ),
    subsets_r.sum (fun A => (P_set.filter (fun P => A ⊆ supp P)).sum w) =
      P_set.sum (fun P => ((subsets_r.filter (fun A => A ⊆ supp P)).card : ℝ) * w P)) ∧
  (∀ (Delta : ℕ) (mu C_core sigmaSite sigmaPair : ℝ),
    0 < mu → 0 ≤ C_core → 0 ≤ sigmaSite → 0 ≤ sigmaPair →
    0 ≤ twoPointHierarchySiteBound Delta mu C_core sigmaSite sigmaPair) ∧
  (∀ (Delta : ℕ) (mu C_core s₁ s₂ p₁ p₂ : ℝ),
    0 < mu → 0 ≤ C_core → s₁ ≤ s₂ → p₁ ≤ p₂ →
    twoPointHierarchySiteBound Delta mu C_core s₁ p₁ ≤
      twoPointHierarchySiteBound Delta mu C_core s₂ p₂) ∧
  (∀ (mu C_core : ℝ) (Delta : ℕ) (upsilon1 normW : ℝ),
    isotropicCoreCommutatorBound mu C_core Delta (upsilon1 * normW) =
      (2 * ((Delta : ℝ) + 1) * Real.exp (-mu) * C_core * upsilon1) * normW)

theorem higher_order_pauli_weight_shell_spec_holds :
    HigherOrderPauliWeightShellSpec :=
  ⟨higherOrder_pauli_parseval_double_counting,
   fun Delta _ _ _ _ hmu hC hs hp => twoPointHierarchySiteBound_nonneg Delta hmu hC hs hp,
   fun Delta _ _ _ _ _ _ hmu hC hs hp => twoPointHierarchySiteBound_mono Delta hmu hC hs hp,
   isotropicCoreCommutatorBound_influence_ratio⟩

/-- Independently restated specification of the dark-subspace scalar block lower bound
and bright-subspace spectral gap bound
(`general_graph_normal_form.tex`, Eqs. `eq:dark-subspace-scalar-and-bright-gap`–`eq:bright-subspace-spectral-gap-bound`). -/
def DarkSubspaceAndBrightGapSpec : Prop :=
  (∀ (d_star omega : ℝ) (N : ℕ),
    0 ≤ d_star → 0 ≤ darkSubspaceScalarLowerBound d_star N omega) ∧
  (∀ (T d_star omega : ℝ) (N : ℕ),
    0 ≤ d_star → 2 * T ≤ brightSubspaceGapLowerBound T d_star N omega) ∧
  (∀ (T d_star : ℝ) (N : ℕ) (omega : ℝ),
    brightSubspaceGapLowerBound T d_star N omega -
      darkSubspaceScalarLowerBound d_star N omega = 2 * T)

theorem dark_subspace_and_bright_gap_spec_holds :
    DarkSubspaceAndBrightGapSpec :=
  ⟨fun _ _ N hd => darkSubspaceScalarLowerBound_nonneg N hd,
   fun T _ _ N hd => brightSubspaceGapLowerBound_ge_two_T T N hd,
   bright_minus_dark_gap_eq_two_T⟩

/-! ## 2. Concrete Single-Site Pauli Twirl and Connected-Core Commutator Consumer -/

/-- Concrete instantiation at `cX = 2`, `cY = 4`, `cZ = 6`, `p_v = 3`, `pZ = 3`,
`mu = 1`, `C_core = 2`, `Delta = 3`, `siteProjSum = 3`, `zCommSum = 6`, `deltaSum = 4`. -/
theorem single_site_and_core_commutator_consumer :
    singleSitePauliMaxCommutator 2 4 6 = 6 ∧
    ((1 / 2) * singleSitePauliMaxCommutator 2 4 6 ≤ 3 ∧
      3 ≤ (3 / 4) * singleSitePauliMaxCommutator 2 4 6) ∧
    ((4 / 3) * (3 : ℝ) ≤ singleSitePauliMaxCommutator 2 4 6 ∧
      singleSitePauliMaxCommutator 2 4 6 ≤ 2 * 3) ∧
    anisotropicCoreCommutatorBound 1 2 3 3 6 ≤
      isotropicCoreCommutatorBound 1 2 3 3 ∧
    isotropicCoreCommutatorBound 1 2 3 3 ≤
      pauliDerivationCoreCommutatorBound 1 2 3 4 := by
  have h_max : singleSitePauliMaxCommutator 2 4 6 = 6 := by
    norm_num [singleSitePauliMaxCommutator]
  have h_equiv := singleSitePauliProj_two_sided_equivalence
    (cX := 2) (cY := 4) (cZ := 6) (p_v := 3)
    (by norm_num [singleSitePauliProjLowerBound, singleSitePauliMaxCommutator])
    (by norm_num [singleSitePauliProjUpperBound])
  have h_aniso := anisotropic_le_isotropic_core_commutator
    (mu := 1) (C_core := 2) (siteProjSum := 3) (zCommSum := 6) 3
    (by norm_num) (by norm_num)
  have h_iso := isotropic_le_pauliDerivation_core_commutator
    (mu := 1) (C_core := 2) (siteProjSum := 3) (deltaSum := 4) 3
    (by norm_num) (by norm_num)
  exact ⟨h_max, h_equiv.1, h_equiv.2, h_aniso, h_iso⟩

/-! ## 3. Concrete Weight-Shell, Two-Point Hierarchy, and Dark/Bright Gap Consumer -/

/-- Concrete instantiation of the higher-order double-counting identity, two-point
hierarchy bound (`Delta = 2`, `mu = 1`, `C_core = 3`, `sigmaSite = 4`, `sigmaPair = 5`),
and dark/bright spectral gap (`T = 2`, `d_star = 4`, `N = 6`, `omega = 1 / 2`). -/
theorem weight_shell_and_dark_gap_consumer :
    0 ≤ twoPointHierarchySiteBound 2 1 3 4 5 ∧
    twoPointHierarchySiteBound 2 1 3 4 5 ≤ twoPointHierarchySiteBound 2 1 3 6 8 ∧
    isotropicCoreCommutatorBound 1 3 2 ((1 / 2) * 8) =
      (2 * ((2 : ℝ) + 1) * Real.exp (-1) * 3 * (1 / 2)) * 8 ∧
    darkSubspaceScalarLowerBound 4 6 (1 / 2) = 3 / 2 ∧
    brightSubspaceGapLowerBound 2 4 6 (1 / 2) = 11 / 2 ∧
    2 * (2 : ℝ) ≤ brightSubspaceGapLowerBound 2 4 6 (1 / 2) ∧
    brightSubspaceGapLowerBound 2 4 6 (1 / 2) -
      darkSubspaceScalarLowerBound 4 6 (1 / 2) = 4 := by
  have h_nonneg := twoPointHierarchySiteBound_nonneg 2
    (mu := 1) (C_core := 3) (sigmaSite := 4) (sigmaPair := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_mono := twoPointHierarchySiteBound_mono 2
    (mu := 1) (C_core := 3) (s₁ := 4) (s₂ := 6) (p₁ := 5) (p₂ := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_ratio := isotropicCoreCommutatorBound_influence_ratio 1 3 2 (1 / 2) 8
  have h_dark : darkSubspaceScalarLowerBound 4 6 (1 / 2) = 3 / 2 := by
    norm_num [darkSubspaceScalarLowerBound]
  have h_bright : brightSubspaceGapLowerBound 2 4 6 (1 / 2) = 11 / 2 := by
    norm_num [brightSubspaceGapLowerBound]
  have h_ge := brightSubspaceGapLowerBound_ge_two_T 2 (d_star := 4) (omega := 1 / 2) 6
    (by norm_num)
  have h_diff :
      brightSubspaceGapLowerBound 2 4 6 (1 / 2) -
        darkSubspaceScalarLowerBound 4 6 (1 / 2) = 4 := by
    rw [bright_minus_dark_gap_eq_two_T]
    norm_num
  exact ⟨h_nonneg, h_mono, h_ratio, h_dark, h_bright, h_ge, h_diff⟩

/-! ## 4. Axiom Audit -/

#print axioms singleSitePauliMaxCommutator_nonneg
#print axioms singleSitePauliProjUpperBound_le_three_fourths_max
#print axioms singleSitePauliProj_two_sided_equivalence
#print axioms dephasingProj_eq_half_commutator_le_pauliProj
#print axioms connectedCore_commutator_sum_le_anisotropic
#print axioms anisotropic_le_isotropic_core_commutator
#print axioms isotropic_le_pauliDerivation_core_commutator
#print axioms higherOrder_pauli_parseval_double_counting
#print axioms twoPointHierarchySiteBound_nonneg
#print axioms twoPointHierarchySiteBound_mono
#print axioms isotropicCoreCommutatorBound_influence_ratio
#print axioms darkSubspaceScalarLowerBound_nonneg
#print axioms brightSubspaceGapLowerBound_ge_two_T
#print axioms bright_minus_dark_gap_eq_two_T
#print axioms single_site_pauli_twirl_equivalence_spec_holds
#print axioms connected_core_commutator_reduction_spec_holds
#print axioms higher_order_pauli_weight_shell_spec_holds
#print axioms dark_subspace_and_bright_gap_spec_holds
#print axioms single_site_and_core_commutator_consumer
#print axioms weight_shell_and_dark_gap_consumer

end Qatlib.Tests.LCHSPauliWeightShells
