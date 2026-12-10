import QuantumAlgorithmResearch.LCHSCommutatorScaling.PairedClusterGenerating
/-!
# Intersecting-Cluster Cumulant Decomposition and Pauli Influence Generating Function — Regression Tests

Strict consumer regression suite for `PairedClusterGeneratingModel.lean` and
`PairedClusterGenerating.lean`:
1. Independently restated literal specifications for Proposition
   `prop:paired-cluster-cumulant-and-influence-generating-function` of
   `sections/general_graph_normal_form.tex` (bipartite sublattice parity vanishing of odd
   diagonal Taylor jets, two-sided coercivity sandwich for the leading paired-cluster
   virtual-excitation rate and higher-order resolvent remainder bound, exponentially
   weighted multi-site Pauli influence generating function bounds, and first-order
   scale-differential commutator inequality with Cauchy–Ovsyannikov comparison).
2. Concrete paired-cluster cumulant and coercivity sandwich consumer
   (`paired_cluster_cumulant_consumer`).
3. Concrete multi-site Pauli influence generating function and scale-differential
   commutator consumer (`influence_generating_fn_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSPairedClusterGenerating

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of bipartite sublattice parity vanishing of
odd-order diagonal Taylor jets
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-dark-exponent`). -/
def BipartiteOddJetParitySpec : Prop :=
  (∀ qOdd : ℝ, qOdd = -qOdd → qOdd = 0) ∧
  (∀ (m : ℕ) (omega : ℝ) (qOdd : ℕ → ℝ),
    (∀ j ∈ Finset.Icc 1 ((m - 1) / 2), qOdd j = -qOdd j) →
    oddJetSeries m omega qOdd = 0)

theorem bipartite_odd_jet_parity_spec_holds : BipartiteOddJetParitySpec :=
  ⟨fun _ h => oddJetTerm_eq_zero h, oddJetSeries_eq_zero⟩

/-- Independently restated specification of the two-sided coercivity sandwich for the
leading paired-cluster virtual-excitation rate and higher-order resolvent remainder bound
(`general_graph_normal_form.tex`, Eqs. `eq:leading-schur-shift-coercive-lower-bound`–`eq:paired-cluster-cumulant-remainder-bound`). -/
def PairedClusterCumulantSandwichSpec : Prop :=
  (∀ (Delta T mu C_core hbdVecSq s_lead : ℝ) (m N : ℕ),
    1 ≤ Delta → 0 < T → 1 ≤ m →
    0 ≤ hbdVecSq →
    hbdVecSq ≤ Real.exp (-2 * mu) * C_core ^ 2 * (N : ℝ) →
    leadingVirtualRateLower Delta T m hbdVecSq ≤ s_lead →
    s_lead ≤ leadingVirtualRateUpper T hbdVecSq →
    0 ≤ leadingVirtualRateLower Delta T m hbdVecSq ∧
    leadingVirtualRateLower Delta T m hbdVecSq ≤ s_lead ∧
    s_lead ≤ leadingVirtualRateUpper T hbdVecSq ∧
    leadingVirtualRateUpper T hbdVecSq ≤ leadingVirtualRateExtensiveUpper mu T C_core N) ∧
  (∀ (T d_star omega hdbNorm wbbNorm : ℝ) (N : ℕ),
    0 < T → 0 ≤ d_star → 0 ≤ wbbNorm →
    0 ≤ pairedClusterRemainderBound T d_star omega hdbNorm wbbNorm N ∧
    pairedClusterRemainderBound T d_star omega hdbNorm wbbNorm N ≤
      hdbNorm ^ 2 * wbbNorm / (8 * T ^ 2))

theorem paired_cluster_cumulant_sandwich_spec_holds :
    PairedClusterCumulantSandwichSpec :=
  ⟨fun _ _ _ _ _ _ _ _ hD hT hm hsq0 hsqext hlow hup =>
     leadingVirtualRate_sandwich hD hT hm hsq0 hsqext hlow hup,
   fun _ _ _ _ _ N hT hd hW =>
     ⟨pairedClusterRemainderBound_nonneg N hT hd hW,
      pairedClusterRemainderBound_le_inv_eight_T_sq N hT hd hW⟩⟩

/-- Independently restated specification of the exponentially weighted multi-site Pauli
influence generating function and its connected-core extensive bound
(`general_graph_normal_form.tex`, Eqs. `eq:pauli-influence-generating-function`–`eq:core-operator-generating-function-bound`). -/
def PauliInfluenceGeneratingFnSpec : Prop :=
  (∀ (N : ℕ) (theta : ℝ) (Sigma : ℕ → ℝ),
    2 ≤ N → 0 ≤ theta → (∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) →
    0 ≤ pauliInfluenceGeneratingFn N theta Sigma ∧
    theta * Sigma 1 + theta ^ 2 * Sigma 2 ≤ pauliInfluenceGeneratingFn N theta Sigma ∧
    pauliInfluenceGeneratingFn N theta Sigma ≤ pauliInfluenceScaleDeriv N theta Sigma) ∧
  (∀ (mu theta C_core : ℝ) (N : ℕ),
    0 ≤ theta → theta ≤ (Real.exp mu - 1) / 2 → 0 ≤ C_core →
    0 ≤ coreGeneratingFunctionBound mu theta C_core N ∧
    1 + 2 * theta ≤ Real.exp mu ∧
    (1 + 2 * theta) * Real.exp (-mu) ≤ 1 ∧
    coreGeneratingFunctionBound mu theta C_core N ≤ C_core * (N : ℝ))

theorem pauli_influence_generating_fn_spec_holds :
    PauliInfluenceGeneratingFnSpec :=
  ⟨fun N _ _ hN hth hSig =>
     ⟨pauliInfluenceGeneratingFn_nonneg N hth hSig,
      pauliInfluenceGeneratingFn_ge_single_and_pair hN hth hSig,
      pauliInfluenceGeneratingFn_le_scaleDeriv N hth hSig⟩,
   fun _ _ _ N hth0 hthup hC =>
     coreGeneratingFunctionBound_nonneg_and_le N hth0 hthup hC⟩

/-- Independently restated specification of the first-order scale-differential commutator
inequality and Cauchy–Ovsyannikov scale bound
(`general_graph_normal_form.tex`, Eq. `eq:cauchy-ovsyannikov-generating-function-inequality`). -/
def ScaleDiffCommutatorInequalitySpec : Prop :=
  (∀ (mu C_core theta : ℝ) (N : ℕ) (Sigma₁ Sigma₂ : ℕ → ℝ),
    0 ≤ C_core → 0 ≤ theta →
    (∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma₁ r) →
    (∀ r ∈ Finset.Icc 1 N, Sigma₁ r ≤ Sigma₂ r) →
    0 ≤ scaleDiffCommutatorBound mu C_core N theta Sigma₁ ∧
    scaleDiffCommutatorBound mu C_core N theta Sigma₁ ≤
      scaleDiffCommutatorBound mu C_core N theta Sigma₂) ∧
  (∀ (N : ℕ) (Sigma : ℕ → ℝ),
    pauliInfluenceScaleDeriv N 1 Sigma =
      ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * Sigma r) ∧
  (∀ (mu theta C_core : ℝ) (N : ℕ) (Sigma : ℕ → ℝ),
    1 ≤ theta → theta < Real.exp mu → 0 ≤ C_core →
    (∀ r ∈ Finset.Icc 1 N, 0 ≤ Sigma r) →
    scaleDiffCommutatorBound mu C_core N theta Sigma ≤
      cauchyOvsyannikovGeneratingBound mu theta C_core N Sigma)

theorem scale_diff_commutator_inequality_spec_holds :
    ScaleDiffCommutatorInequalitySpec :=
  ⟨fun _ _ _ N _ _ hC hth hSig0 hle =>
     ⟨scaleDiffCommutatorBound_nonneg N hC hth hSig0,
      scaleDiffCommutatorBound_mono N hC hth hle⟩,
   pauliInfluenceScaleDeriv_at_one,
   fun _ _ _ N _ hth1 hthlt hC hSig =>
     scaleDiffCommutatorBound_le_cauchyOvsyannikov N hth1 hthlt hC hSig⟩

/-! ## 2. Concrete Paired-Cluster Cumulant and Coercivity Sandwich Consumer -/

/-- Concrete instantiation at `Delta = 3`, `T = 2`, `m = 2`, `mu = 1`, `C_core = 2`,
`N = 8`, `d_star = 4`, `omega = 1 / 2`, `hdbNorm = 1`, `wbbNorm = 3`. -/
theorem paired_cluster_cumulant_consumer :
    oddJetSeries 5 (1 / 2) (fun _ => 0) = 0 ∧
    0 ≤ leadingVirtualRateLower 3 2 2 (16 * Real.exp (-2 * 1)) ∧
    leadingVirtualRateUpper 2 (16 * Real.exp (-2 * 1)) ≤
      leadingVirtualRateExtensiveUpper 1 2 2 8 ∧
    0 ≤ pairedClusterRemainderBound 2 4 (1 / 2) 1 3 8 ∧
    pairedClusterRemainderBound 2 4 (1 / 2) 1 3 8 ≤ 3 / 32 := by
  have h_odd : oddJetSeries 5 (1 / 2) (fun _ => 0) = 0 :=
    oddJetSeries_eq_zero 5 (1 / 2) (fun _ => 0) (fun _ _ => by ring)
  have h_sq_ext : 16 * Real.exp (-2 * 1) ≤ Real.exp (-2 * 1) * (2 : ℝ) ^ 2 * (8 : ℕ) := by
    calc
      16 * Real.exp (-2 * 1)
        ≤ 32 * Real.exp (-2 * 1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-2 * 1) * (2 : ℝ) ^ 2 * (8 : ℕ) := by push_cast; ring
  have h_sand := leadingVirtualRate_sandwich
    (Delta := 3) (T := 2) (mu := 1) (C_core := 2)
    (hbdVecSq := 16 * Real.exp (-2 * 1))
    (s_lead := 16 * Real.exp (-2 * 1) / (4 * 2))
    (m := 2) (N := 8)
    (by norm_num) (by norm_num) (by decide)
    (by positivity) h_sq_ext
    (by
      unfold leadingVirtualRateLower
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (by unfold leadingVirtualRateUpper; linarith)
  have h_rem_nonneg := pairedClusterRemainderBound_nonneg
    (T := 2) (d_star := 4) (omega := 1 / 2) (hdbNorm := 1) (wbbNorm := 3) 8
    (by norm_num) (by norm_num) (by norm_num)
  have h_rem_le := pairedClusterRemainderBound_le_inv_eight_T_sq
    (T := 2) (d_star := 4) (omega := 1 / 2) (hdbNorm := 1) (wbbNorm := 3) 8
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_odd, h_sand.1, h_sand.2.2.2, h_rem_nonneg, by linarith⟩

/-! ## 3. Concrete Pauli Influence Generating Function and Scale-Differential Consumer -/

/-- Concrete instantiation at `N = 3`, `theta = 1`, `Sigma := fun r => (r : ℝ)`,
`mu = 1`, `C_core = 2`. -/
theorem influence_generating_fn_consumer :
    (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * 2 ≤
      pauliInfluenceGeneratingFn 3 1 (fun r => (r : ℝ)) ∧
    pauliInfluenceGeneratingFn 3 1 (fun r => (r : ℝ)) ≤
      pauliInfluenceScaleDeriv 3 1 (fun r => (r : ℝ)) ∧
    pauliInfluenceScaleDeriv 3 1 (fun r => (r : ℝ)) =
      ∑ r ∈ Finset.Icc (1 : ℕ) 3, (r : ℝ) * (r : ℝ) ∧
    scaleDiffCommutatorBound 1 2 3 1 (fun r => (r : ℝ)) ≤
      cauchyOvsyannikovGeneratingBound 1 1 2 3 (fun r => (r : ℝ)) := by
  have hSig : ∀ r ∈ Finset.Icc 1 3, 0 ≤ ((r : ℕ) : ℝ) :=
    fun r _ => Nat.cast_nonneg r
  have h_ge := pauliInfluenceGeneratingFn_ge_single_and_pair
    (N := 3) (theta := 1) (Sigma := fun r => (r : ℝ))
    (by decide) (by norm_num) hSig
  have h_le := pauliInfluenceGeneratingFn_le_scaleDeriv 3
    (theta := 1) (Sigma := fun r => (r : ℝ)) (by norm_num) hSig
  have h_at1 := pauliInfluenceScaleDeriv_at_one 3 (fun r => (r : ℝ))
  have h_exp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h_co := scaleDiffCommutatorBound_le_cauchyOvsyannikov 3
    (mu := 1) (theta := 1) (C_core := 2) (Sigma := fun r => (r : ℝ))
    (by norm_num) h_exp1 (by norm_num) hSig
  exact ⟨by simpa using h_ge, h_le, h_at1, h_co⟩

/-! ## 4. Axiom Audit -/

#print axioms oddJetTerm_eq_zero
#print axioms oddJetSeries_eq_zero
#print axioms leadingVirtualRate_sandwich
#print axioms pairedClusterRemainderBound_nonneg
#print axioms pairedClusterRemainderBound_le_inv_eight_T_sq
#print axioms pauliInfluenceGeneratingFn_nonneg
#print axioms pauliInfluenceScaleDeriv_nonneg
#print axioms pauliInfluenceGeneratingFn_ge_single_and_pair
#print axioms pauliInfluenceGeneratingFn_le_scaleDeriv
#print axioms coreGeneratingFunctionBound_nonneg_and_le
#print axioms scaleDiffCommutatorBound_nonneg
#print axioms scaleDiffCommutatorBound_mono
#print axioms pauliInfluenceScaleDeriv_at_one
#print axioms scaleDiffCommutatorBound_le_cauchyOvsyannikov
#print axioms bipartite_odd_jet_parity_spec_holds
#print axioms paired_cluster_cumulant_sandwich_spec_holds
#print axioms pauli_influence_generating_fn_spec_holds
#print axioms scale_diff_commutator_inequality_spec_holds
#print axioms paired_cluster_cumulant_consumer
#print axioms influence_generating_fn_consumer

end Qatlib.Tests.LCHSPairedClusterGenerating
