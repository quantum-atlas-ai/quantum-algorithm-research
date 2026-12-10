import QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap
/-!
# General `r`-Site Pauli Correlation Hierarchy and Anchored Influence Bootstrap — Regression Tests

Strict consumer regression suite for `AnchoredInfluenceBootstrapModel.lean` and
`AnchoredInfluenceBootstrap.lean`:
1. Independently restated literal specifications for Proposition
   `prop:characteristic-transport-and-anchored-influence-bootstrap` of
   `sections/general_graph_normal_form.tex` (all-order `r`-site inclusive Pauli correlation
   hierarchy and `r = 1` specialization, anchored two-to-one shell dominance and closed
   Riccati bootstrap with dual-regime propagator bounds, and unconditional truncated-Duhamel
   generating-function bound).
2. Concrete `r`-site hierarchy and Cauchy exponential-polynomial envelope consumer
   (`hierarchy_and_cauchy_envelope_consumer`).
3. Concrete anchored Riccati bootstrap and truncated-Duhamel generating consumer
   (`anchored_bootstrap_and_duhamel_consumer`).
4. Axiom audit on all primary theorems and regression consumers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSAnchoredInfluenceBootstrap

open QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap
open scoped BigOperators

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the all-order `r`-site inclusive Pauli
correlation hierarchy (`general_graph_normal_form.tex`, Eq. `eq:general-r-site-correlation-hierarchy`). -/
def GeneralRSiteCorrelationHierarchySpec : Prop :=
  (∀ (Delta mu : ℝ) (r j : ℕ),
    0 ≤ Delta → 0 < mu → 1 ≤ j → j ≤ r →
    0 < rSiteHierarchyCoeff Delta mu r j) ∧
  (∀ Delta mu : ℝ,
    rSiteHierarchyCoeff Delta mu 1 1 = 3 * (Delta + 1) ^ 2 / (Real.exp 1 * mu)) ∧
  (∀ (Delta mu coreNormZ : ℝ) (SigmaInc : ℕ → ℝ) (SigmaPair : ℝ),
    SigmaPair = 2 * SigmaInc 2 →
    rSiteInclusiveHierarchyBound Delta mu coreNormZ 1 SigmaInc =
      (3 * (Delta + 1) ^ 2 / (Real.exp 1 * mu)) * coreNormZ * SigmaInc 1 +
        2 * (Delta + 1) * Real.exp (-mu) * coreNormZ * SigmaPair) ∧
  (∀ (mu q_len : ℝ) (s : ℕ),
    1 ≤ s → 0 < mu → 0 ≤ q_len →
    (q_len * Real.exp (-(mu * q_len / (s : ℝ)))) ^ s ≤
      ((s : ℝ) / (Real.exp 1 * mu)) ^ s)

theorem general_r_site_correlation_hierarchy_spec_holds :
    GeneralRSiteCorrelationHierarchySpec :=
  ⟨fun _ _ _ _ hD hmu hj1 hjr => rSiteHierarchyCoeff_pos hD hmu hj1 hjr,
   rSiteHierarchyCoeff_one_one,
   rSiteInclusiveHierarchyBound_r_one,
   fun _ _ _ hs hmu hq => cauchy_exp_poly_envelope_bound hs hmu hq⟩

/-- Independently restated specification of anchored two-to-one shell dominance,
closed Riccati bootstrap comparison, and dual-regime end-to-end generator/propagator bounds
(`general_graph_normal_form.tex`, Eqs. `eq:anchored-two-to-one-shell-dominance`–`eq:anchored-bootstrap-end-to-end-bounds`). -/
def AnchoredTwoToOneBootstrapSpec : Prop :=
  (∀ (Sigma1 Sigma2 kappa_pair Upsilon_1 deltaHNorm C_pair N omega T_star : ℝ) (m : ℕ),
    0 ≤ kappa_pair →
    Sigma1 ≤ Upsilon_1 * deltaHNorm →
    Sigma2 ≤ kappa_pair * Sigma1 + C_pair * N * (|omega| ^ m + Real.exp (-Real.pi * T_star) * |omega|) →
    Sigma2 ≤ anchoredTwoShellBound kappa_pair Upsilon_1 deltaHNorm C_pair N omega T_star m) ∧
  (∀ (C_boot alpha_boot beta_boot omega T_star : ℝ) (m : ℕ),
    0 ≤ C_boot →
    Real.exp (-Real.pi * T_star) ≤ |omega| ^ m →
    alpha_boot * anchoredBootstrapMajorant C_boot omega m +
      beta_boot * (anchoredBootstrapMajorant C_boot omega m) ^ 2 ≤
        2 * C_boot * |omega| ^ (m + 1) →
    anchoredRiccatiRHS C_boot alpha_boot beta_boot omega T_star
        (anchoredBootstrapMajorant C_boot omega m) m ≤
      anchoredBootstrapMajorantDeriv C_boot omega m) ∧
  (∀ (deltaH_total phiNorm deltaH_anc propDiff K_phi K_anc K_norm d_star N omega : ℝ) (m : ℕ),
    1 ≤ m → 0 < d_star → 0 < N → omega ≠ 0 →
    K_norm = K_phi + K_anc → 0 ≤ K_norm →
    deltaH_total ≤ phiNorm + deltaH_anc →
    phiNorm ≤ K_phi * N * |omega| ^ (m + 1) →
    deltaH_anc ≤ K_anc * N * |omega| ^ (m + 1) →
    propDiff ≤
      ((1 - Real.exp (-(d_star / 4) * N * omega ^ 2)) /
        ((d_star / 4) * N * omega ^ 2)) * deltaH_total →
    deltaH_total ≤ K_norm * N * |omega| ^ (m + 1) ∧
    propDiff ≤ anchoredEndToEndPropagatorBound K_norm d_star N omega m)

theorem anchored_two_to_one_bootstrap_spec_holds :
    AnchoredTwoToOneBootstrapSpec :=
  ⟨fun _ _ _ _ _ _ _ _ _ m hkap hs1 hs2 => anchoredTwoShell_dominance m hkap hs1 hs2,
   fun _ _ _ _ _ _ hC hhor hwin => anchoredRiccati_bootstrap_comparison hC hhor hwin,
   fun _ _ _ _ _ _ _ _ _ _ _ hm hd hN hω hKeq hK0 htri hphi hanc hprop =>
     anchored_end_to_end_generator_and_propagator_bounds hm hd hN hω hKeq hK0 htri hphi hanc hprop⟩

/-- Independently restated specification of the unconditional truncated-Duhamel
generating-function bound
(`general_graph_normal_form.tex`, Eq. `eq:truncated-duhamel-generating-function-bound`). -/
def TruncatedDuhamelGeneratingSpec : Prop :=
  (∀ theta nu_pp L_F coreNormW N : ℝ,
    0 ≤ theta → theta ≤ (Real.exp nu_pp - 1) / 2 →
    0 ≤ L_F → 0 ≤ coreNormW → 0 ≤ N →
    0 ≤ truncatedDuhamelGeneratingBound theta nu_pp L_F coreNormW N ∧
    (1 + 2 * theta) * Real.exp (-nu_pp) ≤ 1 ∧
    truncatedDuhamelGeneratingBound theta nu_pp L_F coreNormW N ≤
      L_F * coreNormW * N) ∧
  (∀ theta nu_pp L_F W₁ W₂ N : ℝ,
    0 ≤ theta → 0 ≤ L_F → 0 ≤ N → W₁ ≤ W₂ →
    truncatedDuhamelGeneratingBound theta nu_pp L_F W₁ N ≤
      truncatedDuhamelGeneratingBound theta nu_pp L_F W₂ N)

theorem truncated_duhamel_generating_spec_holds :
    TruncatedDuhamelGeneratingSpec :=
  ⟨fun _ _ _ _ _ hth0 hthup hL hW hN =>
     truncatedDuhamelGeneratingBound_nonneg_and_le hth0 hthup hL hW hN,
   fun _ _ _ _ _ _ hth0 hL hN hW =>
     truncatedDuhamelGeneratingBound_mono hth0 hL hN hW⟩

/-! ## 2. Concrete `r`-Site Hierarchy and Cauchy Envelope Consumer -/

/-- Concrete instantiation at `Delta = 2`, `mu = 1`, `coreNormZ = 3`, `r = 2`,
`s = 2`, `q_len = 4`. -/
theorem hierarchy_and_cauchy_envelope_consumer :
    0 < rSiteHierarchyCoeff 2 1 2 1 ∧
    0 < rSiteHierarchyCoeff 2 1 2 2 ∧
    rSiteHierarchyCoeff 2 1 1 1 = 27 / Real.exp 1 ∧
    0 ≤ rSiteInclusiveHierarchyBound 2 1 3 2 (fun j => (j : ℝ)) ∧
    (4 * Real.exp (-(1 * 4 / (2 : ℝ)))) ^ (2 : ℕ) ≤
      ((2 : ℝ) / (Real.exp 1 * 1)) ^ (2 : ℕ) := by
  have h21 := rSiteHierarchyCoeff_pos (Delta := 2) (mu := 1) (r := 2) (j := 1)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have h22 := rSiteHierarchyCoeff_pos (Delta := 2) (mu := 1) (r := 2) (j := 2)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have h11 : rSiteHierarchyCoeff 2 1 1 1 = 27 / Real.exp 1 := by
    rw [rSiteHierarchyCoeff_one_one]
    ring
  have h_inc := rSiteInclusiveHierarchyBound_nonneg
    (Delta := 2) (mu := 1) (coreNormZ := 3) 2 (SigmaInc := fun j => (j : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun j _ => Nat.cast_nonneg j) (by norm_num)
  have h_env := cauchy_exp_poly_envelope_bound
    (mu := 1) (q_len := 4) (s := 2)
    (by decide) (by norm_num) (by norm_num)
  exact ⟨h21, h22, h11, h_inc, h_env⟩

/-! ## 3. Concrete Anchored Bootstrap and Truncated-Duhamel Consumer -/

/-- Concrete instantiation of two-to-one shell dominance and truncated-Duhamel
generating bound at `theta = 0`, `nu_pp = 1`, `L_F = 2`, `coreNormW = 3`, `N = 8`. -/
theorem anchored_bootstrap_and_duhamel_consumer :
    anchoredTwoShellBound 2 3 4 1 8 (1 / 2) 1 2 =
      24 + 8 * (|(1 / 2 : ℝ)| ^ (2 : ℕ) + Real.exp (-Real.pi * 1) * |(1 / 2 : ℝ)|) ∧
    0 ≤ truncatedDuhamelGeneratingBound 0 1 2 3 8 ∧
    truncatedDuhamelGeneratingBound 0 1 2 3 8 ≤ 48 ∧
    truncatedDuhamelGeneratingBound 0 1 2 3 8 ≤
      truncatedDuhamelGeneratingBound 0 1 2 5 8 := by
  have h_two :
      anchoredTwoShellBound 2 3 4 1 8 (1 / 2) 1 2 =
        24 + 8 * (|(1 / 2 : ℝ)| ^ (2 : ℕ) + Real.exp (-Real.pi * 1) * |(1 / 2 : ℝ)|) := by
    unfold anchoredTwoShellBound
    ring
  have h_exp1 : (0 : ℝ) ≤ (Real.exp 1 - 1) / 2 := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have h_duh := truncatedDuhamelGeneratingBound_nonneg_and_le
    (theta := 0) (nu_pp := 1) (L_F := 2) (coreNormW := 3) (N := 8)
    (by norm_num) h_exp1 (by norm_num) (by norm_num) (by norm_num)
  have h_duh_le : truncatedDuhamelGeneratingBound 0 1 2 3 8 ≤ 48 := by
    have h := h_duh.2.2
    linarith
  have h_mono := truncatedDuhamelGeneratingBound_mono
    (theta := 0) (nu_pp := 1) (L_F := 2) (W₁ := 3) (W₂ := 5) (N := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_two, h_duh.1, h_duh_le, h_mono⟩

/-! ## 4. Axiom Audit -/

#print axioms rSiteHierarchyCoeff_pos
#print axioms rSiteHierarchyCoeff_one_one
#print axioms rSiteInclusiveHierarchyBound_nonneg
#print axioms rSiteInclusiveHierarchyBound_mono
#print axioms rSiteInclusiveHierarchyBound_r_one
#print axioms cauchy_exp_poly_envelope_bound
#print axioms anchoredTwoShell_dominance
#print axioms anchoredRiccati_bootstrap_comparison
#print axioms anchored_end_to_end_generator_and_propagator_bounds
#print axioms truncatedDuhamelGeneratingBound_nonneg_and_le
#print axioms truncatedDuhamelGeneratingBound_mono
#print axioms general_r_site_correlation_hierarchy_spec_holds
#print axioms anchored_two_to_one_bootstrap_spec_holds
#print axioms truncated_duhamel_generating_spec_holds
#print axioms hierarchy_and_cauchy_envelope_consumer
#print axioms anchored_bootstrap_and_duhamel_consumer

end Qatlib.Tests.LCHSAnchoredInfluenceBootstrap
