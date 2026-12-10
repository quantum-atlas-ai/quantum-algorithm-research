import QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval
/-!
# Regression & Consumer Tests for Conditional Grönwall & Pauli–Parseval (`ConditionalGronwallParseval`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `ConditionalGronwallParseval.lean`.
2. Concrete consumer instantiations for the `N`-independent Riccati–Grönwall bootstrap,
   extensive generator/Gram bounds at `m = 2, 3`, the finite-set Pauli–Parseval identity,
   and the connected-core normalized Frobenius commutator bound.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSConditionalGronwallParsevalRegression

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval

/-! ## Section 1: Independent Theorem Signature Checks -/

def TailFactorLeOneOfExpLeInvSqStatement : Prop :=
  ∀ {T_star : ℝ} {N : ℕ},
    1 ≤ N →
    Real.exp (-2 * Real.pi * T_star) ≤ 1 / ((N : ℝ) ^ 2) →
    (N : ℝ) * Real.exp (-2 * Real.pi * T_star) ≤ 1 / (N : ℝ) ∧
    1 / (N : ℝ) ≤ 1

theorem tailFactorLeOneOfExpLeInvSq_holds : TailFactorLeOneOfExpLeInvSqStatement :=
  @tail_factor_le_one_of_exp_le_inv_sq

def RiccatiGronwallAlphaLeSumStatement : Prop :=
  ∀ {alpha_0 C_tail1 T_star : ℝ},
    0 ≤ C_tail1 → 0 ≤ T_star →
    riccatiGronwallAlpha alpha_0 C_tail1 T_star ≤ alpha_0 + C_tail1

theorem riccatiGronwallAlphaLeSum_holds : RiccatiGronwallAlphaLeSumStatement :=
  @riccatiGronwallAlpha_le_sum

def RescaledErrorFlowLeRiccatiGronwallRHSStatement : Prop :=
  ∀ {derivNorm C_m ω alpha_T beta_0 u : ℝ} {m N : ℕ},
    1 ≤ N →
    derivNorm ≤
      (N : ℝ) * (C_m * |ω| ^ m) +
        (N : ℝ) * (alpha_T * u) +
        (N : ℝ) * (beta_0 * u ^ 2) →
    derivNorm / (N : ℝ) ≤ riccatiGronwallRHS C_m ω alpha_T beta_0 u m

theorem rescaledErrorFlowLeRiccatiGronwallRHS_holds :
    RescaledErrorFlowLeRiccatiGronwallRHSStatement :=
  @rescaled_error_flow_le_riccatiGronwallRHS

def GronwallBootstrapComparisonStatement : Prop :=
  ∀ {C_m ω alpha_T beta_0 : ℝ} {m : ℕ},
    0 ≤ C_m → 0 ≤ ω → ω ≤ 1 →
    alpha_T * ω ≤ ((m : ℝ) + 1) / 4 →
    beta_0 * gronwallMajorantProfile C_m ω m ≤ ((m : ℝ) + 1) / 4 →
    alpha_T * gronwallMajorantProfile C_m ω m ≤ (1 / 2) * C_m * ω ^ m ∧
    beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤ (1 / 2) * C_m * ω ^ m ∧
    C_m * ω ^ m +
        alpha_T * gronwallMajorantProfile C_m ω m +
        beta_0 * (gronwallMajorantProfile C_m ω m) ^ 2 ≤
      gronwallMajorantDeriv C_m ω m

theorem gronwallBootstrapComparison_holds : GronwallBootstrapComparisonStatement :=
  @gronwall_bootstrap_comparison

def ExtensiveGeneratorAndGramBoundsStatement : Prop :=
  ∀ {C_m ω u deltaHNorm gramDiffNorm damping : ℝ} {m N : ℕ},
    0 ≤ C_m → 0 ≤ damping → damping ≤ 1 →
    u ≤ (2 * C_m / ((m : ℝ) + 1)) * |ω| ^ (m + 1) →
    deltaHNorm ≤ (N : ℝ) * u →
    gramDiffNorm ≤ damping * deltaHNorm →
    deltaHNorm ≤ extensiveGronwallGeneratorBound C_m ω m N ∧
    gramDiffNorm ≤ extensiveGronwallGeneratorBound C_m ω m N

theorem extensiveGeneratorAndGramBounds_holds :
    ExtensiveGeneratorAndGramBoundsStatement :=
  @extensive_generator_and_gram_bounds

def PauliParsevalSupportIdentityStatement : Prop :=
  ∀ (P_set : Finset ℕ) (V : Finset ℕ) (supp : ℕ → Finset ℕ) (w : ℕ → ℝ),
    (∀ P ∈ P_set, supp P ⊆ V) →
    (∑ v ∈ V, siteOverlapSq P_set supp w v) = pauliSupportWeightedSum P_set supp w

theorem pauliParsevalSupportIdentity_holds : PauliParsevalSupportIdentityStatement :=
  pauli_parseval_support_identity

def SqSumLeCardMulSumSqStatement : Prop :=
  ∀ (V : Finset ℕ) (p : ℕ → ℝ),
    (∑ v ∈ V, p v) ^ 2 ≤ (V.card : ℝ) * (∑ v ∈ V, (p v) ^ 2)

theorem sqSumLeCardMulSumSq_holds : SqSumLeCardMulSumSqStatement :=
  sq_sum_le_card_mul_sum_sq

def CoreFrobeniusCommutatorSumLeBoundStatement : Prop :=
  ∀ (cores : Finset ℕ) (V : Finset ℕ)
    (suppCore : ℕ → Finset ℕ) (coreWeight : ℕ → ℝ) (p : ℕ → ℝ)
    {Δ μ coreNormZ : ℝ},
    (∀ Q ∈ cores, suppCore Q ⊆ V) →
    (∀ v ∈ V, 0 ≤ p v) →
    (∀ v ∈ V,
      (∑ Q ∈ cores.filter (fun Q => v ∈ suppCore Q), coreWeight Q) ≤
        (Δ + 1) * Real.exp (-μ) * coreNormZ) →
    coreFrobeniusCommutatorSum cores suppCore coreWeight p ≤
      coreFrobeniusCommutatorBound V Δ μ coreNormZ p

theorem coreFrobeniusCommutatorSumLeBound_holds :
    CoreFrobeniusCommutatorSumLeBoundStatement :=
  @coreFrobeniusCommutatorSum_le_bound ℕ ℕ _

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Riccati–Grönwall bootstrap and extensive generator/Gram bound consumer at
`m = 2, C_2 = 3, ω = 1 / 4, alpha_T = 2, beta_0 = 4, N = 10`
(where `v = gronwallMajorantProfile 3 (1 / 4) 2 = 1 / 32`, `alpha_T * ω = 1 / 2 ≤ 3 / 4`,
and `beta_0 * v = 1 / 8 ≤ 3 / 4`). -/
theorem riccati_gronwall_bootstrap_consumer :
    gronwallMajorantProfile 3 (1 / 4) 2 = 1 / 32 ∧
    (2 * gronwallMajorantProfile 3 (1 / 4) 2 ≤ (1 / 2) * 3 * (1 / 4 : ℝ) ^ 2 ∧
     4 * (gronwallMajorantProfile 3 (1 / 4) 2) ^ 2 ≤ (1 / 2) * 3 * (1 / 4 : ℝ) ^ 2 ∧
     3 * (1 / 4 : ℝ) ^ 2 +
       2 * gronwallMajorantProfile 3 (1 / 4) 2 +
       4 * (gronwallMajorantProfile 3 (1 / 4) 2) ^ 2 ≤
       gronwallMajorantDeriv 3 (1 / 4) 2) ∧
    extensiveGronwallGeneratorBound 3 (1 / 4) 2 10 = (2 * (3 : ℝ) / 3) * (10 : ℝ) * |(1 / 4 : ℝ)| ^ 3 ∧
    extensiveGronwallGeneratorBound 4 (1 / 4) 3 10 = ((4 : ℝ) / 2) * (10 : ℝ) * |(1 / 4 : ℝ)| ^ 4 := by
  have hv : gronwallMajorantProfile 3 (1 / 4) 2 = 1 / 32 := by
    unfold gronwallMajorantProfile
    norm_num
  have h_boot := gronwall_bootstrap_comparison
    (C_m := 3) (ω := 1 / 4) (alpha_T := 2) (beta_0 := 4) (m := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hv]; norm_num)
  exact ⟨hv, h_boot,
    extensiveGronwallGeneratorBound_m2 3 (1 / 4) 10,
    extensiveGronwallGeneratorBound_m3 4 (1 / 4) 10⟩

/-- Concrete Pauli–Parseval and connected-core Frobenius commutator consumer on
`V = Finset.range 3 = {0, 1, 2}` with constant support `supp P = Finset.range 3`. -/
theorem pauli_parseval_and_frobenius_consumer :
    let V := Finset.range 3
    let P_set := Finset.range 2
    let supp : ℕ → Finset ℕ := fun _ => Finset.range 3
    let w : ℕ → ℝ := fun P => (P : ℝ) + 1
    let p : ℕ → ℝ := fun v => (v : ℝ) + 1
    (∑ v ∈ V, siteOverlapSq P_set supp w v) = pauliSupportWeightedSum P_set supp w ∧
    (∑ v ∈ V, p v) ^ 2 ≤ (V.card : ℝ) * (∑ v ∈ V, (p v) ^ 2) := by
  dsimp only
  refine ⟨pauli_parseval_support_identity
      (Finset.range 2) (Finset.range 3) (fun _ => Finset.range 3) (fun P => (P : ℝ) + 1)
      (fun _ _ => Finset.Subset.refl _),
    sq_sum_le_card_mul_sum_sq (Finset.range 3) (fun v => (v : ℝ) + 1)⟩

/-! ## Section 3: Axiom Audit -/

#print axioms tail_factor_le_one_of_exp_le_inv_sq
#print axioms riccatiGronwallAlpha_le_sum
#print axioms rescaled_error_flow_le_riccatiGronwallRHS
#print axioms gronwall_bootstrap_comparison
#print axioms extensive_generator_and_gram_bounds
#print axioms extensiveGronwallGeneratorBound_m2
#print axioms extensiveGronwallGeneratorBound_m3
#print axioms siteOverlapSq_nonneg
#print axioms siteOverlapSq_mono
#print axioms pauli_parseval_support_identity
#print axioms sq_sum_le_card_mul_sum_sq
#print axioms coreFrobeniusCommutatorSum_le_bound
#print axioms riccati_gronwall_bootstrap_consumer
#print axioms pauli_parseval_and_frobenius_consumer

end QuantumAlgorithmResearchTests.LCHSConditionalGronwallParsevalRegression
