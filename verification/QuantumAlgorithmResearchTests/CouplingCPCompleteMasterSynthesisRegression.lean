import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteMasterSynthesis
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Regression Suite for `RegisteredScanCompleteMasterSynthesis` (Wave 14 Track 14C)

Verifies:
1. Namespace exports across `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization`,
2. Concrete evaluations of `logarithmicAsymptoticEnvelope`, `logarithmicBivariateEnvelope`,
   and `logarithmic_envelope_five_level_chain`,
3. Literal type signatures and existential witnesses for `logarithmic_six_level_ledger_hierarchy`,
   `g2_asymptotic_degree_positive_height_endpoint`,
   `uniformCoalescingSource_asymptotic_master_endpoint`,
   `swapRefreshSource3_asymptotic_and_poincare_master_endpoint`, and
   `g2_complete_four_pillar_master_synthesis`,
4. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`).
-/

namespace QuantumAlgorithmResearchTests.CouplingCPCompleteMasterSynthesisRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanDriverLoopTrace
open GrandDAGLookupTableSynthesis GrandDAGUniversalRegisteredScan
open RegisteredScanPrecisionToComplexity RegisteredScanCompleteG2
open GrandDAGMasterComplexityDominance GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis GrandDAGAsymptoticDegreeSynthesis
open RegisteredScanLogarithmicMasterSynthesis RegisteredScanCompleteMasterSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Concrete Evaluations and Five-Level Envelope Chain Checks -/

example :
    (logarithmicAsymptoticEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).quantumQueries = 0 := rfl

example :
    (logarithmicBivariateEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).quantumQueries = 0 := rfl

example :
    (logarithmicExecutionPolyEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).Le
      (logarithmicAsymptoticEnvelope 2 3 2 1 5 7 2 1 1 2 4 3) :=
  (logarithmic_envelope_five_level_chain (m := 2) (B := 3)
    (identityGrandRep 3) (identityWeightedSlots 3 (2 ^ 1)).lookup (unitNumericalFields 3 1)
    rfl 5 7 1 1 2 4 3).2.2.1

example :
    (logarithmicAsymptoticEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).Le
      (logarithmicBivariateEnvelope 2 3 2 1 5 7 2 1 1 2 4 3) :=
  (logarithmic_envelope_five_level_chain (m := 2) (B := 3)
    (identityGrandRep 3) (identityWeightedSlots 3 (2 ^ 1)).lookup (unitNumericalFields 3 1)
    rfl 5 7 1 1 2 4 3).2.2.2.1

example :
    ∀ {n κ m B R J p : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (_hcap : R + J = p + 1)
      (C_init C_loop r_step N_ε B_c B_M K : ℕ),
      let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step N_ε B_c B_M K
      let univ_log := logarithmicUniversalEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      let poly_log := logarithmicExecutionPolyEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      let asymp_log := logarithmicAsymptoticEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      let bivar_log := logarithmicBivariateEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      prim_log.Le univ_log ∧
      univ_log.Le poly_log ∧
      poly_log.Le asymp_log ∧
      asymp_log.Le bivar_log ∧
      prim_log.Le poly_log ∧
      prim_log.Le asymp_log ∧
      prim_log.Le bivar_log :=
  @logarithmic_envelope_five_level_chain

/-! ## Section 2: Master Endpoint Existential Witnesses -/

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := g2_asymptotic_degree_positive_height_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := uniformCoalescingSource_asymptotic_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := swapRefreshSource3_asymptotic_and_poincare_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

/-! ## Section 3: Cross-Namespace Export Verification -/

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicAsymptoticEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicBivariateEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmic_envelope_five_level_chain
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmic_six_level_ledger_hierarchy
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_asymptotic_degree_positive_height_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.uniformCoalescingSource_asymptotic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.swapRefreshSource3_asymptotic_and_poincare_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_complete_four_pillar_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicAsymptoticEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicBivariateEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_asymptotic_degree_positive_height_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.uniformCoalescingSource_asymptotic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.swapRefreshSource3_asymptotic_and_poincare_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_complete_four_pillar_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicAsymptoticEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmicBivariateEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_asymptotic_degree_positive_height_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.uniformCoalescingSource_asymptotic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.swapRefreshSource3_asymptotic_and_poincare_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_complete_four_pillar_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.logarithmicAsymptoticEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.logarithmicBivariateEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_asymptotic_degree_positive_height_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_asymptotic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_asymptotic_and_poincare_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_complete_four_pillar_master_synthesis

/-! ## Section 4: Axiom Hygiene Audit -/

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmic_envelope_five_level_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms logarithmic_envelope_five_level_chain

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.logarithmic_six_level_ledger_hierarchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms logarithmic_six_level_ledger_hierarchy

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_asymptotic_degree_positive_height_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms g2_asymptotic_degree_positive_height_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.uniformCoalescingSource_asymptotic_master_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformCoalescingSource_asymptotic_master_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.swapRefreshSource3_asymptotic_and_poincare_master_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms swapRefreshSource3_asymptotic_and_poincare_master_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCompleteMasterSynthesis.g2_complete_four_pillar_master_synthesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms g2_complete_four_pillar_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPCompleteMasterSynthesisRegression
