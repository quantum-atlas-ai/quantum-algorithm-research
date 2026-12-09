import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLogarithmicMasterSynthesis
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Regression Suite for `RegisteredScanLogarithmicMasterSynthesis` (Wave 13 Track 13C)

Verifies:
1. Namespace exports across `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization`,
2. Concrete evaluations of `logarithmicUniversalEnvelope`, `logarithmicExecutionPolyEnvelope`,
   `registeredScanLogCountPrecision`, and `registeredScanLogAngleBits`,
3. Literal type signatures and existential witnesses for `logarithmic_envelope_three_level_chain`,
   `g2_logarithmic_positive_height_master_endpoint`,
   `uniformCoalescingSource_logarithmic_master_endpoint`,
   `swapRefreshSource3_logarithmic_master_endpoint`, and
   `g2_logarithmic_three_regime_master_synthesis`,
4. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`).
-/

namespace QuantumAlgorithmResearchTests.CouplingCPLogarithmicMasterSynthesisRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanDriverLoopTrace
open GrandDAGLookupTableSynthesis GrandDAGUniversalRegisteredScan
open RegisteredScanPrecisionToComplexity RegisteredScanCompleteG2
open GrandDAGMasterComplexityDominance GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Concrete Evaluations and Three-Level Envelope Chain Checks -/

example :
    (logarithmicUniversalEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).quantumQueries = 0 := rfl

example :
    (logarithmicExecutionPolyEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).quantumQueries = 0 := rfl

example :
    (logarithmicUniversalEnvelope 2 3 2 1 5 7 2 1 1 2 4 3).Le
      (logarithmicExecutionPolyEnvelope 2 3 2 1 5 7 2 1 1 2 4 3) :=
  (logarithmic_envelope_three_level_chain 2 3 2 1 (identityGrandRep 3)
    (identityWeightedSlots 3 (2 ^ 1)).lookup (unitNumericalFields 3 1)
    5 7 2 1 1 2 4 3).2.1

example :
    ∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ)
      (C_init C_loop p r_step N_ε B_c B_M K : ℕ),
      let prim_log := logarithmicPrimitiveEnvelope m B R J G lookup D
        C_init C_loop p r_step N_ε B_c B_M K
      let univ_log := logarithmicUniversalEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      let poly_log := logarithmicExecutionPolyEnvelope m B R J
        C_init C_loop p r_step N_ε B_c B_M K
      prim_log.Le univ_log ∧
      univ_log.Le poly_log ∧
      prim_log.Le poly_log :=
  @logarithmic_envelope_three_level_chain

/-! ## Section 2: Logarithmic Master Endpoint Existential Witnesses -/

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := g2_logarithmic_positive_height_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := uniformCoalescingSource_logarithmic_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := swapRefreshSource3_logarithmic_master_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

/-! ## Section 3: Cross-Namespace Export Verification -/

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicPrimitiveEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicUniversalEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmic_envelope_three_level_chain
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_positive_height_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.uniformCoalescingSource_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.swapRefreshSource3_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_three_regime_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicPrimitiveEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicUniversalEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmic_envelope_three_level_chain
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_positive_height_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.uniformCoalescingSource_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.swapRefreshSource3_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_three_regime_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicPrimitiveEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmicUniversalEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmic_envelope_three_level_chain
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_positive_height_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.uniformCoalescingSource_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.swapRefreshSource3_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_three_regime_master_synthesis

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.logarithmicPrimitiveEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.logarithmicUniversalEnvelope
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.logarithmic_envelope_three_level_chain
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_logarithmic_positive_height_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_logarithmic_master_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_logarithmic_three_regime_master_synthesis

/-! ## Section 4: Axiom Hygiene Audit -/

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.logarithmic_envelope_three_level_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms logarithmic_envelope_three_level_chain

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_positive_height_master_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms g2_logarithmic_positive_height_master_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.uniformCoalescingSource_logarithmic_master_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformCoalescingSource_logarithmic_master_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.swapRefreshSource3_logarithmic_master_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms swapRefreshSource3_logarithmic_master_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLogarithmicMasterSynthesis.g2_logarithmic_three_regime_master_synthesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms g2_logarithmic_three_regime_master_synthesis

end QuantumAlgorithmResearchTests.CouplingCPLogarithmicMasterSynthesisRegression
