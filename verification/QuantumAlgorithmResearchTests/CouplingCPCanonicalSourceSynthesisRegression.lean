import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCanonicalSourceSynthesis
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Regression Suite for `RegisteredScanCanonicalSourceSynthesis` (Wave 12 Track 12C)

Verifies:
1. Namespace exports across `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization`,
2. Concrete evaluations of `identityWeightedSlots`, `unitNumericalFields`,
   `uniformCoalescingFields`, `swapWeightedSlots3`, `swapNumericalFields3`, and
   `swapRefreshFields3`,
3. Literal type signatures of `twoWayGrandRep`, `twoWayWeightedSlots`,
   `identitySource_cardinality_polynomial_endpoint`,
   `uniformCoalescingSource_complete_g2_endpoint`,
   `swapSource3_cardinality_polynomial_endpoint`, and
   `swapRefreshSource3_complete_g2_endpoint`,
4. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`).
-/

namespace QuantumAlgorithmResearchTests.CouplingCPCanonicalSourceSynthesisRegression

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
open RegisteredScanCanonicalSourceSynthesis
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Concrete Evaluations and Structural Checks -/

example : (identityWeightedSlots 3 4).lookup 1 0 0 = some 1 := rfl
example : (identityWeightedSlots 3 4).lookup 1 0 2 = none := rfl

example : (unitNumericalFields 3 1).probability 0 = (1, 1) := rfl
example : (unitNumericalFields 3 1).ratio 2 1 = (1, 1) := rfl
example : (unitNumericalFields 3 1).probabilityValue 0 = 1 :=
  unitNumericalFields_probabilityValue_eq_one 3 1 0
example : (unitNumericalFields 3 1).ratioValue 2 1 = 1 :=
  unitNumericalFields_ratioValue_eq_one 3 1 2 1

example : (uniformCoalescingFields 4).probability 0 = (1, 5) := rfl
example : (uniformCoalescingFields 4).ratio 0 1 = (1, 1) := rfl

example : (swapWeightedSlots3 4).lookup 2 1 0 = some (1 - 2) := rfl
example : (swapWeightedSlots3 4).lookup 2 1 1 = none := rfl

example : swapNumericalFields3.probability 0 = (1, 3) := rfl
example : swapNumericalFields3.ratio 0 2 = (1, 1) := rfl
example : swapNumericalFields3.probabilityValue 0 = swapGrandRep.probability 0 :=
  swapNumericalFields3_probabilityValue_eq 0
example : swapNumericalFields3.ratioValue 1 2 = swapLaw3.prob 1 / swapLaw3.prob 2 :=
  swapNumericalFields3_ratioValue_eq 1 2

example : (swapRefreshFields3 1 4).probability (Fin.castAdd 3 (0 : Fin 3)) = (3, 12) := rfl
example : (swapRefreshFields3 1 4).probability (Fin.natAdd 3 (0 : Fin 3)) = (1, 12) := rfl
example : (swapRefreshFields3 1 4).ratio 0 2 = (1, 1) := rfl

/-! ## Section 2: General Two-Way Mixture & Slot Lifting Signatures -/

example :
    ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
      {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
      (_G₀ : GrandRepresentation S₀ κ₀) (_G₁ : GrandRepresentation S₁ κ₁)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      GrandRepresentation (twoWaySource S₀ S₁ α hα0 hα1) (κ₀ + κ₁) :=
  @twoWayGrandRep

example :
    ∀ {n κ₀ κ₁ s : ℕ} {S₀ S₁ : CouplingSource (Fin n)}
      {G₀ : GrandRepresentation S₀ κ₀} {G₁ : GrandRepresentation S₁ κ₁}
      (_P₀ : WeightedGrandSlots G₀ s) (_P₁ : WeightedGrandSlots G₁ s)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      WeightedGrandSlots (twoWayGrandRep G₀ G₁ α hα0 hα1) s :=
  @twoWayWeightedSlots

example :
    ∀ {n κ s : ℕ} [NeZero s] {S : CouplingSource (Fin n)}
      {G : GrandRepresentation S κ} (_P : WeightedGrandSlots G s)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      WeightedGrandSlots (lazyGrandRep G α hα0 hα1) s :=
  @lazyWeightedSlots

noncomputable example :
    ∀ {n κ s : ℕ} {S : CouplingSource (Fin n)}
      {G : GrandRepresentation S κ} (_P : WeightedGrandSlots G s)
      (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (_hns : n ≤ s),
      WeightedGrandSlots (refreshGrandRep G π α hα0 hα1) s :=
  @refreshWeightedSlots

/-! ## Section 3: Canonical Source Endpoint Signatures -/

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := identitySource_cardinality_polynomial_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := uniformCoalescingSource_complete_g2_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := swapSource3_cardinality_polynomial_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    ∃ (q_init : ℕ) (_M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (_ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (_MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (_MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, _⟩ := swapRefreshSource3_complete_g2_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

/-! ## Section 4: Cross-Namespace Export Verification -/

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.twoWayGrandRep
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.twoWayWeightedSlots
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.identityWeightedSlots
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.coalescingGrandSlots
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.lazyGrandRep
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.lazyWeightedSlots
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.refreshGrandRep
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.refreshWeightedSlots
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.unitNumericalFields
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.identitySource_cardinality_polynomial_endpoint
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingSource
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingLaw
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingGrandRep
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.coalescingWeightedSlots
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingFields
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingSource_complete_g2_endpoint
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapWeightedSlots3
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapNumericalFields3
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapSource3_cardinality_polynomial_endpoint
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshSource3
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshLaw3
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshGrandRep3
noncomputable example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshWeightedSlots3
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshFields3
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshSource3_complete_g2_endpoint

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.identitySource_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingSource_complete_g2_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapSource3_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshSource3_complete_g2_endpoint

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.identitySource_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingSource_complete_g2_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapSource3_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshSource3_complete_g2_endpoint

example := @QuantumAlgorithmResearch.CouplingCPCharacterization.identitySource_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.uniformCoalescingSource_complete_g2_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.swapSource3_cardinality_polynomial_endpoint
example := @QuantumAlgorithmResearch.CouplingCPCharacterization.swapRefreshSource3_complete_g2_endpoint

/-! ## Section 5: Axiom Hygiene Audit -/

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.identitySource_cardinality_polynomial_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms identitySource_cardinality_polynomial_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.uniformCoalescingSource_complete_g2_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformCoalescingSource_complete_g2_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapSource3_cardinality_polynomial_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms swapSource3_cardinality_polynomial_endpoint

/-- info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis.swapRefreshSource3_complete_g2_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms swapRefreshSource3_complete_g2_endpoint

end QuantumAlgorithmResearchTests.CouplingCPCanonicalSourceSynthesisRegression
