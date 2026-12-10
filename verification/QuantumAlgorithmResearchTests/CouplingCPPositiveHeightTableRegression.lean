import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPositiveHeightTableEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

namespace QuantumAlgorithmResearchTests.CouplingCPPositiveHeightTableRegression

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCounts
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- 1. Check main declarations in RegisteredScanPositiveHeightTable
#check @original_system_error_fromTables
#check @original_density_error_fromTables
#check @original_density_precision_fromTables
#check @unitPairBlock_fields_probability
#check @unitPairBlock_fields_ratio
#check @unitPairBlock_probability_denom_pos
#check @unitPairBlock_ratio_denom_pos
#check @unitPairBlock_probabilityValue_eq_one
#check @unitPairBlock_ratioValue_eq_one
#check @identitySource
#check @identityGrand
#check @identitySlots
#check @uniformIdentityLaw
#check @uniformIdentityLaw_ratio
#check @matchesLookup_identity_positiveHeight
#check @concrete_positiveHeight_reference_fromTables
#check @concrete_positiveHeight_density_error_fromTables
#check @concrete_positiveHeight_one_state_density_error_fromTables
#check @concrete_positiveHeight_master_transcript_completion

-- 2. Check namespace re-exports
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_system_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_density_precision_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_reference_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_one_state_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_master_transcript_completion
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_system_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.original_density_precision_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_reference_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_one_state_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable.concrete_positiveHeight_master_transcript_completion
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.original_system_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.original_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.original_density_precision_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.concrete_positiveHeight_reference_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.concrete_positiveHeight_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.concrete_positiveHeight_one_state_density_error_fromTables
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.concrete_positiveHeight_master_transcript_completion

-- 3. Literal type restatements

/-- Literal restatement of `unitPairBlock_probabilityValue_eq_one` and
`unitPairBlock_ratioValue_eq_one`. -/
theorem unitPairBlock_fields_values_signature {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (r : Fin κ) (x a : Fin n) :
    (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).probabilityValue r = 1 ∧
      (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (unitPairBlock R B) (unitPairBlock (2 * m) B)).ratioValue x a = 1 :=
  ⟨unitPairBlock_probabilityValue_eq_one n κ hB r,
   unitPairBlock_ratioValue_eq_one n κ hB x a⟩

/-- Literal restatement of `matchesLookup_identity_positiveHeight`. -/
theorem matchesLookup_identity_positiveHeight_signature {n m R : ℕ} (hN : n ≤ 2 ^ m) :
    GrandDAGScan.MatchesLookup (identityGrand n) (identitySlots n).lookup
      (identityImageBlock m R) (identityPreimageBlock m R 0) :=
  matchesLookup_identity_positiveHeight hN

/-- Literal restatement of `original_density_precision_fromTables`. -/
theorem original_density_precision_fromTables_signature
    {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (hj : 1 ≤ j)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
    (hepb : ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1))
    (herb : er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
    (hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
    (hmix : c * u ≤ ε ^ 2 / 4) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := ch.map (I * ρ * I.conjTranspose)
    IsDensityOperator Y ∧
    Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
    observedWellFormed prog ∧
    (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
      tr.measurements ≤ j * R) ∧
    L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
    W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
  original_density_precision_fromTables G π P
    imageT image preT pre hMatch probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix

/-- Literal restatement of `concrete_positiveHeight_one_state_density_error_fromTables`. -/
theorem concrete_positiveHeight_one_state_density_error_fromTables_signature
    {m B p : ℕ} (k : ℕ) (hB : 0 < B) (hk : 1 ≤ k) (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b)
    (j : ℕ) (ρ : Operator 1) (hρ : IsDensityOperator ρ) :
    let hcap : (p + 1) + 0 = p + 1 := Nat.add_zero (p + 1)
    let imageT := identityImageTable m (p + 1)
    let image := identityImageBlock m (p + 1)
    let preT := identityPreimageTable m (p + 1) 0
    let pre := identityPreimageBlock m (p + 1) 0
    let probT := unitPairTable (p + 1) B
    let prob := unitPairBlock (p + 1) B
    let ratioT := unitPairTable (2 * m) B
    let ratio := unitPairBlock (2 * m) B
    let himage := matches_identityImageTable m (p + 1)
    let hpre := matches_identityPreimageTable m (p + 1) 0
    let hprob := matches_unitPairTable (p + 1) B
    let hratio := matches_unitPairTable (2 * m) B
    let g := RegisteredScanSourceBank.leafArray 1 pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables
      1 imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    let prog := repeatedProgramFromTables 1 imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let ch := repeatedChannelFromTables 1 imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let I := RegisteredScanObserved.inputFrame g image pre b hb 1
    let Y := ch.map (I * ρ * I.conjTranspose)
    let stepErr :=
      12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((1 * 2 ^ 0 : ℕ) : ℝ) * (1 * 0 + 0 + 0 * 0 + 1 / ((2 ^ k : ℕ) : ℝ)))
    IsDensityOperator Y ∧
    Matrix.traceNorm (Y - I * sourceTarget (uniformIdentityLaw 1 Nat.one_pos) * I.conjTranspose) / 2 ≤
      (j : ℝ) * stepErr ∧
    observedWellFormed prog ∧
    (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + (p + 1) + 3 * m) ∧
      tr.measurements ≤ j * (p + 1)) ∧
    L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
    W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
  concrete_positiveHeight_one_state_density_error_fromTables k hB hk b hb hb2 j ρ hρ

-- 4. Axiom audits
#print axioms original_system_error_fromTables
#print axioms original_density_error_fromTables
#print axioms original_density_precision_fromTables
#print axioms unitPairBlock_probabilityValue_eq_one
#print axioms unitPairBlock_ratioValue_eq_one
#print axioms matchesLookup_identity_positiveHeight
#print axioms concrete_positiveHeight_reference_fromTables
#print axioms concrete_positiveHeight_density_error_fromTables
#print axioms concrete_positiveHeight_one_state_density_error_fromTables
#print axioms concrete_positiveHeight_master_transcript_completion

end QuantumAlgorithmResearchTests.CouplingCPPositiveHeightTableRegression
