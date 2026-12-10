import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrimitiveTableBudget
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalTranscript
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Positive-Height (`R + J = p + 1`) Table-Lowered Density Precision & Concrete Instantiation Endpoint

This module unifies the positive-height (`R + J = p + 1`) finite-table compiler pipeline
(`RegisteredScanFiniteSourcePlan`, `RegisteredScanPrimitiveTableBudget`), the table-lowered
quantum programs and channels (`RegisteredScanTableEndpoint.repeatedProgramFromTables`,
`RegisteredScanTableEndpoint.repeatedChannelFromTables`), the multi-event `tm0` transcript
completion theorem (`RegisteredScanTranscriptCompletion.registered_scan_master_transcript_completion`),
the target density convergence theorems (`RegisteredScanSourceConvergence`), and the concrete
`TableBlock` instances (`GrandDAGConcreteTableInstances`) into self-contained positive-height
table-lowered endpoints:

1. `original_system_error_fromTables`, `original_density_error_fromTables`, and
   `original_density_precision_fromTables`:
   Direct system-channel and target qsample density trace-distance convergence for
   `repeatedChannelFromTables` and `repeatedProgramFromTables`, paired with closed-form
   primitive-table width, gate, driver-loop, and initial-emitter bounds
   (`primitiveCleanupWidthBound`, `primitiveWordGateBound`, `primitiveDriverBudgetBitsBound`,
   `primitiveInitialEmitBudgetBound`).
2. Numerical field lemmas for `unitPairBlock`:
   `unitPairBlock_fields_probability`, `unitPairBlock_fields_ratio`,
   `unitPairBlock_probability_denom_pos`, `unitPairBlock_ratio_denom_pos`,
   `unitPairBlock_probabilityValue_eq_one`, and `unitPairBlock_ratioValue_eq_one`.
3. Concrete positive-height (`R = p + 1, J = 0`) identity/unit-pair instantiations
   (`identitySource`, `identityGrand`, `identitySlots`, `uniformIdentityLaw`,
   `matchesLookup_identity_positiveHeight`, `concrete_positiveHeight_reference_fromTables`,
   `concrete_positiveHeight_density_error_fromTables`,
   `concrete_positiveHeight_one_state_density_error_fromTables`, and
   `concrete_positiveHeight_master_transcript_completion`) with zero external `General.Matches`
   or `MatchesLookup` hypotheses.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout RegisteredScanController
open RegisteredScanFiniteSourcePlan RegisteredScanPrimitiveTableBudget
open GrandDAGConcreteTableInstances RegisteredScan
open RegisteredScanExternalTranscript RegisteredScanTranscriptCompletion
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: General Positive-Height Table-Lowered System & Density Convergence Endpoints -/

variable {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}

/-- Table-lowered positive-height (`R + J = p + 1`) system-channel error bound on
`repeatedChannelFromTables` and `repeatedProgramFromTables`, paired with closed-form
primitive-table bounds on physical wire width `L`, single-step gate count `W'.length`,
multi-step path gate/measurement/query counts, driver-loop bit budget `B_loop`, and
initial-emitter bit budget `B_emit`. -/
theorem original_system_error_fromTables
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
    (hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (X : Operator n) :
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
    Matrix.traceNorm
      (ch.map (I * X * I.conjTranspose) -
        I * ((weightedLift S π)^[j]) X * I.conjTranspose) / 2 ≤
      (j : ℝ) * (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) *
        Matrix.traceNorm X ∧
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  have hch := repeatedChannelFromTables_map κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hprog := repeatedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hwf := repeatedProgramFromTables_wellFormed κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hsys := RegisteredScanSourceConvergence.original_system_error
    G π P image pre hMatch prob ratio k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    hsmall b hb hb2 j X
  dsimp only at hsys
  rw [← hch] at hsys
  have hgate := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  dsimp only at hgate
  rw [← hprog] at hgate
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  exact ⟨hsys, hwf, hgate, hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩

/-- Table-lowered positive-height (`R + J = p + 1`) target qsample density trace-distance
error bound on `repeatedChannelFromTables` and `repeatedProgramFromTables`, paired with
closed-form primitive-table bounds on physical wire width `L`, single-step gate count `W'.length`,
multi-step path gate/measurement/query counts, driver-loop bit budget `B_loop`, and
initial-emitter bit budget `B_emit`. -/
theorem original_density_error_fromTables
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
    (hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u) :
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
    Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤
      (j : ℝ) * (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) +
        Real.sqrt (c * u) ∧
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  have hch := repeatedChannelFromTables_map κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hprog := repeatedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hwf := repeatedProgramFromTables_wellFormed κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hdens := RegisteredScanSourceConvergence.original_density_error
    G π P image pre hMatch prob ratio k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    hsmall b hb hb2 j ρ hρ c u hc hmass hsurv
  dsimp only at hdens
  rw [← hch] at hdens
  have hgate := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  dsimp only at hgate
  rw [← hprog] at hgate
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  exact ⟨hdens.1, hdens.2, hwf, hgate, hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩

/-- Table-lowered positive-height (`R + J = p + 1`) `ε`-precision qsample density convergence
on `repeatedChannelFromTables` and `repeatedProgramFromTables`, paired with closed-form
primitive-table bounds on physical wire width `L`, single-step gate count `W'.length`,
multi-step path gate/measurement/query counts, driver-loop bit budget `B_loop`, and
initial-emitter bit budget `B_emit`. -/
theorem original_density_precision_fromTables
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  have hch := repeatedChannelFromTables_map κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hprog := repeatedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hprim := original_density_precision_primitive_tables G π P
    imageT image preT pre hMatch probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only at hprim
  rw [← hch, ← hprog] at hprim
  exact hprim

/-! ## Section 2: Concrete Positive-Height (`R = p + 1, J = 0`) Identity & Unit-Pair Instantiation -/

/-- When `0 < B`, the decoded probability pair of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is identically `(1, 1)`. -/
@[simp] theorem unitPairBlock_fields_probability {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (r : Fin κ) :
    (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).probability r = (1, 1) := by
  simp [GrandDAGCounts.fields, unitPairBlock_decodePair _ B hB]

/-- When `0 < B`, the decoded ratio pair of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is identically `(1, 1)`. -/
@[simp] theorem unitPairBlock_fields_ratio {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (x a : Fin n) :
    (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).ratio x a = (1, 1) := by
  simp [GrandDAGCounts.fields, unitPairBlock_decodePair _ B hB]

/-- When `0 < B`, the decoded probability denominator of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is positive (`1 > 0`). -/
theorem unitPairBlock_probability_denom_pos {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (r : Fin κ) :
    0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).probability r).2 := by
  simp [unitPairBlock_fields_probability n κ hB r]

/-- When `0 < B`, the decoded ratio denominator of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is positive (`1 > 0`). -/
theorem unitPairBlock_ratio_denom_pos {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (x a : Fin n) :
    0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).ratio x a).2 := by
  simp [unitPairBlock_fields_ratio n κ hB x a]

/-- When `0 < B`, the decoded `probabilityValue` of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is identically `1`. -/
@[simp] theorem unitPairBlock_probabilityValue_eq_one {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (r : Fin κ) :
    (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).probabilityValue r = 1 := by
  simp [GrandNumericalFields.probabilityValue, unitPairBlock_fields_probability n κ hB r]

/-- When `0 < B`, the decoded `ratioValue` of `GrandDAGCounts.fields` instantiated on
`unitPairBlock R B` and `unitPairBlock (2 * m) B` is identically `1`. -/
@[simp] theorem unitPairBlock_ratioValue_eq_one {m B R : ℕ} (n κ : ℕ)
    (hB : 0 < B) (x a : Fin n) :
    (GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
      (unitPairBlock R B) (unitPairBlock (2 * m) B)).ratioValue x a = 1 := by
  simp [GrandNumericalFields.ratioValue, unitPairBlock_fields_ratio n κ hB x a]

/-- Concrete identity coupling source on `Fin n`: every state `x` maps deterministically
to `x` on both copies. -/
def identitySource (n : ℕ) : CouplingSource (Fin n) where
  kernel a x := if x = a then 1 else 0
  coupling a b x y := if x = a ∧ y = b then 1 else 0
  nonneg _ _ _ _ := by split_ifs <;> norm_num
  stochastic x := by simp
  marginal_left a x y := by by_cases hx : x = a <;> simp [hx]
  marginal_right b x y := by by_cases hy : y = b <;> simp [hy]
  absorbing a b x := by
    by_cases ha : x = a <;> by_cases hb : a = b <;> subst_vars <;> simp_all
  symmetric a b x y := by
    by_cases ha : x = a <;> by_cases hb : y = b <;> simp [ha, hb]

/-- Single-seed (`κ = 1`) grand representation of `identitySource n`. -/
def identityGrand (n : ℕ) : GrandRepresentation (identitySource n) 1 where
  probability _ := 1
  nonneg _ := by norm_num
  normalized := by simp
  image _ x := x
  coupling_eq a b x y := by
    by_cases ha : x = a <;> by_cases hb : y = b <;> simp [identitySource, ha, hb]

/-- Single-slot (`2 ^ 0 = 1`) weighted preimage lookup for `identityGrand n`. -/
def identitySlots (n : ℕ) : WeightedGrandSlots (identityGrand n) (2 ^ 0) where
  lookup a _ _ := some a
  sound a _ _ x hx := by
    injection hx with hx'
    exact hx'.symm
  nodup _ _ j k _ _ _ := Fin.ext (by omega)
  complete_pos _ _ x := ⟨0, rfl⟩

/-- Uniform stationary law on `identitySource n` for any `0 < n`. -/
noncomputable def uniformIdentityLaw (n : ℕ) (hn : 0 < n) :
    StationaryLaw (identitySource n) where
  prob _ := 1 / (n : ℝ)
  positive _ := by positivity
  normalized := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [hnR]
  stationary a := by simp [identitySource]

@[simp] theorem uniformIdentityLaw_ratio (n : ℕ) (hn : 0 < n) (x a : Fin n) :
    (uniformIdentityLaw n hn).prob x / (uniformIdentityLaw n hn).prob a = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [uniformIdentityLaw, hnR]

/-- For any `n ≤ 2 ^ m` and any seed bit-width `R`, `identityGrand n` and `identitySlots n`
satisfy `GrandDAGScan.MatchesLookup` with respect to `identityImageBlock m R` and
`identityPreimageBlock m R 0`. -/
theorem matchesLookup_identity_positiveHeight {n m R : ℕ} (hN : n ≤ 2 ^ m) :
    GrandDAGScan.MatchesLookup (identityGrand n) (identitySlots n).lookup
      (identityImageBlock m R) (identityPreimageBlock m R 0) :=
  matchesLookup_identity (identityGrand n) (identitySlots n).lookup
    hN (Nat.one_le_pow R 2 (by decide)) (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem concrete_bar_lt_one (k : ℕ) (hk : 1 ≤ k) :
    ((1 * 2 ^ 0 : ℕ) : ℝ) * (1 * 0 + 0 + 0 * 0 + 1 / ((2 ^ k : ℕ) : ℝ)) < 1 := by
  have hpow : (2 : ℕ) ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hpowR : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
  have hdiv : 1 / ((2 ^ k : ℕ) : ℝ) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  simpa using hdiv

/-- Unconditional concrete positive-height (`R = p + 1, J = 0`) instantiation of
`repeated_raw_reference_from_tables` and `partialCleanupFromTables_primitive_budgets`
on `identityImageTable m (p + 1)`, `identityPreimageTable m (p + 1) 0`,
`unitPairTable (p + 1) B`, and `unitPairTable (2 * m) B`, with zero external
`General.Matches` or `MatchesLookup` hypotheses. -/
theorem concrete_positiveHeight_reference_fromTables
    {n m B p : ℕ} (hn : 0 < n) (hN : n ≤ 2 ^ m)
    (k : ℕ) (hB : 0 < B) (hk : 1 ≤ k) (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b)
    (j q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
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
    let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    let stepErr :=
      12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((1 * 2 ^ 0 : ℕ) : ℝ) * (1 * 0 + 0 + 0 * 0 + 1 / ((2 ^ k : ℕ) : ℝ)))
    Matrix.traceNorm
      (tensorLeft ch.map (I * X * I.conjTranspose) -
        I * ((fun Y => tensorLeft (weightedMap (identitySource n) (uniformIdentityLaw n hn)) Y)^[j]) X *
          I.conjTranspose) / 2 ≤
      (j : ℝ) * stepErr * Matrix.traceNorm X ∧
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  have href := repeated_raw_reference_from_tables
    (identityGrand n) (uniformIdentityLaw n hn) (identitySlots n)
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (matchesLookup_identity_positiveHeight hN)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1))
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B)
    (unitPairBlock_probability_denom_pos n 1 hB)
    (unitPairBlock_ratio_denom_pos n 1 hB)
    1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun x a => by rw [uniformIdentityLaw_ratio n hn x a])
    (fun r => by simp [unitPairBlock_probabilityValue_eq_one n 1 hB r, identityGrand])
    (fun x a => by simp [unitPairBlock_ratioValue_eq_one n 1 hB x a, uniformIdentityLaw_ratio n hn x a])
    (concrete_bar_lt_one k hk)
    b hb hb2 j q X
  dsimp only at href
  have hwf := repeatedProgramFromTables_wellFormed 1
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1)) b hb
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B) j
  have hprog := repeatedProgramFromTables_eq 1
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1)) b hb
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B) j
  have hgate := repeatedProgram_gate_bound_primitive 1
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1)) b hb
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B) j
  dsimp only at hgate
  rw [← hprog] at hgate
  have hbud := partialCleanupFromTables_primitive_budgets 1
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1)) b hb
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B) j
  exact ⟨href.1, hwf, hgate, hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩

/-- Unconditional concrete positive-height (`R = p + 1, J = 0`) instantiation of
`original_density_error_fromTables` on `identityImageTable m (p + 1)`,
`identityPreimageTable m (p + 1) 0`, `unitPairTable (p + 1) B`, and `unitPairTable (2 * m) B`
with zero external `General.Matches` or `MatchesLookup` hypotheses. -/
theorem concrete_positiveHeight_density_error_fromTables
    {n m B p : ℕ} (hn : 0 < n) (hN : n ≤ 2 ^ m)
    (k : ℕ) (hB : 0 < B) (hk : 1 ≤ k) (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b)
    (j : ℕ) (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * (uniformIdentityLaw n hn).prob x)
    (hsurv : ∀ x y, SourcePair.survival (identitySource n) j x y ≤ u) :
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
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := ch.map (I * ρ * I.conjTranspose)
    let stepErr :=
      12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((1 * 2 ^ 0 : ℕ) : ℝ) * (1 * 0 + 0 + 0 * 0 + 1 / ((2 ^ k : ℕ) : ℝ)))
    IsDensityOperator Y ∧
    Matrix.traceNorm (Y - I * sourceTarget (uniformIdentityLaw n hn) * I.conjTranspose) / 2 ≤
      (j : ℝ) * stepErr + Real.sqrt (c * u) ∧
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
  original_density_error_fromTables
    (identityGrand n) (uniformIdentityLaw n hn) (identitySlots n)
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (matchesLookup_identity_positiveHeight hN)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1))
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B)
    (unitPairBlock_probability_denom_pos n 1 hB)
    (unitPairBlock_ratio_denom_pos n 1 hB)
    1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun x a => by rw [uniformIdentityLaw_ratio n hn x a])
    (fun r => by simp [unitPairBlock_probabilityValue_eq_one n 1 hB r, identityGrand])
    (fun x a => by simp [unitPairBlock_ratioValue_eq_one n 1 hB x a, uniformIdentityLaw_ratio n hn x a])
    (concrete_bar_lt_one k hk)
    b hb hb2 j ρ hρ c u hc hmass hsurv

/-- Unconditional concrete positive-height (`R = p + 1, J = 0`) single-state (`n = 1`)
density error endpoint: classical pair survival (`u = 0`) and numerical field errors
(`ep = 0, er = 0`) vanish identically, so the trace distance between `repeatedChannelFromTables`
and the encoded qsample target is bounded purely by the rotation and count-radix residual
`(j : ℝ) * (12 * (p + 1) / 2 ^ b + Real.sqrt (2 / 2 ^ k))`. -/
theorem concrete_positiveHeight_one_state_density_error_fromTables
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  have hN : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hdens := concrete_positiveHeight_density_error_fromTables (p := p)
    Nat.one_pos hN k hB hk b hb hb2 j ρ hρ
    1 0 (by norm_num)
    (fun x => by simp [uniformIdentityLaw])
    (fun x y => by
      rw [GrandSingletonWord.subsingleton_survival_zero (S := identitySource 1) (le_refl 1) j x y])
  dsimp only at hdens
  obtain ⟨hY, hdist, hwf, hgate, hL, hW, hBloop, hBemit⟩ := hdens
  refine ⟨hY, ?_, hwf, hgate, hL, hW, hBloop, hBemit⟩
  simpa using hdist

/-- Unconditional concrete positive-height (`R = p + 1, J = 0`) instantiation of
`registered_scan_master_transcript_completion` on `identityGrand n`, `uniformIdentityLaw n hn`,
`identitySlots n`, `identityImageTable m (p + 1)`, `identityPreimageTable m (p + 1) 0`,
`unitPairTable (p + 1) B`, and `unitPairTable (2 * m) B`, with zero external `General.Matches`
or `MatchesLookup` hypotheses. -/
theorem concrete_positiveHeight_master_transcript_completion :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_raw : ℕ),
      0 < C_raw ∧
      ∀ {n m B p : ℕ} (hn : 0 < n) (_hN : n ≤ 2 ^ m)
        (k : ℕ) (hB : 0 < B)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (j : ℕ) (_hj : 1 ≤ j)
        (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (_hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
        (_hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((1 * 2 ^ 0 : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ)
        (c u : ℝ) (_hc : 0 ≤ c) (_hmass : ∀ x, 1 ≤ c * (uniformIdentityLaw n hn).prob x)
        (_hsurv : ∀ x y, SourcePair.survival (identitySource n) j x y ≤ u)
        (_hmix : c * u ≤ ε ^ 2 / 4),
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
        let W' := partialCleanupWordFromTables 1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables 1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := repeatedChannelFromTables 1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + (p + 1) + 3 * m) ∧
            tr.measurements ≤ j * (p + 1)) ∧
          L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
          W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          RegisteredScanDriverLoop.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_raw * k₀ * B_loop ^ 3) (C_raw * k₀ * B_loop ^ 3) ∧
          ExternalTranscriptRuns MG MM C_raw W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
          eventStateDenote W' ws V ev₀ st₀ = prog ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal) ∧
          k₀ + totalSteps + stateBudget W' ws V stFinal ≤ stateBudget W' ws V (initial j) ∧
          k₀ + totalSteps ≤ j * (W'.length + V.length + 4 * ws.length + 4) + 2 ∧
          k₀ + totalSteps ≤
            j * (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m + 4 * (p + 1) + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        (IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget (uniformIdentityLaw n hn) * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, hMaster⟩ :=
    registered_scan_master_transcript_completion
  refine ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, ?_⟩
  intro n m B p hn hN k hB b hb hb2 j hj ε hε hε1 hrot hround ρ hρ c u hc hmass hsurv hmix
  exact hMaster
    (identityGrand n) (uniformIdentityLaw n hn) (identitySlots n)
    (identityImageTable m (p + 1)) (identityImageBlock m (p + 1))
    (identityPreimageTable m (p + 1) 0) (identityPreimageBlock m (p + 1) 0)
    (matchesLookup_identity_positiveHeight hN)
    (unitPairTable (p + 1) B) (unitPairBlock (p + 1) B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB (Nat.add_zero (p + 1))
    (matches_identityImageTable m (p + 1))
    (matches_identityPreimageTable m (p + 1) 0)
    (matches_unitPairTable (p + 1) B)
    (matches_unitPairTable (2 * m) B)
    (unitPairBlock_probability_denom_pos n 1 hB)
    (unitPairBlock_ratio_denom_pos n 1 hB)
    1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun x a => by rw [uniformIdentityLaw_ratio n hn x a])
    (fun r => by simp [unitPairBlock_probabilityValue_eq_one n 1 hB r, identityGrand])
    (fun x a => by simp [unitPairBlock_ratioValue_eq_one n 1 hB x a, uniformIdentityLaw_ratio n hn x a])
    b hb hb2 j hj ε hε hε1 hrot
    (by positivity)
    (by positivity)
    hround ρ hρ c u hc hmass hsurv hmix

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPositiveHeightTable
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable
  (original_system_error_fromTables
   original_density_error_fromTables
   original_density_precision_fromTables
   unitPairBlock_fields_probability
   unitPairBlock_fields_ratio
   unitPairBlock_probability_denom_pos
   unitPairBlock_ratio_denom_pos
   unitPairBlock_probabilityValue_eq_one
   unitPairBlock_ratioValue_eq_one
   identitySource
   identityGrand
   identitySlots
   uniformIdentityLaw
   uniformIdentityLaw_ratio
   matchesLookup_identity_positiveHeight
   concrete_positiveHeight_reference_fromTables
   concrete_positiveHeight_density_error_fromTables
   concrete_positiveHeight_one_state_density_error_fromTables
   concrete_positiveHeight_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPositiveHeightTable

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export RegisteredScanPositiveHeightTable
  (original_system_error_fromTables
   original_density_error_fromTables
   original_density_precision_fromTables
   unitPairBlock_fields_probability
   unitPairBlock_fields_ratio
   unitPairBlock_probability_denom_pos
   unitPairBlock_ratio_denom_pos
   unitPairBlock_probabilityValue_eq_one
   unitPairBlock_ratioValue_eq_one
   identitySource
   identityGrand
   identitySlots
   uniformIdentityLaw
   uniformIdentityLaw_ratio
   matchesLookup_identity_positiveHeight
   concrete_positiveHeight_reference_fromTables
   concrete_positiveHeight_density_error_fromTables
   concrete_positiveHeight_one_state_density_error_fromTables
   concrete_positiveHeight_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export RegisteredScanPositiveHeightTable
  (original_system_error_fromTables
   original_density_error_fromTables
   original_density_precision_fromTables
   concrete_positiveHeight_reference_fromTables
   concrete_positiveHeight_density_error_fromTables
   concrete_positiveHeight_one_state_density_error_fromTables
   concrete_positiveHeight_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable
  (original_system_error_fromTables
   original_density_error_fromTables
   original_density_precision_fromTables
   unitPairBlock_fields_probability
   unitPairBlock_fields_ratio
   unitPairBlock_probability_denom_pos
   unitPairBlock_ratio_denom_pos
   unitPairBlock_probabilityValue_eq_one
   unitPairBlock_ratioValue_eq_one
   identitySource
   identityGrand
   identitySlots
   uniformIdentityLaw
   uniformIdentityLaw_ratio
   matchesLookup_identity_positiveHeight
   concrete_positiveHeight_reference_fromTables
   concrete_positiveHeight_density_error_fromTables
   concrete_positiveHeight_one_state_density_error_fromTables
   concrete_positiveHeight_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization
