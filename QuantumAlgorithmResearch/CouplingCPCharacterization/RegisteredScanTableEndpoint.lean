import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFiniteSourcePlan
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanExternalEventStep
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatPrecision
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Unified table-lowered quantum channel and paid TM0 classical driver endpoint

This module connects the explicit `TableBlock.toData` lowering of the registered
scan/cleanup source word (`partialCleanupWordFromTables`, constructed without
`TableBlock.ofBlock` or `GrandBooleanFiniteData.reify`) to:

1. **Table-Lowered Quantum Programs and Channels**:
   - `observedProgramFromTables` and `repeatedProgramFromTables`, defined directly
     from `partialCleanupWordFromTables`, `GrandObserved.seedWires`, and
     `GrandReturned.swapWord`,
   - `stateDenote_initial_fromTables`: the controller's semantic denotation
     `stateDenote W' ws V (initial j)` equals `repeatedProgramFromTables ... j`,
   - `repeatedChannelFromTables` and `repeatedChannelFromTables_map`.
2. **Single-Step and `j`-Step Quantum Channel Error and Path Resource Bounds**:
   - `observed_raw_reference_from_tables`,
   - `repeated_raw_reference_from_tables`,
   - `repeated_raw_reference_precision_from_tables`.
3. **Unified Quantum Channel + Paid TM0 Driver Endpoint
   (`table_lowered_quantum_and_tm0_driver_endpoint`)**:
   - Combines the table-lowered quantum channel reference error and path resource
     bounds with the three fixed universal raw TM0 driver machines (`M_init` for
     initial plan emission to the first external event, `M_gate` for gate-event
     resumption, and `M_meas` for post-measurement outcome resumption) and
     repeat-fuel conservation (`stateRepeatFuel ≤ j`).
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker

variable {m B R J p : ℕ}

/-! ## 1. Table-Lowered Quantum Programs and Channels -/

/-- Single-step observed program constructed directly from `partialCleanupWordFromTables`
and `seedWires` (zero `TableBlock.ofBlock`, zero `Data.reify`). -/
noncomputable def observedProgramFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    ObservedCircuit (Reg (Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (block image pre).nodes)) :=
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let e := wires g b hb hcap pre.nodes (block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  labelPrepend W' (labelErase (seedWires e) (.halt false))

theorem observedProgramFromTables_eq (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    observedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio =
      RegisteredScanObserved.program
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap := by
  simp only [observedProgramFromTables, partialCleanupWordFromTables_eq,
    RegisteredScanObserved.program]

/-- `j`-step repeated observed program constructed directly from `partialCleanupWordFromTables`,
`seedWires`, and `GrandReturned.swapWord` (zero `TableBlock.ofBlock`, zero `Data.reify`). -/
noncomputable def repeatedProgramFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    ℕ → ObservedCircuit (Reg (Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
      b hb pre.nodes (block image pre).nodes))
  | 0 => .halt false
  | j + 1 =>
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    labelPrepend W'
      (labelErase (seedWires e)
        (labelPrepend (GrandReturned.swapWord e)
          (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio j)))

theorem repeatedProgramFromTables_eq (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j =
      RegisteredScanReturned.repeatedProgram
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [repeatedProgramFromTables, partialCleanupWordFromTables_eq,
      RegisteredScanReturned.repeatedProgram, ih]

/-- The controller denotation `stateDenote W' ws V (initial j)` on the table-lowered
source word `W'` equals `repeatedProgramFromTables ... j`. -/
theorem stateDenote_initial_fromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    RegisteredScanController.stateDenote W' (seedWires e) (GrandReturned.swapWord e)
      (RegisteredScanController.initial j) =
      repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j := by
  dsimp only
  rw [partialCleanupWordFromTables_eq, RegisteredScanController.initial_actual,
    repeatedProgramFromTables_eq]

theorem repeatedProgramFromTables_wellFormed (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    observedWellFormed
      (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j) := by
  rw [repeatedProgramFromTables_eq]
  exact RegisteredScanReturned.repeatedProgram_wellFormed
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
    image pre b hb hcap j

/-- Quantum channel induced by `repeatedProgramFromTables ... j`. -/
noncomputable def repeatedChannelFromTables (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    QuantumChannel
      (2 ^ (Width (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        b hb pre.nodes (block image pre).nodes))
      (2 ^ (Width (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        b hb pre.nodes (block image pre).nodes)) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv _)
      (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j))
    (relabelObserved_wellFormed _ _
      (repeatedProgramFromTables_wellFormed κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j))

theorem repeatedChannelFromTables_map (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    (repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j).map =
      (RegisteredScanReturned.repeatedChannel
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap j).map := by
  change labelQuantumMap
      (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j) =
    labelQuantumMap
      (RegisteredScanReturned.repeatedProgram
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap)
        image pre b hb hcap j)
  rw [repeatedProgramFromTables_eq]

/-! ## 2. Single-Step and `j`-Step Quantum Channel Error & Path Resource Bounds -/

/-- Single-step quantum reference error and path resource bounds for `observedProgramFromTables`. -/
theorem observed_raw_reference_from_tables {n κ : ℕ} {S : CouplingSource (Fin n)}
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
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let prog := observedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    let E := outputEmbedding (n := n) e (fun _ => false) ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft (labelQuantumMap prog) (I * X * I.conjTranspose) -
        E * tensorLeft (weightedMap S π) X * E.conjTranspose) / 2 ≤
      (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) *
        Matrix.traceNorm X ∧
    observedWellFormed prog ∧
    (∀ ψ t, t ∈ observedTraces 1 prog ψ →
      t.queries = 0 ∧ t.gates ≤ W'.length + R ∧ t.measurements ≤ R) := by
  dsimp only
  rw [observedProgramFromTables_eq, partialCleanupWordFromTables_eq]
  exact ⟨RegisteredScanObserved.original_raw_reference G π P image pre hMatch prob ratio
      k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 q X,
    (RegisteredScanObserved.program_resources
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).1,
    (RegisteredScanObserved.program_resources
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap).2⟩

/-- `j`-step quantum reference error and path resource bounds for `repeatedChannelFromTables`
and `repeatedProgramFromTables`. -/
theorem repeated_raw_reference_from_tables {n κ : ℕ} {S : CouplingSource (Fin n)}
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
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft ch.map (I * X * I.conjTranspose) -
        I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
      (j : ℝ) * (12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))) *
        Matrix.traceNorm X ∧
    (∀ ψ t, t ∈ observedTraces 1 prog ψ →
      t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R) := by
  dsimp only
  rw [repeatedChannelFromTables_map, repeatedProgramFromTables_eq, partialCleanupWordFromTables_eq]
  exact ⟨RegisteredScanReturned.original_raw_reference G P image pre prob ratio k hB hcap
      π hMatch hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j q X,
    RegisteredScanReturned.repeatedProgram_resources
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) image pre b hb hcap j⟩

/-- `j`-step quantum reference error under `RegisteredScanRepeatPrecision.repeat_budget`
on `repeatedChannelFromTables` and `repeatedProgramFromTables`, achieving half-trace
error at most `(ε / 2) * Matrix.traceNorm X`. -/
theorem repeated_raw_reference_precision_from_tables {n κ : ℕ} {S : CouplingSource (Fin n)}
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
    (C ep er ε : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
    (b j q : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b)
    (hκ : 0 < κ) (hj : 1 ≤ j) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
    (hη : C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ) ≤
      ε ^ 2 / (32 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j
    let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft ch.map (I * X * I.conjTranspose) -
        I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
      (ε / 2) * Matrix.traceNorm X ∧
    (∀ ψ t, t ∈ observedTraces 1 prog ψ →
      t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R) := by
  dsimp only
  have hL : 0 < κ * 2 ^ J := Nat.mul_pos hκ (Nat.pow_pos (by decide))
  obtain ⟨hbud, hsmall⟩ := RegisteredScanRepeatPrecision.repeat_budget
    (κ * 2 ^ J) (p + 1) j b (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) ε
    hL hj hε hε1 hrot hη
  obtain ⟨herr, hpaths⟩ := repeated_raw_reference_from_tables G π P
    imageT image preT pre hMatch probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j q X
  refine ⟨herr.trans ?_, hpaths⟩
  exact mul_le_mul_of_nonneg_right hbud (Matrix.traceNorm_nonneg X)

/-! ## 3. Unified Table-Lowered Quantum Channel + Paid TM0 Classical Driver Endpoint -/

/-- Any controller state reachable from `initial j` has `stateRepeatFuel s ≤ j`. -/
theorem execution_stateRepeatFuel_le_initial {N : ℕ} (W : List FiniteGateCode)
    (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ) {steps : ℕ} {s : State N}
    (hex : Execution W ws V steps (initial j) s) :
    stateRepeatFuel s ≤ j := by
  obtain ⟨trace, _, _, hcons⟩ := execution_repeatFuel_conservation W ws V hex
  rw [stateRepeatFuel_initial] at hcons
  omega

/-- Unified endpoint combining:
1. Explicit `TableBlock.toData` source lowering (`W' = RegisteredScanPartialCleanup.word g image pre b hb hcap`,
   `finiteWordLegal L W' = true`, `0 < W'.length`, and `stateDenote W' ws V (initial j) = prog`),
2. `j`-step quantum channel reference error and path resource bounds on `prog` and `ch`,
3. Paid raw TM0 initial plan emission to the first external event (`M_init`) with
   repeat-fuel conservation `stateRepeatFuel next₀ ≤ j`,
4. Paid raw TM0 gate-event resumption (`M_gate`) with repeat-fuel conservation
   `stateRepeatFuel next ≤ stateRepeatFuel before ∧ stateRepeatFuel next ≤ j`,
5. Paid raw TM0 measurement-outcome resumption (`M_meas`) with repeat-fuel conservation
   `stateRepeatFuel next ≤ stateRepeatFuel (.pending w (.erase rest :: ts)) ∧ stateRepeatFuel next ≤ j`. -/
theorem table_lowered_quantum_and_tm0_driver_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (q_gate : ℕ) (M_gate : TM0.Machine Symbol (Fin (q_gate + 1))) (C_gate : ℕ)
      (q_meas : ℕ) (M_meas : TM0.Machine Symbol (Fin (q_meas + 1))) (C_meas : ℕ),
      0 < C_init ∧ 0 < C_gate ∧ 0 < C_meas ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
        (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
        (_hMatch : MatchesLookup G P.lookup image pre)
        (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
        (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (himage : General.Matches (WireEnum.fin m) imageT image)
        (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
        (_hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
        (_hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (j q : ℕ)
        (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ),
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := Width g b hb pre.nodes (block image pre).nodes
        let e := wires g b hb hcap pre.nodes (block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := seedWires e
        let V := GrandReturned.swapWord e
        let prog := repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n ⊗ₖ (1 : Operator q)
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let δ := 12 * ((p + 1 : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) +
          Real.sqrt (2 * ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)))
        -- (1) Table-lowering, legality, nonemptiness, and controller-to-quantum denotation bridge
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          finiteWordLegal L W' = true ∧
          0 < W'.length ∧
          RegisteredScanController.stateDenote W' ws V (RegisteredScanController.initial j) = prog) ∧
        -- (2) Quantum channel reference error and path resource bounds
        (Matrix.traceNorm
            (tensorLeft ch.map (I * X * I.conjTranspose) -
              I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
            (j : ℝ) * δ * Matrix.traceNorm X ∧
          (∀ ψ t, t ∈ observedTraces 1 prog ψ →
            t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R)) ∧
        -- (3) Paid TM0 initial emit to first external event + fuel conservation
        (B_loop ≤ B_emit ∧
          ∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
            RegisteredScanDriverLoop.FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
            1 ≤ k₀ ∧
            k₀ ≤ stateBudget W' ws V (initial j) ∧
            event₀ ≠ .silent ∧
            Execution W' ws V k₀ (initial j) next₀ ∧
            stateRepeatFuel next₀ ≤ j ∧
            Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
              (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
              (C_init * k₀ * B_emit ^ 12)
              (C_init * k₀ * B_emit ^ 12)) ∧
        -- (4) Paid TM0 gate-event resumption + fuel conservation
        (∀ {steps k_ev : ℕ} {before : State L} (previous : FiniteGateCode)
            {ts : List (Task L)} {event : Event L} {next : State L},
          Execution W' ws V steps (initial j) before →
          advance W' ws V before none = .ok (.gate previous, .running ts) →
          RegisteredScanDriverLoop.FirstEvent W' ws V ts k_ev event next →
          Execution W' ws V (steps + 1 + k_ev) (initial j) next ∧
          stateRepeatFuel next ≤ stateRepeatFuel before ∧
          stateRepeatFuel next ≤ j ∧
          Runs M_gate (RegisteredScanDispatcher.reply W' ws V (.gate previous) (.running ts))
            (RegisteredScanDispatcher.reply W' ws V event next)
            (C_gate * k_ev * B_loop ^ 3)
            (C_gate * k_ev * B_loop ^ 3)) ∧
        -- (5) Paid TM0 measurement-outcome resumption + fuel conservation
        (∀ {steps k_ev : ℕ} (w : Fin L) (rest : List (Fin L)) (ts : List (Task L))
            (o : Fin 2) {event : Event L} {next : State L},
          Execution W' ws V steps (initial j) (.pending w (.erase rest :: ts)) →
          RegisteredScanDriverLoop.FirstEvent W' ws V (supply w o (.erase rest :: ts)) k_ev event next →
          Execution W' ws V (steps + 1 + k_ev) (initial j) next ∧
          stateRepeatFuel next ≤ stateRepeatFuel (.pending w (.erase rest :: ts)) ∧
          stateRepeatFuel next ≤ j ∧
          Runs M_meas
            (decide (o ≠ 0) :: RegisteredScanConfiguredMeasurement.response W' ws V w (.erase rest :: ts))
            (RegisteredScanDispatcher.reply W' ws V event next)
            (C_meas * k_ev * B_loop ^ 3)
            (C_meas * k_ev * B_loop ^ 3)) := by
  obtain ⟨q_init, M_init, C_init, hC_init, hInit⟩ := raw_first_event_from_source
  obtain ⟨q_gate, M_gate, C_gate, hC_gate, hGate⟩ := raw_gate_resume_first_event_fuel
  obtain ⟨q_meas, M_meas, C_meas, hC_meas, hMeas⟩ := raw_measure_outcome_first_event
  refine ⟨q_init, M_init, C_init, q_gate, M_gate, C_gate, q_meas, M_meas, C_meas,
    hC_init, hC_gate, hC_meas, ?_⟩
  intro m B R J p n κ S G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre hsmall
    b hb hb2 j q X
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let L := Width g b hb pre.nodes (block image pre).nodes
  let e := wires g b hb hcap pre.nodes (block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := seedWires e
  let V := GrandReturned.swapWord e
  have hW' : W' = RegisteredScanPartialCleanup.word g image pre b hb hcap :=
    partialCleanupWordFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have hlegal : finiteWordLegal L W' = true := by
    rw [hW']
    exact (RegisteredScanPartialCleanup.resources g image pre b hb hcap).1
  have hpos : 0 < W'.length :=
    partialCleanupWordFromTables_length_pos κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have hdenote := stateDenote_initial_fromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j
  have hq := repeated_raw_reference_from_tables G π P
    imageT image preT pre hMatch probT prob ratioT ratio k hB hcap
    himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j q X
  refine ⟨⟨hW', hlegal, hpos, hdenote⟩, hq, ?_, ?_, ?_⟩
  · refine ⟨RegisteredScanInitialEmit.counter_config_le_budget W' ws V j, ?_⟩
    obtain ⟨k₀, event₀, next₀, hfirst₀, hk₀, hbud₀, hne₀, hrun₀⟩ :=
      hInit (W' := W') (W := W') rfl (ws' := ws) (ws := ws) rfl (V' := V) (V := V) rfl j
    have hex₀ : Execution W' ws V k₀ (initial j) next₀ :=
      RegisteredScanDriverLoopTrace.execution hfirst₀
    have hfuel₀ : stateRepeatFuel next₀ ≤ j :=
      execution_stateRepeatFuel_le_initial W' ws V j hex₀
    exact ⟨k₀, event₀, next₀, hfirst₀, hk₀, hbud₀, hne₀, hex₀, hfuel₀, hrun₀⟩
  · intro steps k_ev before previous ts event next hexBefore hprev hfirst
    obtain ⟨hexNext, hfuelStep, hrunGate⟩ := hGate W' ws V previous hexBefore hprev hfirst
    exact ⟨hexNext, hfuelStep, execution_stateRepeatFuel_le_initial W' ws V j hexNext, hrunGate⟩
  · intro steps k_ev w rest ts o event next hexPending hfirst
    obtain ⟨hexNext, hfuelStep, hrunMeas⟩ := hMeas W' ws V w rest ts o hexPending hfirst
    exact ⟨hexNext, hfuelStep, execution_stateRepeatFuel_le_initial W' ws V j hexNext, hrunMeas⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
