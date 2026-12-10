import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTableEndpoint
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

/-! Strict regression tests for `RegisteredScanTableEndpoint`:
literal type signatures for the table-lowered quantum programs/channels,
single-step and `j`-step quantum reference error and path resource bounds,
and the unified quantum channel + paid TM0 classical driver endpoint,
plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPTableEndpoint
open Turing
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker

example {m B R J k p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let e := wires g b hb hcap pre.nodes (block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    observedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio =
      RegisteredScanObserved.program g image pre b hb hcap ∧
    repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j =
      RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
    stateDenote W' (seedWires e) (GrandReturned.swapWord e) (initial j) =
      repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j ∧
    observedWellFormed
      (repeatedProgramFromTables κ imageT image preT pre probT prob ratioT ratio
        k hB hcap b hb himage hpre hprob hratio j) ∧
    (repeatedChannelFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j).map =
      (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map :=
  ⟨observedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   repeatedProgramFromTables_eq κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j,
   stateDenote_initial_fromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j,
   repeatedProgramFromTables_wellFormed κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j,
   repeatedChannelFromTables_map κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j⟩

example {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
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
      t.queries = 0 ∧ t.gates ≤ W'.length + R ∧ t.measurements ≤ R) :=
  observed_raw_reference_from_tables G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 q X

example {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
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
      t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R) :=
  repeated_raw_reference_from_tables G π P imageT image preT pre hMatch probT prob ratioT ratio
    k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2 j q X

example {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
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
      t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R) :=
  repeated_raw_reference_precision_from_tables G π P imageT image preT pre hMatch
    probT prob ratioT ratio k hB hcap himage hpre hprob hratio hp hd
    C ep er ε hC0 hep her hC hpe hre b j q hb hb2 hκ hj hε hε1 hrot hη X

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (j : ℕ) {steps : ℕ} {s : State N}
    (hex : Execution W ws V steps (initial j) s) :
    stateRepeatFuel s ≤ j :=
  execution_stateRepeatFuel_le_initial W ws V j hex

example :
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
        (himage : Matches (WireEnum.fin m) imageT image)
        (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
        (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
        (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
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
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          finiteWordLegal L W' = true ∧
          0 < W'.length ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (Matrix.traceNorm
            (tensorLeft ch.map (I * X * I.conjTranspose) -
              I * ((fun Y => tensorLeft (weightedMap S π) Y)^[j]) X * I.conjTranspose) / 2 ≤
            (j : ℝ) * δ * Matrix.traceNorm X ∧
          (∀ ψ t, t ∈ observedTraces 1 prog ψ →
            t.queries = 0 ∧ t.gates ≤ j * (W'.length + R + 3 * m) ∧ t.measurements ≤ j * R)) ∧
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
            (C_meas * k_ev * B_loop ^ 3)) :=
  table_lowered_quantum_and_tm0_driver_endpoint

#print axioms observedProgramFromTables
#print axioms observedProgramFromTables_eq
#print axioms repeatedProgramFromTables
#print axioms repeatedProgramFromTables_eq
#print axioms stateDenote_initial_fromTables
#print axioms repeatedProgramFromTables_wellFormed
#print axioms repeatedChannelFromTables
#print axioms repeatedChannelFromTables_map
#print axioms observed_raw_reference_from_tables
#print axioms repeated_raw_reference_from_tables
#print axioms repeated_raw_reference_precision_from_tables
#print axioms execution_stateRepeatFuel_le_initial
#print axioms table_lowered_quantum_and_tm0_driver_endpoint

end Tests.CouplingCPTableEndpoint
