import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2Synthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `RegisteredScanUnifiedG2Synthesis`:
literal type restatements for `g2_height_zero_singleton_table_synthesis`,
`g2_positive_height_registered_scan_synthesis`, and
`g2_rational_bank_and_perturbed_mixing_synthesis`, namespace re-export
checks, concrete finite-instance checks across all three G2 regimes, and
`#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearchTests.CouplingCPUnifiedG2SynthesisRegression

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan RegisteredScanExternalEventStep
open RegisteredScanExternalTranscript RegisteredScan
open RegisteredScanPrimitiveTableBudget
open RegisteredScanTranscriptSemantics RegisteredScanTranscriptCompletion
open GrandDAGTableHostBill GrandSingletonTableEndpoint DyadicPattern
open RegisteredScanUnifiedG2
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Literal Type Restatements of the Three Flagship G2 Synthesis Theorems -/

example
    {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ) :
    let W := GrandSingletonTableEndpoint.wordFromTables imageT image preT pre e himage hpre
    let Wt := GrandSingletonTableEndpoint.repeatedWordFromTables imageT image preT pre e himage hpre t
    let prog1 := GrandSingletonTableEndpoint.stepProgramFromTables imageT image preT pre e himage hpre
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables imageT image preT pre e himage hpre t
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables imageT image preT pre e himage hpre t
    (W = GrandSingletonWord.word image pre e ∧
      prog1 = GrandSingletonWord.stepProgram image pre e ∧
      Wt = GrandSingletonWord.repeatedWord image pre e t ∧
      prog = GrandSingletonWord.repeatedProgram image pre e t ∧
      chan.map = (GrandSingletonWord.repeatedChannel image pre e t).map) ∧
    ((GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
        imageT.nodes + preT.nodes + 3 * m + 5 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill (m + 0) imageT.nodes m ∧
      descriptorBitBound preT ≤ tableBlockBitBill (m + 0 + 0) preT.nodes (m + 1) ∧
      descriptorBitBound (GrandDAGScan.copyTable preT) ≤
        tableBlockBitBill (m + 0 + 0) preT.nodes m ∧
      descriptorBitBound (GrandDAGScan.blockTable (J := 0) imageT preT) ≤
        tableBlockBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) ∧
      Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
        dataBitBill (m + 0 + 0) preT.nodes m L ∧
      Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
        dataBitBill (m + 0) (scannerTableNodeBound imageT preT) (m + 0) L) ∧
    (finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
      Wt.length ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
      (∀ a : Fin n,
        ApplyGate (finiteCodeWordMatrix L W)
          (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
          Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
            ((GrandSingletonSource.imageEquiv G P).symm a))) ∧
      (∀ (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ),
        tensorLeft (labelQuantumMap prog)
          (GrandSingletonWord.embedReference image pre e bg X) =
          GrandSingletonWord.embedReference image pre e bg
            (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X))) ∧
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c u : ℝ), 0 ≤ c → (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, SourcePair.survival S t x y ≤ u) →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * u) ∧
        observedWellFormed prog ∧
        (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
          tr.queries = 0 ∧
          tr.gates = t * W.length ∧
          tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
          tr.measurements = 0)) ∧
    (∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c γ ε : ℝ), 0 ≤ c → 0 ≤ γ → γ ≤ 1 →
        (∀ x : Fin n, 1 ≤ c * π.prob x) →
        (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
        Real.sqrt (c * (1 - γ) ^ t) ≤ ε →
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
          Real.sqrt (c * (1 - γ) ^ t) ∧
        Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤ ε) :=
  g2_height_zero_singleton_table_synthesis imageT image preT pre e himage hpre G P hMatch π bg t

example :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1)))
      (C_raw : ℕ),
      0 < C_init ∧ 0 < C_raw ∧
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
        (_hp : ∀ r : Fin κ,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probability r).2)
        (_hd : ∀ x a : Fin n,
          0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r -
            G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n,
          |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a -
            π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (j : ℕ) (_hj : 1 ≤ j) (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (_hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb : ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1))
        (_herb : er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (_hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ)
        (c u : ℝ) (_hc : 0 ≤ c)
        (_hmass : ∀ x, 1 ≤ c * π.prob x)
        (_hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
        (_hmix : c * u ≤ ε ^ 2 / 4),
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          κ imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb n
        let Y := ch.map (I * ρ * I.conjTranspose)
        let B_loop := RegisteredScanDriverLoopStorage.budgetBits W' ws V j
        let B_emit := RegisteredScanInitialEmit.budget W' ws V j
        let U := hostScaleU imageT preT probT ratioT k b j
        let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
        let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        (primitiveDescriptorBill imageT preT probT ratioT ≤
            primitiveDescriptorBillBound imageT preT probT ratioT ∧
          primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
          U ≤ hostScaleUBound imageT preT probT ratioT k b j ∧
          slots p ≤ U ∧
          descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
            tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) ∧
          descriptorBitBound (GrandDAGScan.copyTable preT) ≤
            tableBlockBitBill (m + R + J) preT.nodes m ∧
          descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
            tableBlockBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) ∧
          Data.descriptorBitBound
            (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
            dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
              (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) ∧
          Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
            dataBitBill (m + R + J) preT.nodes m L_bound ∧
          Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
            dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L_bound ∧
          L ≤ L_bound ∧
          W'.length ≤ G_bound ∧
          B_loop ≤ primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
          B_emit ≤ primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ∧
          B_loop ≤ B_emit) ∧
        (∃ (k₀ : ℕ) (event₀ : Event L) (next₀ : State L),
          FirstEvent W' ws V [.repeat j] k₀ event₀ next₀ ∧
          1 ≤ k₀ ∧
          k₀ ≤ stateBudget W' ws V (initial j) ∧
          event₀ ≠ .silent ∧
          Execution W' ws V k₀ (initial j) next₀ ∧
          stateRepeatFuel next₀ ≤ j ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V event₀ next₀)
            (C_init * k₀ * B_emit ^ 12)
            (C_init * k₀ * B_emit ^ 12)) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs,
          FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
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
          k₀ + totalSteps ≤ j * (G_bound + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (G_bound + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) :=
  g2_positive_height_registered_scan_synthesis

example
    {R_ref : Type*} [Fintype R_ref] [DecidableEq R_ref]
    {n : ℕ} (S₀ : CouplingSource (Fin n)) (π : StationaryLaw S₀)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π))
    (hker : S₀.kernel = (coalescingSource π.prob π.positive π.normalized).kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S₀.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S₀.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedBlockSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (xs : List (Fin n)) (hxs_nodup : xs.Nodup) (hxs_lt : ∀ x ∈ xs, x.val < 2 ^ s) :
    let r := T.registerBits
    let blocks := compiledMultiStateBankSpecs r checked xs
    let w := sharedMultiStateBankWord s r q blocks
    let U := sharedMultiStateBankIdealMatrix s r q blocks
    let S₁ := coalescingSource π.prob π.positive π.normalized
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
          (1 : Matrix R_ref R_ref ℂ)‖ ≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ∧
      (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        (∀ x ∈ xs, o.val ≠ x.val) →
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
      (∀ (x : Fin n), x ∈ xs → ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
        o.val = x.val →
        ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
          ∑ j : Fin (2 ^ r),
            ((emittedProduct (checked x).block.directions
              (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) ∧
      (∀ (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)),
        o₁ ≠ o₂ →
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
        Qatlib.Foundations.PureStateMath.Inner
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
          (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
            (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0)) ∧
    (CompletelyPositive (weightedMap S_ε π_ε) ∧
      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε) ∧
      (∀ (t : ℕ) (x y : Fin n),
        SourcePair.survival S_ε t x y ≤ if x = y then 0 else (1 - ε) ^ t) ∧
      (∀ (t : ℕ) (ρ : Operator n), IsDensityOperator ρ →
        ∀ (c : ℝ), 0 ≤ c → (∀ x : Fin n, 1 ≤ c * π.prob x) →
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
            Real.sqrt (c * (1 - ε) ^ t) ∧
          Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤
            Real.sqrt c * Real.sqrt ((1 - ε) ^ t) ∧
          (∀ δ : ℝ, Real.sqrt (c * (1 - ε) ^ t) ≤ δ →
            Matrix.traceNorm (((weightedLift S_ε π_ε)^[t]) ρ - sourceTarget π_ε) / 2 ≤ δ))) :=
  g2_rational_bank_and_perturbed_mixing_synthesis
    S₀ π hCP₀ hker ε hε0 hε1 C P hC hP k T hT s q hq hs checked hchk xs hxs_nodup hxs_lt

/-! ## 2. Namespace Re-Export Checks -/

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_height_zero_singleton_table_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_height_zero_singleton_table_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_positive_height_registered_scan_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_positive_height_registered_scan_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_rational_bank_and_perturbed_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_rational_bank_and_perturbed_mixing_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_height_zero_singleton_table_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_height_zero_singleton_table_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_positive_height_registered_scan_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_positive_height_registered_scan_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_rational_bank_and_perturbed_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_rational_bank_and_perturbed_mixing_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_height_zero_singleton_table_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_height_zero_singleton_table_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_positive_height_registered_scan_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_positive_height_registered_scan_synthesis := rfl

example :
    @QuantumAlgorithmResearch.CouplingCPCharacterization.g2_rational_bank_and_perturbed_mixing_synthesis =
      @QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanUnifiedG2.g2_rational_bank_and_perturbed_mixing_synthesis := rfl

/-! ## 3. Concrete Finite-Instance Checks Across the Three G2 Regimes -/

/-- Concrete `H = 0` scanner table node count and host bit-bill check on `TableBlock.input`. -/
example :
    let imageT : TableBlock (2 + 0) 2 := TableBlock.input 2
    let preT : TableBlock (2 + 0 + 0) (2 + 1) :=
      (TableBlock.input 2).select (fun _ : Fin 3 => ⟨0, by decide⟩)
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes = 11 ∧
      descriptorBitBound imageT ≤ tableBlockBitBill 2 0 2 ∧
      descriptorBitBound preT ≤ tableBlockBitBill 2 0 3 := by
  refine ⟨?_, descriptorBitBound_le_bitBill _, descriptorBitBound_le_bitBill _⟩
  rw [GrandSingletonTableEndpoint.blockTable_zero_nodes]
  rfl

/-- Concrete `H > 0` parameterized host scale `U` bound check. -/
example :
    let imageT : TableBlock (1 + 1) 1 :=
      (TableBlock.input 2).select (fun _ : Fin 1 => ⟨0, by decide⟩)
    let preT : TableBlock (1 + 1 + 1) (1 + 1) :=
      (TableBlock.input 3).select (fun _ : Fin 2 => ⟨0, by decide⟩)
    let probT : TableBlock 1 (2 * 1) :=
      (TableBlock.input 1).select (fun _ : Fin 2 => ⟨0, by decide⟩)
    let ratioT : TableBlock (2 * 1) (2 * 1) := TableBlock.input 2
    2 ≤ hostScaleU imageT preT probT ratioT 2 2 1 ∧
      primitiveDescriptorBill imageT preT probT ratioT ≤
        hostScaleU imageT preT probT ratioT 2 2 1 ∧
      hostScaleU imageT preT probT ratioT 2 2 1 ≤
        hostScaleUBound imageT preT probT ratioT 2 2 1 ∧
      slots 1 ≤ hostScaleU imageT preT probT ratioT 2 2 1 :=
  ⟨two_le_hostScaleU _ _ _ _ 2 2 1,
    primitiveDescriptorBill_le_hostScaleU _ _ _ _ 2 2 1,
    hostScaleU_le_bound _ _ _ _ 2 2 1,
    slots_le_hostScaleU _ _ _ _ 2 2 1 rfl⟩

/-- Concrete perturbed mixing check on `Fin 3` at `ε = 1 / 4`. -/
example :
    let S_ε := swapSource3Perturbed (1 / 4 : ℝ) (by norm_num) (by norm_num)
    let π_ε := swapLaw3Perturbed (1 / 4 : ℝ) (by norm_num) (by norm_num)
    CompletelyPositive (weightedMap S_ε π_ε) ∧
      phaseLattice S_ε 0 = ⊤ ∧
      (∀ (m : ℕ) (ρ : Operator 3), IsDensityOperator ρ →
        Matrix.traceNorm (((weightedLift S_ε π_ε)^[m]) ρ - sourceTarget π_ε) / 2 ≤
          Real.sqrt (2 * (1 - (1 / 4 : ℝ)) ^ m)) := by
  have h := swapSource3Perturbed_master_synthesis (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hpos := h.2.2 (by norm_num)
  exact ⟨h.1, hpos.1, hpos.2.2.2.2.1⟩

/-! ## 4. Axiom Audit -/

#print axioms g2_height_zero_singleton_table_synthesis
#print axioms g2_positive_height_registered_scan_synthesis
#print axioms g2_rational_bank_and_perturbed_mixing_synthesis

end QuantumAlgorithmResearchTests.CouplingCPUnifiedG2SynthesisRegression
