import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalRegisteredScanEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Tests

open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open Matrix GrandDAGScan FixedAngle GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLookupTableSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPositiveHeightTable
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalEventStep
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanExternalTranscript
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTranscriptCompletion
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace (FirstEvent)
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- Part 1 `#check`s
#check @universalSingletonGateBound
#check @universalSingletonWord
#check @universalSingletonStepProgram
#check @universalSingletonStepChannel
#check @universalSingletonRepeatedWord
#check @universalSingletonRepeatedProgram
#check @universalSingletonRepeatedChannel
#check @universalSingletonWord_length_le
#check @universal_singleton_density_convergence
#check @universal_singleton_one_density_exact

-- Part 2 `#check`s
#check @universalImageNodesBound
#check @universalPreimageNodesBound
#check @universalProbNodesBound
#check @universalRatioNodesBound
#check @universalBlockTableNodesBound
#check @universalNumericMainNodesBound
#check @universalStepMainNodesBound
#check @universalLeafArrayNodesBound
#check @universalCleanupWidthBound
#check @universalWordGateBound
#check @universalDriverBudgetBitsBound
#check @universalInitialEmitBudgetBound
#check @synthImageTable_nodes_le
#check @synthPreimageTable_nodes_le
#check @synthProbTable_nodes_le
#check @synthRatioTable_nodes_le
#check @synth_scannerTableNodeBound_le
#check @synth_slotTableNodeBound_le
#check @synth_leafArrayTableNodeBound_le
#check @synth_cleanupWidth_le
#check @synth_wordGateBound_le
#check @synth_driverBudgetBitsBound_le
#check @synth_initialEmitBudgetBound_le

-- Part 3 `#check`s
#check @universalWord
#check @universalStepProgram
#check @universalStepProgram_wellFormed
#check @universalStepChannel
#check @universalRepeatedWord
#check @universalRepeatedProgram
#check @universalRepeatedChannel
#check @universal_original_system_error
#check @universal_original_density_error
#check @universal_original_density_precision
#check @universal_registered_scan_master_transcript_completion

-- Concrete numerical bound evaluations
example : universalSingletonGateBound 0 = 510 := rfl
example : universalSingletonGateBound 1 = 1505 := rfl
example : universalImageNodesBound 1 1 = 20 := rfl
example : universalPreimageNodesBound 1 1 0 = 32 := rfl
example : universalProbNodesBound 1 1 = 16 := rfl
example : universalRatioNodesBound 1 1 = 32 := rfl
example : universalBlockTableNodesBound 1 1 0 = 60 := rfl
example : universalNumericMainNodesBound 1 1 1 0 = 80 := rfl
example : universalStepMainNodesBound 1 1 1 0 1 2 = 381 := rfl
example : universalLeafArrayNodesBound 1 1 1 0 0 1 2 = 763 := rfl
example : 0 < universalCleanupWidthBound 1 1 1 0 0 1 2 := by decide
example : 0 < universalWordGateBound 1 1 1 0 0 1 2 := by decide

-- Literal signature restatements
example :
    ∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
      (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L),
      (universalSingletonWord G P e).length ≤ universalSingletonGateBound m :=
  @universalSingletonWord_length_le

example :
    ∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1),
      n ≤ 2 ^ m →
      ∀ (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
        (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
        (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c u : ℝ), 0 ≤ c → (∀ x, 1 ≤ c * π.prob x) →
        (∀ x y, SourcePair.survival S t x y ≤ u) →
        let image := synthImageBlock G m 0
        let pre := synthPreimageBlock m 0 0 P.lookup
        let chan := universalSingletonRepeatedChannel G P e t
        let prog := universalSingletonRepeatedProgram G P e t
        let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
          Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
            Real.sqrt (c * u) ∧
          observedWellFormed prog ∧
          ∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates = t * (universalSingletonWord G P e).length ∧
            tr.gates ≤ t * universalSingletonGateBound m ∧
            tr.measurements = 0 :=
  @universal_singleton_density_convergence

example :
    ∀ {n m L : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1),
      n ≤ 2 ^ m →
      ∀ (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
        (π : StationaryLaw S) (bg : Reg L),
      n ≤ 1 → ∀ (t : ℕ) (ρ : Operator n), IsDensityOperator ρ →
        let image := synthImageBlock G m 0
        let pre := synthPreimageBlock m 0 0 P.lookup
        let Y := (universalSingletonRepeatedChannel G P e t).map
          (GrandSingletonWord.embed image pre e bg ρ)
        IsDensityOperator Y ∧
          Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) = 0 :=
  @universal_singleton_one_density_exact

example :
    ∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p k b : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      primitiveCleanupWidthBound
        (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) p k b ≤
        universalCleanupWidthBound m B R J p k b :=
  @synth_cleanupWidth_le

example :
    ∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p k b : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      primitiveWordGateBound
        (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) p k b ≤
        universalWordGateBound m B R J p k b :=
  @synth_wordGateBound_le

example :
    ∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p k b j : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      primitiveDriverBudgetBitsBound
        (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) p k b j ≤
        universalDriverBudgetBitsBound m B R J p k b j :=
  @synth_driverBudgetBitsBound_le

example :
    ∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
      (m B R J p k b j : ℕ)
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      primitiveInitialEmitBudgetBound
        (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) p k b j ≤
        universalInitialEmitBudgetBound m B R J p k b j :=
  @synth_initialEmitBudgetBound_le

example :
    ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
      (D : GrandNumericalFields n κ),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
      (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
      ∀ (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1),
      (∀ r : Fin κ, 0 < (D.probability r).2) →
      (∀ x a : Fin n, 0 < (D.ratio x a).2) →
      ∀ (C ep er : ℝ), 0 ≤ C → 0 ≤ ep → 0 ≤ er →
      (∀ x a : Fin n, π.prob x / π.prob a ≤ C) →
      (∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep) →
      (∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er) →
      ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1 →
      ∀ (b : ℕ) (hb : 0 < b), 2 ≤ b → ∀ (j : ℕ) (X : Operator n),
      let image := synthImageBlock G m R
      let pre := synthPreimageBlock m R J P.lookup
      let prob := synthProbBlock D R B
      let ratio := synthRatioBlock D m B
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W' := universalWord m G P.lookup D k hB hcap b hb
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let prog := universalRepeatedProgram m G P.lookup D k hB hcap b hb j
      let ch := universalRepeatedChannel m G P.lookup D k hB hcap b hb j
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
        tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
        tr.measurements ≤ j * R) ∧
      L ≤ universalCleanupWidthBound m B R J p k b ∧
      W'.length ≤ universalWordGateBound m B R J p k b ∧
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        universalDriverBudgetBitsBound m B R J p k b j ∧
      RegisteredScanInitialEmit.budget W' ws V j ≤
        universalInitialEmitBudgetBound m B R J p k b j :=
  @universal_original_system_error

example :
    ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
      (D : GrandNumericalFields n κ),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
      (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
      ∀ (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1),
      (∀ r : Fin κ, 0 < (D.probability r).2) →
      (∀ x a : Fin n, 0 < (D.ratio x a).2) →
      ∀ (C ep er : ℝ), 0 ≤ C → 0 ≤ ep → 0 ≤ er →
      (∀ x a : Fin n, π.prob x / π.prob a ≤ C) →
      (∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep) →
      (∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er) →
      ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1 →
      ∀ (b : ℕ) (hb : 0 < b), 2 ≤ b → ∀ (j : ℕ)
      (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c u : ℝ), 0 ≤ c → (∀ x, 1 ≤ c * π.prob x) →
      (∀ x y, SourcePair.survival S j x y ≤ u) →
      let image := synthImageBlock G m R
      let pre := synthPreimageBlock m R J P.lookup
      let prob := synthProbBlock D R B
      let ratio := synthRatioBlock D m B
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W' := universalWord m G P.lookup D k hB hcap b hb
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let prog := universalRepeatedProgram m G P.lookup D k hB hcap b hb j
      let ch := universalRepeatedChannel m G P.lookup D k hB hcap b hb j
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
        tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
        tr.measurements ≤ j * R) ∧
      L ≤ universalCleanupWidthBound m B R J p k b ∧
      W'.length ≤ universalWordGateBound m B R J p k b ∧
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        universalDriverBudgetBitsBound m B R J p k b j ∧
      RegisteredScanInitialEmit.budget W' ws V j ≤
        universalInitialEmitBudgetBound m B R J p k b j :=
  @universal_original_density_error

example :
    ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
      (D : GrandNumericalFields n κ),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
      (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
      ∀ (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1),
      (∀ r : Fin κ, 0 < (D.probability r).2) →
      (∀ x a : Fin n, 0 < (D.ratio x a).2) →
      ∀ (C ep er : ℝ), 0 ≤ C → 0 ≤ ep → 0 ≤ er →
      (∀ x a : Fin n, π.prob x / π.prob a ≤ C) →
      (∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep) →
      (∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er) →
      ∀ (b : ℕ) (hb : 0 < b), 2 ≤ b → ∀ (j : ℕ), 1 ≤ j →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ) →
      ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1) →
      er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) →
      1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) →
      ∀ (ρ : Operator n), IsDensityOperator ρ →
      ∀ (c u : ℝ), 0 ≤ c → (∀ x, 1 ≤ c * π.prob x) →
      (∀ x y, SourcePair.survival S j x y ≤ u) →
      c * u ≤ ε ^ 2 / 4 →
      let image := synthImageBlock G m R
      let pre := synthPreimageBlock m R J P.lookup
      let prob := synthProbBlock D R B
      let ratio := synthRatioBlock D m B
      let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
      let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
      let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
      let W' := universalWord m G P.lookup D k hB hcap b hb
      let ws := GrandObserved.seedWires e
      let V := GrandReturned.swapWord e
      let prog := universalRepeatedProgram m G P.lookup D k hB hcap b hb j
      let ch := universalRepeatedChannel m G P.lookup D k hB hcap b hb j
      let I := RegisteredScanObserved.inputFrame g image pre b hb n
      let Y := ch.map (I * ρ * I.conjTranspose)
      IsDensityOperator Y ∧
      Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε ∧
      observedWellFormed prog ∧
      (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
        tr.measurements ≤ j * R) ∧
      L ≤ universalCleanupWidthBound m B R J p k b ∧
      W'.length ≤ universalWordGateBound m B R J p k b ∧
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        universalDriverBudgetBitsBound m B R J p k b j ∧
      RegisteredScanInitialEmit.budget W' ws V j ≤
        universalInitialEmitBudgetBound m B R J p k b j :=
  @universal_original_density_precision

example :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_raw : ℕ),
      0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ),
        n ≤ 2 ^ m → κ ≤ 2 ^ R →
        (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
        (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
        ∀ (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1),
        (∀ r : Fin κ, 0 < (D.probability r).2) →
        (∀ x a : Fin n, 0 < (D.ratio x a).2) →
        ∀ (C ep er : ℝ), 0 ≤ C → 0 ≤ ep → 0 ≤ er →
        (∀ x a : Fin n, π.prob x / π.prob a ≤ C) →
        (∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep) →
        (∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er) →
        ∀ (b : ℕ) (hb : 0 < b), 2 ≤ b → ∀ (j : ℕ), 1 ≤ j →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ) →
        ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1) →
        er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) →
        1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2) →
        ∀ (ρ : Operator n), IsDensityOperator ρ →
        ∀ (c u : ℝ), 0 ≤ c → (∀ x, 1 ≤ c * π.prob x) →
        (∀ x y, SourcePair.survival S j x y ≤ u) →
        c * u ≤ ε ^ 2 / 4 →
        let image := synthImageBlock G m R
        let pre := synthPreimageBlock m R J P.lookup
        let prob := synthProbBlock D R B
        let ratio := synthRatioBlock D m B
        let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
        let W' := universalWord m G P.lookup D k hB hcap b hb
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := universalRepeatedProgram m G P.lookup D k hB hcap b hb j
        let ch := universalRepeatedChannel m G P.lookup D k hB hcap b hb j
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
            tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          L ≤ universalCleanupWidthBound m B R J p k b ∧
          W'.length ≤ universalWordGateBound m B R J p k b ∧
          B_loop ≤ universalDriverBudgetBitsBound m B R J p k b j ∧
          B_emit ≤ universalInitialEmitBudgetBound m B R J p k b j) ∧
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
          k₀ + totalSteps ≤
            j * (universalWordGateBound m B R J p k b + 3 * m + 4 * R + 4) + 2 ∧
          ∃ executedRepeats : ℕ,
            executedRepeats + stateRepeatFuel stFinal = j ∧
            (evFinal = .finish →
              executedRepeats = j ∧
              stFinal = .finished ∧
              eventStateDenote W' ws V evFinal stFinal = .halt false ∧
              DenoteUnfolds prog fbs (.halt false))) ∧
        (IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) :=
  universal_registered_scan_master_transcript_completion

-- Axiom audits
#print axioms universalSingletonWord_length_le
#print axioms universal_singleton_density_convergence
#print axioms universal_singleton_one_density_exact
#print axioms synth_cleanupWidth_le
#print axioms synth_wordGateBound_le
#print axioms synth_driverBudgetBitsBound_le
#print axioms synth_initialEmitBudgetBound_le
#print axioms universal_original_system_error
#print axioms universal_original_density_error
#print axioms universal_original_density_precision
#print axioms universal_registered_scan_master_transcript_completion

end QuantumAlgorithmResearch.CouplingCPCharacterization.Tests
