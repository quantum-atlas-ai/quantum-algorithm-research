import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPositiveHeightTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTranscriptCompletion
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Universal `ofBlock`-Free Registered-Scan & Singleton Table Synthesis Endpoints

This module connects the universal Shannon-expansion `TableBlock` compiler
(`GrandDAGLookupTableSynthesis`) to the height-zero (`H = 0`) singleton table endpoint
(`GrandSingletonTableEndpoint`), the positive-height (`R + J = p + 1`) table-lowered
density convergence endpoints (`GrandDAGPositiveHeightTableEndpoint`), and the multi-event
`tm0` external transcript completion theorem (`RegisteredScanTranscriptCompletion`).

For **any** coupling source `S : CouplingSource (Fin n)`, grand representation
`G : GrandRepresentation S κ`, weighted slot presentation `P : WeightedGrandSlots G (2 ^ J)`,
and numerical fields `D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and
numerator/denominator entries `< 2 ^ B`, the four synthesized tables
`(synthImageTable G m R, synthPreimageTable m R J P.lookup, synthProbTable D R B, synthRatioTable D m B)`
are constructed without `TableBlock.ofBlock` or `GrandBooleanFiniteData.Data.reify` and
automatically discharge all `General.Matches`, `GrandDAGScan.MatchesLookup`, and
`GrandDAGCounts.fields = D` hypotheses:

1. **Part 1 — Universal `H = 0` (`R = 0, J = 0, κ = 1`) Singleton Table Synthesis & Convergence**:
   - `universalSingletonGateBound m`, `universalSingletonWord`, `universalSingletonStepProgram`,
     `universalSingletonStepChannel`, `universalSingletonRepeatedWord`,
     `universalSingletonRepeatedProgram`, `universalSingletonRepeatedChannel`.
   - `universalSingletonWord_length_le`: proves `(universalSingletonWord G P e).length ≤ universalSingletonGateBound m`.
   - `universal_singleton_density_convergence` and `universal_singleton_one_density_exact`:
     zero external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses.
2. **Part 2 — Dimension-Only Resource Bounds for Universally Synthesized `H > 0` Tables**:
   - `universalImageNodesBound`, `universalPreimageNodesBound`, `universalProbNodesBound`,
     `universalRatioNodesBound`, `universalBlockTableNodesBound`,
     `universalNumericMainNodesBound`, `universalStepMainNodesBound`,
     `universalLeafArrayNodesBound`, `universalCleanupWidthBound`, `universalWordGateBound`,
     `universalDriverBudgetBitsBound`, and `universalInitialEmitBudgetBound`.
   - `synth_cleanupWidth_le`, `synth_wordGateBound_le`, `synth_driverBudgetBitsBound_le`,
     and `synth_initialEmitBudgetBound_le`.
3. **Part 3 — Universal `H > 0` Registered-Scan Endpoints (Zero External Table or `Matches` Hypotheses)**:
   - `universalWord`, `universalStepProgram`, `universalStepChannel`,
     `universalRepeatedWord`, `universalRepeatedProgram`, `universalRepeatedChannel`.
   - `universal_original_system_error`, `universal_original_density_error`,
     `universal_original_density_precision`, and
     `universal_registered_scan_master_transcript_completion`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
set_option autoImplicit false
set_option maxHeartbeats 800000

open Matrix GrandDAGScan FixedAngle GrandObserved
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanCleanupLayout RegisteredScanController
open RegisteredScanFiniteSourcePlan RegisteredScanPrimitiveTableBudget
open GrandDAGLookupTableSynthesis GrandSingletonTableEndpoint
open RegisteredScan RegisteredScanPositiveHeightTable
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanTranscriptCompletion
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Universal `H = 0` (`R = 0, J = 0, κ = 1`) Singleton Table Synthesis & Convergence -/

/-- Closed-form dimension-only single-step gate bound for the universally synthesized
`H = 0` (`R = 0, J = 0, κ = 1`) singleton source word on `m` state bits:
since `(synthImageTable G m 0).nodes ≤ 2 ^ m * (3 * m + 2)` and
`(synthPreimageTable m 0 0 P.lookup).nodes ≤ 2 ^ m * (3 * m + 5)`,
`imageT.nodes + 2 * preT.nodes ≤ 2 ^ m * (9 * m + 12)`. -/
def universalSingletonGateBound (m : ℕ) : ℕ :=
  30 * (2 ^ m * (9 * m + 12) + 3 * m + 5) + 5 * m

/-- Universally synthesized `ofBlock`-free `H = 0` singleton gate word for any
`G : GrandRepresentation S 1` and `P : WeightedGrandSlots G 1`. -/
def universalSingletonWord {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L) :
    List FiniteGateCode :=
  GrandSingletonTableEndpoint.wordFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)

/-- Universally synthesized `H = 0` single-step observed program for `(G, P)`. -/
noncomputable def universalSingletonStepProgram {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L) :
    ObservedCircuit (Reg L) :=
  GrandSingletonTableEndpoint.stepProgramFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)

/-- Universally synthesized `H = 0` single-step CPTP quantum channel for `(G, P)`. -/
noncomputable def universalSingletonStepChannel {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L) :
    QuantumChannel (2 ^ L) (2 ^ L) :=
  GrandSingletonTableEndpoint.stepChannelFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)

/-- Universally synthesized `t`-step concatenated `H = 0` singleton gate word for `(G, P)`. -/
def universalSingletonRepeatedWord {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (t : ℕ) : List FiniteGateCode :=
  GrandSingletonTableEndpoint.repeatedWordFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup) t

/-- Universally synthesized `t`-step `H = 0` singleton observed program for `(G, P)`. -/
noncomputable def universalSingletonRepeatedProgram {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (t : ℕ) : ObservedCircuit (Reg L) :=
  GrandSingletonTableEndpoint.repeatedProgramFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup) t

/-- Universally synthesized `t`-step `H = 0` singleton CPTP quantum channel for `(G, P)`. -/
noncomputable def universalSingletonRepeatedChannel {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (t : ℕ) : QuantumChannel (2 ^ L) (2 ^ L) :=
  GrandSingletonTableEndpoint.repeatedChannelFromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup) t

/-- The universally synthesized `H = 0` singleton word has length at most
`universalSingletonGateBound m`. -/
theorem universalSingletonWord_length_le {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L) :
    (universalSingletonWord G P e).length ≤ universalSingletonGateBound m := by
  have hw := (GrandSingletonTableEndpoint.wordFromTables_resources
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)).2.2.2.2
  have himg : (synthImageTable G m 0).nodes ≤ 2 ^ m * (3 * m + 2) :=
    synthTable_nodes_le (m + 0) m (imageSpec G m 0)
  have hpre : (synthPreimageTable m 0 0 P.lookup).nodes ≤ 2 ^ m * (3 * m + 5) := by
    have h := synthTable_nodes_le (m + 0 + 0) (m + 1) (preimageSpec m 0 0 P.lookup)
    have heq : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
    rw [heq] at h
    exact h
  have hsum :
      (synthImageTable G m 0).nodes + 2 * (synthPreimageTable m 0 0 P.lookup).nodes ≤
        2 ^ m * (9 * m + 12) := by
    calc (synthImageTable G m 0).nodes + 2 * (synthPreimageTable m 0 0 P.lookup).nodes
        ≤ 2 ^ m * (3 * m + 2) + 2 * (2 ^ m * (3 * m + 5)) :=
          Nat.add_le_add himg (Nat.mul_le_mul_left 2 hpre)
      _ = 2 ^ m * (9 * m + 12) := by ring
  dsimp only [universalSingletonWord, universalSingletonGateBound]
  omega

/-- Universal `H = 0` (`R = 0, J = 0, κ = 1`) singleton density convergence theorem:
for **any** `G : GrandRepresentation S 1` and `P : WeightedGrandSlots G 1` with `n ≤ 2 ^ m`,
executing `universalSingletonRepeatedProgram G P e t` prepares a density operator within
half trace distance `√(c * u)` of `sourceTarget π` with `0` queries, `0` measurements,
and at most `t * universalSingletonGateBound m` gates, with **zero** external `TableBlock`
or `MatchesLookup` hypotheses. -/
theorem universal_singleton_density_convergence {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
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
        tr.measurements = 0 := by
  dsimp only
  have hMatch : GrandDAGScan.MatchesLookup G P.lookup
      (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup) :=
    matchesLookup_synth (m := m) (R := 0) (J := 0) G P.lookup hN (Nat.le_refl 1)
  have hconv := GrandSingletonTableEndpoint.singleton_density_convergence_fromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)
    G P hMatch π bg t ρ hρ c u hc hmass hsurv
  dsimp only at hconv
  refine ⟨hconv.1, hconv.2.1, hconv.2.2.1, ?_⟩
  intro ψ tr htr
  obtain ⟨hq, hg_eq, _, hm⟩ := hconv.2.2.2 ψ tr htr
  have hlen := universalSingletonWord_length_le G P e
  refine ⟨hq, hg_eq, ?_, hm⟩
  rw [hg_eq]
  exact Nat.mul_le_mul_left t hlen

/-- When `n ≤ 1`, the universally synthesized `H = 0` singleton program prepares the exact
encoded qsample target in `t` steps with zero external table or `MatchesLookup` hypotheses. -/
theorem universal_singleton_one_density_exact {n m L : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hN : n ≤ 2 ^ m)
    (e : GrandDAGWord.Wires m 0 0 (synthPreimageBlock m 0 0 P.lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup)).nodes ↪ Fin L)
    (π : StationaryLaw S) (bg : Reg L)
    (hn : n ≤ 1) (t : ℕ) (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let image := synthImageBlock G m 0
    let pre := synthPreimageBlock m 0 0 P.lookup
    let Y := (universalSingletonRepeatedChannel G P e t).map
      (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) = 0 := by
  dsimp only
  have hMatch : GrandDAGScan.MatchesLookup G P.lookup
      (synthImageBlock G m 0) (synthPreimageBlock m 0 0 P.lookup) :=
    matchesLookup_synth (m := m) (R := 0) (J := 0) G P.lookup hN (Nat.le_refl 1)
  exact GrandSingletonTableEndpoint.singleton_one_density_exact_fromTables
    (synthImageTable G m 0) (synthImageBlock G m 0)
    (synthPreimageTable m 0 0 P.lookup) (synthPreimageBlock m 0 0 P.lookup)
    e (matches_synthImageTable G m 0) (matches_synthPreimageTable m 0 0 P.lookup)
    G P hMatch π bg hn t ρ hρ

/-! ## Part 2: Dimension-Only Resource Bounds for Universally Synthesized `H > 0` Tables -/

/-- Dimension-only upper bound on `(synthImageTable G m R).nodes`. -/
def universalImageNodesBound (m R : ℕ) : ℕ :=
  2 ^ (m + R) * (3 * m + 2)

/-- Dimension-only upper bound on `(synthPreimageTable m R J lookup).nodes`. -/
def universalPreimageNodesBound (m R J : ℕ) : ℕ :=
  2 ^ (m + R + J) * (3 * m + 5)

/-- Dimension-only upper bound on `(synthProbTable D R B).nodes`. -/
def universalProbNodesBound (R B : ℕ) : ℕ :=
  2 ^ R * (6 * B + 2)

/-- Dimension-only upper bound on `(synthRatioTable D m B).nodes`. -/
def universalRatioNodesBound (m B : ℕ) : ℕ :=
  2 ^ (2 * m) * (6 * B + 2)

/-- Dimension-only upper bound on `scannerTableNodeBound (synthImageTable G m R) (synthPreimageTable m R J lookup)`. -/
def universalBlockTableNodesBound (m R J : ℕ) : ℕ :=
  universalImageNodesBound m R + 1 +
    2 ^ J * (universalPreimageNodesBound m R J + 3 * m + 4 + 3 * J)

/-- Dimension-only upper bound on `(synthProbTable D R B).nodes + (synthPreimageTable m R J lookup).nodes + (synthRatioTable D m B).nodes`. -/
def universalNumericMainNodesBound (m B R J : ℕ) : ℕ :=
  universalProbNodesBound R B + universalPreimageNodesBound m R J + universalRatioNodesBound m B

/-- Dimension-only upper bound on `slotTableNodeBound (synthPreimageTable m R J lookup) (synthProbTable D R B) (synthRatioTable D m B) k`. -/
def universalStepMainNodesBound (m B R J k _b : ℕ) : ℕ :=
  universalNumericMainNodesBound m B R J +
    22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * m + 15

/-- Dimension-only upper bound on `leafArrayTableNodeBound (synthPreimageTable m R J lookup) (synthProbTable D R B) (synthRatioTable D m B) p k`. -/
def universalLeafArrayNodesBound (m B R J p k b : ℕ) : ℕ :=
  1 + slots p * universalStepMainNodesBound m B R J k b

/-- Dimension-only upper bound on `primitiveCleanupWidthBound` for universally synthesized tables. -/
def universalCleanupWidthBound (m B R J p k b : ℕ) : ℕ :=
  let w := massWidth (k + 1) p
  (2 * w + (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 16 * b + 19) +
    (bankWidth (k + 1) p + RegisteredScanChooser.nodeCount (k + 1) p) +
    (m + universalLeafArrayNodesBound m B R J p k b) +
    (m + (universalPreimageNodesBound m R J + universalBlockTableNodesBound m R J))

/-- Dimension-only upper bound on `primitiveWordGateBound` for universally synthesized tables. -/
def universalWordGateBound (m B R J p k b : ℕ) : ℕ :=
  2 * (30 * universalLeafArrayNodesBound m B R J p k b +
      slots p * (k + 1)) +
    (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
    (30 * (universalPreimageNodesBound m R J + universalBlockTableNodesBound m R J) + 2 * m + J)

/-- Dimension-only upper bound on `primitiveDriverBudgetBitsBound` for universally synthesized tables. -/
def universalDriverBudgetBitsBound (m B R J p k b j : ℕ) : ℕ :=
  let L_bound := universalCleanupWidthBound m B R J p k b
  let G_bound := universalWordGateBound m B R J p k b
  (G_bound + 3 * m) * (7 + 2 * (natBits L_bound).length) +
    R * (1 + (natBits L_bound).length) +
    (natBits L_bound).length + (natBits j).length + 16

/-- Dimension-only upper bound on `primitiveInitialEmitBudgetBound` for universally synthesized tables. -/
def universalInitialEmitBudgetBound (m B R J p k b j : ℕ) : ℕ :=
  let G_bound := universalWordGateBound m B R J p k b
  3 * universalDriverBudgetBitsBound m B R J p k b j +
    45 * (G_bound + 3 * m) + 28 * R + 110

theorem synthImageTable_nodes_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (m R : ℕ) :
    (synthImageTable G m R).nodes ≤ universalImageNodesBound m R :=
  synthTable_nodes_le (m + R) m (imageSpec G m R)

theorem synthPreimageTable_nodes_le {n κ : ℕ} (m R J : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    (synthPreimageTable m R J lookup).nodes ≤ universalPreimageNodesBound m R J := by
  have h := synthTable_nodes_le (m + R + J) (m + 1) (preimageSpec m R J lookup)
  have heq : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
  rw [heq] at h
  exact h

theorem synthProbTable_nodes_le {n κ : ℕ} (D : GrandNumericalFields n κ) (R B : ℕ) :
    (synthProbTable D R B).nodes ≤ universalProbNodesBound R B := by
  have h := synthTable_nodes_le R (2 * B) (probSpec D R B)
  have heq : 3 * (2 * B) + 2 = 6 * B + 2 := by omega
  rw [heq] at h
  exact h

theorem synthRatioTable_nodes_le {n κ : ℕ} (D : GrandNumericalFields n κ) (m B : ℕ) :
    (synthRatioTable D m B).nodes ≤ universalRatioNodesBound m B := by
  have h := synthTable_nodes_le (2 * m) (2 * B) (ratioSpec D m B)
  have heq : 3 * (2 * B) + 2 = 6 * B + 2 := by omega
  rw [heq] at h
  exact h

theorem synth_scannerTableNodeBound_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m R J : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)) :
    scannerTableNodeBound (synthImageTable G m R) (synthPreimageTable m R J lookup) ≤
      universalBlockTableNodesBound m R J := by
  have himg := synthImageTable_nodes_le G m R
  have hpre := synthPreimageTable_nodes_le m R J lookup
  dsimp only [scannerTableNodeBound, universalBlockTableNodesBound]
  have hmul :
      2 ^ J * ((synthPreimageTable m R J lookup).nodes + 3 * m + 4 + 3 * J) ≤
        2 ^ J * (universalPreimageNodesBound m R J + 3 * m + 4 + 3 * J) :=
    Nat.mul_le_mul_left (2 ^ J) (by omega)
  omega

theorem synth_slotTableNodeBound_le {n κ : ℕ}
    (m B R J k b : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    slotTableNodeBound
      (synthPreimageTable m R J lookup) (synthProbTable D R B) (synthRatioTable D m B) k ≤
      universalStepMainNodesBound m B R J k b := by
  have hpre := synthPreimageTable_nodes_le m R J lookup
  have hprob := synthProbTable_nodes_le D R B
  have hratio := synthRatioTable_nodes_le D m B
  dsimp only [slotTableNodeBound, universalStepMainNodesBound, universalNumericMainNodesBound]
  omega

theorem synth_leafArrayTableNodeBound_le {n κ : ℕ}
    (m B R J p k b : ℕ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    leafArrayTableNodeBound
      (synthPreimageTable m R J lookup) (synthProbTable D R B) (synthRatioTable D m B) p k ≤
      universalLeafArrayNodesBound m B R J p k b := by
  have hslot := synth_slotTableNodeBound_le m B R J k b lookup D
  dsimp only [leafArrayTableNodeBound, universalLeafArrayNodesBound]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (slots p) hslot) 1

/-- `primitiveCleanupWidthBound` on universally synthesized tables is bounded above by the
dimension-only quantity `universalCleanupWidthBound m B R J p k b`. -/
theorem synth_cleanupWidth_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p k b : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveCleanupWidthBound
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b ≤
      universalCleanupWidthBound m B R J p k b := by
  have hpre := synthPreimageTable_nodes_le m R J lookup
  have hscan := synth_scannerTableNodeBound_le m R J G lookup
  have hleaf := synth_leafArrayTableNodeBound_le m B R J p k b lookup D
  dsimp only [primitiveCleanupWidthBound, universalCleanupWidthBound]
  omega

/-- `primitiveWordGateBound` on universally synthesized tables is bounded above by the
dimension-only quantity `universalWordGateBound m B R J p k b`. -/
theorem synth_wordGateBound_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p k b : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveWordGateBound
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b ≤
      universalWordGateBound m B R J p k b := by
  have hpre := synthPreimageTable_nodes_le m R J lookup
  have hscan := synth_scannerTableNodeBound_le m R J G lookup
  have hleaf := synth_leafArrayTableNodeBound_le m B R J p k b lookup D
  dsimp only [primitiveWordGateBound, universalWordGateBound]
  omega

/-- `primitiveDriverBudgetBitsBound` on universally synthesized tables is bounded above by
`universalDriverBudgetBitsBound m B R J p k b j`. -/
theorem synth_driverBudgetBitsBound_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p k b j : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveDriverBudgetBitsBound
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b j ≤
      universalDriverBudgetBitsBound m B R J p k b j := by
  have hL := synth_cleanupWidth_le m B R J p k b G lookup D
  have hG := synth_wordGateBound_le m B R J p k b G lookup D
  have hL_bits := RegisteredScanDriverLoopStorage.field_mono hL
  dsimp only [primitiveDriverBudgetBitsBound, universalDriverBudgetBitsBound]
  have hmul1 :
      (primitiveWordGateBound (synthImageTable G m R) (synthPreimageTable m R J lookup)
        (synthProbTable D R B) (synthRatioTable D m B) p k b + 3 * m) *
        (7 + 2 * (natBits (primitiveCleanupWidthBound (synthImageTable G m R)
          (synthPreimageTable m R J lookup) (synthProbTable D R B)
          (synthRatioTable D m B) p k b)).length) ≤
        (universalWordGateBound m B R J p k b + 3 * m) *
          (7 + 2 * (natBits (universalCleanupWidthBound m B R J p k b)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      R * (1 + (natBits (primitiveCleanupWidthBound (synthImageTable G m R)
        (synthPreimageTable m R J lookup) (synthProbTable D R B)
        (synthRatioTable D m B) p k b)).length) ≤
        R * (1 + (natBits (universalCleanupWidthBound m B R J p k b)).length) :=
    Nat.mul_le_mul_left R (by omega)
  omega

/-- `primitiveInitialEmitBudgetBound` on universally synthesized tables is bounded above by
`universalInitialEmitBudgetBound m B R J p k b j`. -/
theorem synth_initialEmitBudgetBound_le {n κ : ℕ} {S : CouplingSource (Fin n)}
    (m B R J p k b j : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ) :
    primitiveInitialEmitBudgetBound
      (synthImageTable G m R) (synthPreimageTable m R J lookup)
      (synthProbTable D R B) (synthRatioTable D m B) p k b j ≤
      universalInitialEmitBudgetBound m B R J p k b j := by
  have hG := synth_wordGateBound_le m B R J p k b G lookup D
  have hD := synth_driverBudgetBitsBound_le m B R J p k b j G lookup D
  dsimp only [primitiveInitialEmitBudgetBound, universalInitialEmitBudgetBound]
  omega

/-! ## Part 3: Universal `H > 0` Registered-Scan Endpoints (Zero External Table Hypotheses) -/

/-- Universally synthesized `ofBlock`-free positive-height (`R + J = p + 1`) partial-cleanup
gate word for `(G, lookup, D)`. -/
def universalWord {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    List FiniteGateCode :=
  partialCleanupWordFromTables κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)

/-- Universally synthesized single-step positive-height observed program for `(G, lookup, D)`. -/
noncomputable def universalStepProgram {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    ObservedCircuit (Reg (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ
        (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
        k hB hcap)
      b hb (synthPreimageBlock m R J lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes)) :=
  observedProgramFromTables κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)

theorem universalStepProgram_wellFormed {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    observedWellFormed (universalStepProgram m G lookup D k hB hcap b hb) := by
  dsimp only [universalStepProgram]
  rw [observedProgramFromTables_eq]
  exact (RegisteredScanObserved.program_resources
    (RegisteredScanSourceBank.leafArray κ
      (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
      k hB hcap)
    (synthImageBlock G m R) (synthPreimageBlock m R J lookup) b hb hcap).1

/-- Universally synthesized single-step positive-height CPTP quantum channel for `(G, lookup, D)`. -/
noncomputable def universalStepChannel {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    QuantumChannel
      (2 ^ (RegisteredScanCleanupLayout.Width
        (RegisteredScanSourceBank.leafArray κ
          (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
          k hB hcap)
        b hb (synthPreimageBlock m R J lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (2 ^ (RegisteredScanCleanupLayout.Width
        (RegisteredScanSourceBank.leafArray κ
          (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
          k hB hcap)
        b hb (synthPreimageBlock m R J lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes)) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv _)
      (universalStepProgram m G lookup D k hB hcap b hb))
    (relabelObserved_wellFormed _ _
      (universalStepProgram_wellFormed m G lookup D k hB hcap b hb))

/-- The `j`-times concatenated gate word `(universalWord ++ swapWord)` across `j` steps. -/
def universalRepeatedWord {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    List FiniteGateCode :=
  let g := RegisteredScanSourceBank.leafArray κ
    (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
    k hB hcap
  let e := RegisteredScanCleanupLayout.wires g b hb hcap
    (synthPreimageBlock m R J lookup).nodes
    (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes
  (List.replicate j
    (universalWord m G lookup D k hB hcap b hb ++ GrandReturned.swapWord e)).flatten

/-- Universally synthesized `j`-step positive-height observed program for `(G, lookup, D)`. -/
noncomputable def universalRepeatedProgram {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    ObservedCircuit (Reg (RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ
        (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
        k hB hcap)
      b hb (synthPreimageBlock m R J lookup).nodes
      (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes)) :=
  repeatedProgramFromTables κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B) j

/-- Universally synthesized `j`-step positive-height CPTP quantum channel for `(G, lookup, D)`. -/
noncomputable def universalRepeatedChannel {n κ B R J p : ℕ} {S : CouplingSource (Fin n)} (m : ℕ)
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    QuantumChannel
      (2 ^ (RegisteredScanCleanupLayout.Width
        (RegisteredScanSourceBank.leafArray κ
          (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
          k hB hcap)
        b hb (synthPreimageBlock m R J lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes))
      (2 ^ (RegisteredScanCleanupLayout.Width
        (RegisteredScanSourceBank.leafArray κ
          (synthPreimageBlock m R J lookup) (synthProbBlock D R B) (synthRatioBlock D m B)
          k hB hcap)
        b hb (synthPreimageBlock m R J lookup).nodes
        (GrandDAGScan.block (synthImageBlock G m R) (synthPreimageBlock m R J lookup)).nodes)) :=
  repeatedChannelFromTables κ
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J lookup) (synthPreimageBlock m R J lookup)
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap b hb
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B) j

/-- Universal positive-height (`R + J = p + 1`) system-channel error bound:
for **any** `G : GrandRepresentation S κ`, `P : WeightedGrandSlots G (2 ^ J)`, and
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `D` entries `< 2 ^ B`,
`universalRepeatedChannel m G P.lookup D k hB hcap b hb j` and
`universalRepeatedProgram m G P.lookup D k hB hcap b hb j` satisfy the `j`-step system-channel
trace-norm error bound and closed-form dimension-only resource bounds (`universalCleanupWidthBound`,
`universalWordGateBound`, `universalDriverBudgetBitsBound`, `universalInitialEmitBudgetBound`),
with **zero** external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem universal_original_system_error {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (D : GrandNumericalFields n κ)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hp : ∀ r : Fin κ, 0 < (D.probability r).2)
    (hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
    (hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (X : Operator n) :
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
      universalInitialEmitBudgetBound m B R J p k b j := by
  dsimp only
  have hMatch := matchesLookup_synth G P.lookup hN hR
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
  have hp' : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r - G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a - π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hsys := original_system_error_fromTables G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup)
    hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J P.lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)
    hp' hd' C ep er hC0 hep her hC hpe' hre' hsmall b hb hb2 j X
  dsimp only at hsys
  obtain ⟨herr, hwf, htraces, hL, hW, hBloop, hBemit⟩ := hsys
  have hL_univ := synth_cleanupWidth_le m B R J p k b G P.lookup D
  have hG_univ := synth_wordGateBound_le m B R J p k b G P.lookup D
  have hD_univ := synth_driverBudgetBitsBound_le m B R J p k b j G P.lookup D
  have hI_univ := synth_initialEmitBudgetBound_le m B R J p k b j G P.lookup D
  refine ⟨herr, hwf, ?_, hL.trans hL_univ, hW.trans hG_univ,
    hBloop.trans hD_univ, hBemit.trans hI_univ⟩
  intro ψ tr htr
  obtain ⟨hq, hg, hm⟩ := htraces ψ tr htr
  exact ⟨hq, hg.trans (Nat.mul_le_mul_left j (by omega)), hm⟩

/-- Universal positive-height (`R + J = p + 1`) target qsample density trace-distance error bound:
for **any** `G : GrandRepresentation S κ`, `P : WeightedGrandSlots G (2 ^ J)`, and
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `D` entries `< 2 ^ B`,
`universalRepeatedChannel` and `universalRepeatedProgram` satisfy the target density
convergence bound and closed-form dimension-only resource bounds with **zero** external
`TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem universal_original_density_error {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (D : GrandNumericalFields n κ)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hp : ∀ r : Fin κ, 0 < (D.probability r).2)
    (hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
    (hsmall : ((κ * 2 ^ J : ℕ) : ℝ) * (C * ep + er + ep * er + 1 / ((2 ^ k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S j x y ≤ u) :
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
      universalInitialEmitBudgetBound m B R J p k b j := by
  dsimp only
  have hMatch := matchesLookup_synth G P.lookup hN hR
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
  have hp' : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r - G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a - π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hdens := original_density_error_fromTables G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup)
    hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J P.lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)
    hp' hd' C ep er hC0 hep her hC hpe' hre' hsmall b hb hb2 j ρ hρ c u hc hmass hsurv
  dsimp only at hdens
  obtain ⟨hY_dens, hY_err, hwf, htraces, hL, hW, hBloop, hBemit⟩ := hdens
  have hL_univ := synth_cleanupWidth_le m B R J p k b G P.lookup D
  have hG_univ := synth_wordGateBound_le m B R J p k b G P.lookup D
  have hD_univ := synth_driverBudgetBitsBound_le m B R J p k b j G P.lookup D
  have hI_univ := synth_initialEmitBudgetBound_le m B R J p k b j G P.lookup D
  refine ⟨hY_dens, hY_err, hwf, ?_, hL.trans hL_univ, hW.trans hG_univ,
    hBloop.trans hD_univ, hBemit.trans hI_univ⟩
  intro ψ tr htr
  obtain ⟨hq, hg, hm⟩ := htraces ψ tr htr
  exact ⟨hq, hg.trans (Nat.mul_le_mul_left j (by omega)), hm⟩

/-- Universal positive-height (`R + J = p + 1`) `ε`-precision qsample density convergence:
for **any** `G : GrandRepresentation S κ`, `P : WeightedGrandSlots G (2 ^ J)`, and
`D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`, `κ ≤ 2 ^ R`, and `D` entries `< 2 ^ B`,
`universalRepeatedChannel` and `universalRepeatedProgram` prepare a density operator within
half trace distance `≤ ε` of `sourceTarget π` with closed-form dimension-only resource bounds
and **zero** external `TableBlock`, `General.Matches`, or `MatchesLookup` hypotheses. -/
theorem universal_original_density_precision {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (D : GrandNumericalFields n κ)
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
    (hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hp : ∀ r : Fin κ, 0 < (D.probability r).2)
    (hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
    (hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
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
      universalInitialEmitBudgetBound m B R J p k b j := by
  dsimp only
  have hMatch := matchesLookup_synth G P.lookup hN hR
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
  have hp' : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r - G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a - π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hprec := original_density_precision_fromTables G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup)
    hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J P.lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)
    hp' hd' C ep er hC0 hep her hC hpe' hre' b hb hb2 j hj ε hε hε1
    hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only at hprec
  obtain ⟨hY_dens, hY_err, hwf, htraces, hL, hW, hBloop, hBemit⟩ := hprec
  have hL_univ := synth_cleanupWidth_le m B R J p k b G P.lookup D
  have hG_univ := synth_wordGateBound_le m B R J p k b G P.lookup D
  have hD_univ := synth_driverBudgetBitsBound_le m B R J p k b j G P.lookup D
  have hI_univ := synth_initialEmitBudgetBound_le m B R J p k b j G P.lookup D
  refine ⟨hY_dens, hY_err, hwf, ?_, hL.trans hL_univ, hW.trans hG_univ,
    hBloop.trans hD_univ, hBemit.trans hI_univ⟩
  intro ψ tr htr
  obtain ⟨hq, hg, hm⟩ := htraces ψ tr htr
  exact ⟨hq, hg.trans (Nat.mul_le_mul_left j (by omega)), hm⟩

/-- Master universal `ofBlock`-free registered-scan transcript completion and `ε`-convergence
theorem: there exist three fixed universal `TM0.Machine`s `(ML, MG, MM)` and a positive
constant `C_raw` such that for **any** `G : GrandRepresentation S κ`, `π : StationaryLaw S`,
`P : WeightedGrandSlots G (2 ^ J)`, and `D : GrandNumericalFields n κ` with `n ≤ 2 ^ m`,
`κ ≤ 2 ^ R`, and `D` entries `< 2 ^ B`, the universally synthesized `ofBlock`-free tables
simultaneously satisfy:
1. Exact compilation identities (`W' = RegisteredScanPartialCleanup.word ...`,
   `prog = RegisteredScanReturned.repeatedProgram ...`,
   `ch.map = (RegisteredScanReturned.repeatedChannel ...).map`,
   `stateDenote W' ws V (initial j) = prog`),
2. Closed-form dimension-only bounds on physical wire width `L ≤ universalCleanupWidthBound m B R J p k b`,
   single-step gate count `W'.length ≤ universalWordGateBound m B R J p k b`, `j`-step quantum
   trace resources, driver-loop bit budget `B_loop ≤ universalDriverBudgetBitsBound m B R J p k b j`,
   and initial-emitter bit budget `B_emit ≤ universalInitialEmitBudgetBound m B R J p k b j`,
3. Multi-event operational unfolding `DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)`
   (and `DenoteUnfolds prog fbs (.halt false)` when `evFinal = .finish`),
4. Uniform raw TM0 realizability (`Runs ML ...` and `ExternalTranscriptRuns MG MM C_raw ...`),
   cumulative micro-step bound `k₀ + totalSteps ≤ j * (universalWordGateBound m B R J p k b + 3 * m + 4 * R + 4) + 2`,
   and exact repeat-fuel conservation `executedRepeats + stateRepeatFuel stFinal = j`,
5. End-to-end `ε` trace-distance convergence `Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε`
   on every encoded density matrix `ρ`, with **zero** external `TableBlock`, `General.Matches`,
   or `MatchesLookup` hypotheses. -/
theorem universal_registered_scan_master_transcript_completion :
    ∃ (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_raw : ℕ),
      0 < C_raw ∧
      ∀ {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
        (D : GrandNumericalFields n κ)
        (_hN : n ≤ 2 ^ m) (_hR : κ ≤ 2 ^ R)
        (_hprob_lt : ∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B)
        (_hratio_lt : ∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (_hp : ∀ r : Fin κ, 0 < (D.probability r).2)
        (_hd : ∀ x a : Fin n, 0 < (D.ratio x a).2)
        (C ep er : ℝ) (_hC0 : 0 ≤ C) (_hep : 0 ≤ ep) (_her : 0 ≤ er)
        (_hC : ∀ x a : Fin n, π.prob x / π.prob a ≤ C)
        (_hpe : ∀ r : Fin κ, |D.probabilityValue r - G.probability r| ≤ ep)
        (_hre : ∀ x a : Fin n, |D.ratioValue x a - π.prob x / π.prob a| ≤ er)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (j : ℕ) (_hj : 1 ≤ j)
        (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (_hrot : 48 * (j : ℝ) * ((p + 1 : ℕ) : ℝ) / ε ≤ ((2 ^ b : ℕ) : ℝ))
        (_hepb : ep ≤ (ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2)) / (C + 1))
        (_herb : er ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (_hround : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε ^ 2 / (128 * ((κ * 2 ^ J : ℕ) : ℝ) * (j : ℝ) ^ 2))
        (ρ : Operator n) (_hρ : IsDensityOperator ρ)
        (c u : ℝ) (_hc : 0 ≤ c) (_hmass : ∀ x, 1 ≤ c * π.prob x)
        (_hsurv : ∀ x y, SourcePair.survival S j x y ≤ u)
        (_hmix : c * u ≤ ε ^ 2 / 4),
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
        -- (1) Exact table-lowered compilation identities
        (W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
          prog = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j ∧
          ch.map = (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map ∧
          stateDenote W' ws V (initial j) = prog) ∧
        -- (2) Closed-form dimension-only width, gate, measurement, query, and bit-budget bounds
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ j * (universalWordGateBound m B R J p k b + R + 3 * m) ∧
            tr.measurements ≤ j * R) ∧
          L ≤ universalCleanupWidthBound m B R J p k b ∧
          W'.length ≤ universalWordGateBound m B R J p k b ∧
          B_loop ≤ universalDriverBudgetBitsBound m B R J p k b j ∧
          B_emit ≤ universalInitialEmitBudgetBound m B R J p k b j) ∧
        -- (3) & (4) Multi-event DenoteUnfolds, raw TM0 realizability, budget & repeat-fuel conservation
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
        -- (5) End-to-end trace-distance convergence to stationary target
        (IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, hMaster⟩ :=
    registered_scan_master_transcript_completion
  refine ⟨qL, ML, qG, MG, qM, MM, C_raw, hC_raw, ?_⟩
  intro m B R J p n κ S G π P D hN hR hprob_lt hratio_lt
    k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only
  have hMatch := matchesLookup_synth G P.lookup hN hR
  have hfields := fields_synthProb_synthRatio (m := m) (B := B) (R := R) D hN hR hprob_lt hratio_lt
  have hp' : ∀ r : Fin κ,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probability r).2 := by
    rw [hfields]; exact hp
  have hd' : ∀ x a : Fin n,
      0 < ((GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratio x a).2 := by
    rw [hfields]; exact hd
  have hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).probabilityValue r - G.probability r| ≤ ep := by
    rw [hfields]; exact hpe
  have hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B)).ratioValue x a - π.prob x / π.prob a| ≤ er := by
    rw [hfields]; exact hre
  have hInst := hMaster G π P
    (synthImageTable G m R) (synthImageBlock G m R)
    (synthPreimageTable m R J P.lookup) (synthPreimageBlock m R J P.lookup)
    hMatch
    (synthProbTable D R B) (synthProbBlock D R B)
    (synthRatioTable D m B) (synthRatioBlock D m B)
    k hB hcap
    (matches_synthImageTable G m R)
    (matches_synthPreimageTable m R J P.lookup)
    (matches_synthProbTable D R B)
    (matches_synthRatioTable D m B)
    hp' hd' C ep er hC0 hep her hC hpe' hre'
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only at hInst
  obtain ⟨hComp, ⟨hwf, htraces, hL, hW, hBloop, hBemit⟩, hTrans, hConv⟩ := hInst
  have hL_univ := synth_cleanupWidth_le m B R J p k b G P.lookup D
  have hG_univ := synth_wordGateBound_le m B R J p k b G P.lookup D
  have hD_univ := synth_driverBudgetBitsBound_le m B R J p k b j G P.lookup D
  have hI_univ := synth_initialEmitBudgetBound_le m B R J p k b j G P.lookup D
  refine ⟨hComp, ⟨hwf, ?_, hL.trans hL_univ, hW.trans hG_univ,
    hBloop.trans hD_univ, hBemit.trans hI_univ⟩, ?_, hConv⟩
  · intro ψ tr htr
    obtain ⟨hq, hg, hm⟩ := htraces ψ tr htr
    exact ⟨hq, hg.trans (Nat.mul_le_mul_left j (by omega)), hm⟩
  · intro k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
    obtain ⟨hrun₀, htrRuns, hshape, hev₀, hunfold, hbud, hstep1, hstep2,
      execRep, hfuel, hfin⟩ := hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs h₀ htr
    have hstep_univ :
        k₀ + totalSteps ≤
          j * (universalWordGateBound m B R J p k b + 3 * m + 4 * R + 4) + 2 :=
      hstep2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left j (by omega)) 2)
    exact ⟨hrun₀, htrRuns, hshape, hev₀, hunfold, hbud, hstep1, hstep_univ,
      execRep, hfuel, hfin⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export GrandDAGUniversalRegisteredScan
  (universalSingletonGateBound universalSingletonWord universalSingletonStepProgram
   universalSingletonStepChannel universalSingletonRepeatedWord
   universalSingletonRepeatedProgram universalSingletonRepeatedChannel
   universalSingletonWord_length_le universal_singleton_density_convergence
   universal_singleton_one_density_exact
   universalImageNodesBound universalPreimageNodesBound
   universalProbNodesBound universalRatioNodesBound
   universalBlockTableNodesBound universalNumericMainNodesBound
   universalStepMainNodesBound universalLeafArrayNodesBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   synthImageTable_nodes_le synthPreimageTable_nodes_le
   synthProbTable_nodes_le synthRatioTable_nodes_le
   synth_scannerTableNodeBound_le synth_slotTableNodeBound_le
   synth_leafArrayTableNodeBound_le synth_cleanupWidth_le
   synth_wordGateBound_le synth_driverBudgetBitsBound_le
   synth_initialEmitBudgetBound_le
   universalWord universalStepProgram universalStepProgram_wellFormed
   universalStepChannel universalRepeatedWord universalRepeatedProgram
   universalRepeatedChannel
   universal_original_system_error universal_original_density_error
   universal_original_density_precision
   universal_registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalRegisteredScan
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
  (universalSingletonGateBound universalSingletonWord universalSingletonStepProgram
   universalSingletonStepChannel universalSingletonRepeatedWord
   universalSingletonRepeatedProgram universalSingletonRepeatedChannel
   universalSingletonWord_length_le universal_singleton_density_convergence
   universal_singleton_one_density_exact
   universalImageNodesBound universalPreimageNodesBound
   universalProbNodesBound universalRatioNodesBound
   universalBlockTableNodesBound universalNumericMainNodesBound
   universalStepMainNodesBound universalLeafArrayNodesBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   synthImageTable_nodes_le synthPreimageTable_nodes_le
   synthProbTable_nodes_le synthRatioTable_nodes_le
   synth_scannerTableNodeBound_le synth_slotTableNodeBound_le
   synth_leafArrayTableNodeBound_le synth_cleanupWidth_le
   synth_wordGateBound_le synth_driverBudgetBitsBound_le
   synth_initialEmitBudgetBound_le
   universalWord universalStepProgram universalStepProgram_wellFormed
   universalStepChannel universalRepeatedWord universalRepeatedProgram
   universalRepeatedChannel
   universal_original_system_error universal_original_density_error
   universal_original_density_precision
   universal_registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGUniversalRegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGUniversalRegisteredScan
  (universalSingletonGateBound universalSingletonWord universalSingletonStepProgram
   universalSingletonStepChannel universalSingletonRepeatedWord
   universalSingletonRepeatedProgram universalSingletonRepeatedChannel
   universalSingletonWord_length_le universal_singleton_density_convergence
   universal_singleton_one_density_exact
   universalImageNodesBound universalPreimageNodesBound
   universalProbNodesBound universalRatioNodesBound
   universalBlockTableNodesBound universalNumericMainNodesBound
   universalStepMainNodesBound universalLeafArrayNodesBound
   universalCleanupWidthBound universalWordGateBound
   universalDriverBudgetBitsBound universalInitialEmitBudgetBound
   synthImageTable_nodes_le synthPreimageTable_nodes_le
   synthProbTable_nodes_le synthRatioTable_nodes_le
   synth_scannerTableNodeBound_le synth_slotTableNodeBound_le
   synth_leafArrayTableNodeBound_le synth_cleanupWidth_le
   synth_wordGateBound_le synth_driverBudgetBitsBound_le
   synth_initialEmitBudgetBound_le
   universalWord universalStepProgram universalStepProgram_wellFormed
   universalStepChannel universalRepeatedWord universalRepeatedProgram
   universalRepeatedChannel
   universal_original_system_error universal_original_density_error
   universal_original_density_precision
   universal_registered_scan_master_transcript_completion)
end QuantumAlgorithmResearch.CouplingCPCharacterization
