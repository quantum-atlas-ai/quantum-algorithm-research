import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonConvergence
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFiniteSourcePlan
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Height-Zero (`H = 0`) Singleton Source Table Lowering & Convergence Endpoint

This module lowers the height-zero (`R = 0, J = 0, κ = 1, s = 1`) singleton source
copy/scanner/SWAP word (`GrandSingletonWord`) to explicit finite wire-lookup tables
(`TableBlock` and `GrandBooleanFiniteData.Data`) without `TableBlock.ofBlock` or
`GrandBooleanFiniteData.Data.reify`:
1. Exact closed-form node count `blockTable_zero_nodes` for the `J = 0` scanner table:
   `(GrandDAGScan.blockTable (J := 0) imageT preT).nodes = imageT.nodes + preT.nodes + 3 * b + 5`.
2. Pure-table (`TableBlock`-indexed) singleton word `pureWordFromTables` and its
   unconditional resource theorem `pureWordFromTables_resources` (holding for any
   `imageT`, `preT`, and physical wire embedding `eT`, with zero semantic `image`/`pre`
   or `Matches` premises).
3. Semantic-matched table lowering `wordFromTables`, `stepProgramFromTables`,
   `stepChannelFromTables`, `repeatedWordFromTables`, `repeatedProgramFromTables`,
   and `repeatedChannelFromTables`, together with exact 1-step and `t`-step basis,
   coherent, and finite-reference intertwining (`basis_fromTables`,
   `coherent_fromTables`, `raw_reference_fromTables`,
   `repeatedProgram_raw_reference_fromTables`) and the multi-step density
   convergence endpoints (`singleton_density_convergence_fromTables`,
   `singleton_one_density_exact_fromTables`).
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Exact Closed-Form Node Count for `J = 0` Scanner Table -/

/-- Exact closed-form node count for the `J = 0` scanner table `GrandDAGScan.blockTable`:
when `J = 0`, `List.finRange (2 ^ 0) = [0]` and `List.finRange 0 = []`, so the scanner
table consists of `initialTable` (`imageT.nodes + 1` nodes) followed by one `hitBlockTable`
(`preT.nodes + 3 * b + 4` nodes). -/
@[simp] theorem blockTable_zero_nodes {b R : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + 0) (b + 1)) :
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
      imageT.nodes + preT.nodes + 3 * b + 5 := by
  have h1 : List.finRange (2 ^ 0) = [(0 : Fin 1)] := rfl
  have h0 : List.finRange 0 = ([] : List (Fin 0)) := rfl
  simp only [GrandDAGScan.blockTable, h1, GrandDAGScan.loopTable,
    GrandDAGScan.stepTable, h0, GrandDAGScan.rankLoopTable,
    TableBlock.select_nodes, GrandDAGScan.hitBlockTable_nodes,
    GrandDAGScan.initialTable_nodes]
  omega

/-! ## 2. Pure-Table (`TableBlock`-Indexed) `H = 0` Singleton Word -/

/-- Finite-data payload for `GrandDAGScan.copyTable preT` indexed purely by `imageT`, `preT`,
and a table-sized physical wire embedding `eT`, with zero semantic `GrandDAGBlock` inputs. -/
def copyDataFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m)
    (preT : TableBlock (m + 0 + 0) (m + 1))
    (eT : GrandDAGWord.Wires m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes ↪ Fin L) :
    GrandBooleanFiniteData.Data (m + 0 + 0) (GrandDAGScan.copyTable preT).nodes m L :=
  (GrandDAGScan.copyTable preT).toData
    ((GrandDAGWord.copyWire m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes).trans eT)

/-- Finite-data payload for `GrandDAGScan.blockTable (J := 0) imageT preT` indexed purely by
`imageT`, `preT`, and a table-sized physical wire embedding `eT`. -/
def clearDataFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m)
    (preT : TableBlock (m + 0 + 0) (m + 1))
    (eT : GrandDAGWord.Wires m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes ↪ Fin L) :
    GrandBooleanFiniteData.Data (m + 0)
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes (m + 0) L :=
  (GrandDAGScan.blockTable (J := 0) imageT preT).toData
    ((GrandDAGWord.clearWire m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes).trans eT)

/-- Pure-table `H = 0` singleton gate word constructed directly from `imageT`, `preT`,
and `eT` via `TableBlock.toData` and `GrandReturned.swapWord`. -/
def pureWordFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m)
    (preT : TableBlock (m + 0 + 0) (m + 1))
    (eT : GrandDAGWord.Wires m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes ↪ Fin L) :
    List FiniteGateCode :=
  (copyDataFromTables imageT preT eT).code ++
    (clearDataFromTables imageT preT eT).code ++
    GrandReturned.swapWord eT

/-- Unconditional resource theorem for `pureWordFromTables`: holds for any `imageT`, `preT`,
and `eT` without any semantic `image`/`pre` or `Matches` premise. -/
theorem pureWordFromTables_resources {m L : ℕ}
    (imageT : TableBlock (m + 0) m)
    (preT : TableBlock (m + 0 + 0) (m + 1))
    (eT : GrandDAGWord.Wires m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes ↪ Fin L) :
    let W := pureWordFromTables imageT preT eT
    finiteWordLegal L W = true ∧
      QueryCount (finiteCodeCircuit L W) = 0 ∧
      GateCount (finiteCodeCircuit L W) = W.length ∧
      5 * m ≤ W.length ∧
      W.length ≤ 30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m := by
  dsimp only
  let embCopy := (GrandDAGWord.copyWire m 0 0 preT.nodes
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes).trans eT
  let embClear := (GrandDAGWord.clearWire m 0 0 preT.nodes
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes).trans eT
  have hcopy := (GrandDAGScan.copyTable preT).toData_resources embCopy
  have hclear := (GrandDAGScan.blockTable (J := 0) imageT preT).toData_resources embClear
  have hcopy_ge := (GrandDAGScan.copyTable preT).o_le_toData_code_length embCopy
  have hclear_ge := (GrandDAGScan.blockTable (J := 0) imageT preT).o_le_toData_code_length embClear
  have hswap_legal := GrandReturned.swapWord_legal eT
  have hswap_len := GrandReturned.swapWord_length eT
  have hbnodes := blockTable_zero_nodes imageT preT
  have hcnodes := GrandDAGScan.copyTable_nodes preT
  have hlegal : finiteWordLegal L (pureWordFromTables imageT preT eT) = true := by
    simpa only [pureWordFromTables, copyDataFromTables, clearDataFromTables,
      finiteWordLegal, List.all_append, Bool.and_eq_true] using
      ⟨⟨hcopy.1, hclear.1⟩, hswap_legal⟩
  have hlen :
      (pureWordFromTables imageT preT eT).length =
        ((GrandDAGScan.copyTable preT).toData embCopy).code.length +
          ((GrandDAGScan.blockTable (J := 0) imageT preT).toData embClear).code.length +
          3 * m := by
    simp only [pureWordFromTables, copyDataFromTables, clearDataFromTables,
      List.length_append, hswap_len, embCopy, embClear]
  have hcopy_le := hcopy.2.2.2
  have hclear_le := hclear.2.2.2
  refine ⟨hlegal, (finiteCodeCircuit_counts L _).1, (finiteCodeCircuit_counts L _).2, ?_, ?_⟩
  · omega
  · omega

/-! ## 3. Semantic-Matched `H = 0` Singleton Table Words, Programs, Channels & Convergence -/

/-- Table-lowered `H = 0` singleton gate word constructed from `cleanupCodeFromTables`
and `GrandReturned.swapWord`. -/
def wordFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    List FiniteGateCode :=
  RegisteredScanFiniteSourcePlan.cleanupCodeFromTables imageT image preT pre e himage hpre ++
    GrandReturned.swapWord e

/-- Exact gate-list equality between `wordFromTables` and `GrandSingletonWord.word`. -/
theorem wordFromTables_eq {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    wordFromTables imageT image preT pre e himage hpre =
      GrandSingletonWord.word image pre e := by
  simp only [wordFromTables, RegisteredScanFiniteSourcePlan.cleanupCodeFromTables_eq,
    GrandSingletonWord.word]

/-- Resource ledger for `wordFromTables` with explicit `imageT.nodes` and `preT.nodes` bound. -/
theorem wordFromTables_resources {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    let W := wordFromTables imageT image preT pre e himage hpre
    finiteWordLegal L W = true ∧
      QueryCount (finiteCodeCircuit L W) = 0 ∧
      GateCount (finiteCodeCircuit L W) = W.length ∧
      W.length =
        (RegisteredScanFiniteSourcePlan.cleanupCodeFromTables
          imageT image preT pre e himage hpre).length + 3 * m ∧
      W.length ≤ 30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m := by
  dsimp only
  have hlen :
      (wordFromTables imageT image preT pre e himage hpre).length =
        (RegisteredScanFiniteSourcePlan.cleanupCodeFromTables
          imageT image preT pre e himage hpre).length + 3 * m := by
    simp only [wordFromTables, List.length_append, GrandReturned.swapWord_length]
  have hr := GrandSingletonWord.resources image pre e
  rw [← wordFromTables_eq imageT image preT pre e himage hpre,
    ← hpre.nodes_eq,
    ← GrandDAGScan.blockTable_nodes_eq imageT image preT pre himage hpre,
    blockTable_zero_nodes imageT preT] at hr
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hlen, ?_⟩
  have hbound := hr.2.2.2
  omega

/-- Single-step observed program for `wordFromTables`. -/
noncomputable def stepProgramFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    ObservedCircuit (Reg L) :=
  labelPrepend (N := L)
    (wordFromTables imageT image preT pre e himage hpre) (.halt false)

theorem stepProgramFromTables_eq {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    stepProgramFromTables imageT image preT pre e himage hpre =
      GrandSingletonWord.stepProgram image pre e := by
  simp only [stepProgramFromTables, wordFromTables_eq, GrandSingletonWord.stepProgram]

theorem stepProgramFromTables_wellFormed {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    observedWellFormed (stepProgramFromTables imageT image preT pre e himage hpre) := by
  rw [stepProgramFromTables_eq]
  exact GrandSingletonWord.program_wellFormed image pre e

/-- Single-step CPTP quantum channel for `stepProgramFromTables`. -/
noncomputable def stepChannelFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    QuantumChannel (2 ^ L) (2 ^ L) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv L)
      (stepProgramFromTables imageT image preT pre e himage hpre))
    (relabelObserved_wellFormed _ _
      (stepProgramFromTables_wellFormed imageT image preT pre e himage hpre))

theorem stepChannelFromTables_map {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    (stepChannelFromTables imageT image preT pre e himage hpre).map =
      (GrandSingletonWord.stepChannel image pre e).map := by
  change labelQuantumMap (stepProgramFromTables imageT image preT pre e himage hpre) =
    labelQuantumMap (GrandSingletonWord.stepProgram image pre e)
  rw [stepProgramFromTables_eq]

/-- The `t`-times concatenated gate word for repeated table-lowered singleton execution. -/
def repeatedWordFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    List FiniteGateCode :=
  (List.replicate t (wordFromTables imageT image preT pre e himage hpre)).flatten

theorem repeatedWordFromTables_eq {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    repeatedWordFromTables imageT image preT pre e himage hpre t =
      GrandSingletonWord.repeatedWord image pre e t := by
  simp only [repeatedWordFromTables, wordFromTables_eq, GrandSingletonWord.repeatedWord]

/-- Resource ledger for `repeatedWordFromTables` with explicit table-node bound. -/
theorem repeatedWordFromTables_resources {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    let Wt := repeatedWordFromTables imageT image preT pre e himage hpre t
    finiteWordLegal L Wt = true ∧
      QueryCount (finiteCodeCircuit L Wt) = 0 ∧
      GateCount (finiteCodeCircuit L Wt) =
        t * (wordFromTables imageT image preT pre e himage hpre).length ∧
      Wt.length ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) := by
  dsimp only
  have hr := GrandSingletonWord.repeatedWord_resources image pre e t
  have hw := (wordFromTables_resources imageT image preT pre e himage hpre).2.2.2.2
  rw [← repeatedWordFromTables_eq imageT image preT pre e himage hpre t,
    ← wordFromTables_eq imageT image preT pre e himage hpre] at hr
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  rw [repeatedWordFromTables_eq, GrandSingletonWord.repeatedWord_length,
    ← wordFromTables_eq imageT image preT pre e himage hpre]
  exact Nat.mul_le_mul_left t hw

/-- Observed program for `repeatedWordFromTables`. -/
noncomputable def repeatedProgramFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    ObservedCircuit (Reg L) :=
  labelPrepend (N := L)
    (repeatedWordFromTables imageT image preT pre e himage hpre t) (.halt false)

theorem repeatedProgramFromTables_eq {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    repeatedProgramFromTables imageT image preT pre e himage hpre t =
      GrandSingletonWord.repeatedProgram image pre e t := by
  simp only [repeatedProgramFromTables, repeatedWordFromTables_eq,
    GrandSingletonWord.repeatedProgram]

theorem repeatedProgramFromTables_wellFormed {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    observedWellFormed (repeatedProgramFromTables imageT image preT pre e himage hpre t) := by
  rw [repeatedProgramFromTables_eq]
  exact GrandSingletonWord.repeatedProgram_wellFormed image pre e t

/-- CPTP channel of the `t`-step concatenated table-lowered singleton gate word. -/
noncomputable def repeatedChannelFromTables {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    QuantumChannel (2 ^ L) (2 ^ L) :=
  ContextualSource.leafChannel
    (relabelObserved (bitVecEquiv L)
      (repeatedProgramFromTables imageT image preT pre e himage hpre t))
    (relabelObserved_wellFormed _ _
      (repeatedProgramFromTables_wellFormed imageT image preT pre e himage hpre t))

theorem repeatedChannelFromTables_map {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    (repeatedChannelFromTables imageT image preT pre e himage hpre t).map =
      (GrandSingletonWord.repeatedChannel image pre e t).map := by
  change labelQuantumMap (repeatedProgramFromTables imageT image preT pre e himage hpre t) =
    labelQuantumMap (GrandSingletonWord.repeatedProgram image pre e t)
  rw [repeatedProgramFromTables_eq]

/-- Exact inverse-permutation basis action of `wordFromTables`. -/
theorem basis_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (bg : Reg L) (a : Fin n) :
    ApplyGate (finiteCodeWordMatrix L (wordFromTables imageT image preT pre e himage hpre))
      (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
      Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
        ((GrandSingletonSource.imageEquiv G P).symm a)) := by
  rw [wordFromTables_eq]
  exact GrandSingletonWord.basis image pre e G P hMatch bg a

/-- Exact coherent action of `wordFromTables` across arbitrary complex superpositions
and coherent background registers. -/
theorem coherent_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (T : Type) [Fintype T] (bg : T → Reg L)
    (amplitude : T → ℂ) (a : T → Fin n) :
    ApplyGate (finiteCodeWordMatrix L (wordFromTables imageT image preT pre e himage hpre))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e (bg t) (a t))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e (bg t)
        ((GrandSingletonSource.imageEquiv G P).symm (a t))) := by
  rw [wordFromTables_eq]
  exact GrandSingletonWord.coherent image pre e G P hMatch T bg amplitude a

/-- Exact 1-step finite-reference channel intertwining for `stepProgramFromTables`. -/
theorem raw_reference_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E := GrandSingletonWord.inputFrame (n := n) image pre e bg ⊗ₖ (1 : Operator q)
    tensorLeft (labelQuantumMap (stepProgramFromTables imageT image preT pre e himage hpre))
        (E * X * E.conjTranspose) =
      E * tensorLeft (weightedMap S π) X * E.conjTranspose := by
  dsimp only
  rw [stepProgramFromTables_eq]
  exact GrandSingletonWord.raw_reference image pre e G P hMatch π bg q X

/-- Exact `t`-step finite-reference channel intertwining for `repeatedProgramFromTables`. -/
theorem repeatedProgram_raw_reference_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    tensorLeft
      (labelQuantumMap (repeatedProgramFromTables imageT image preT pre e himage hpre t))
      (GrandSingletonWord.embedReference image pre e bg X) =
      GrandSingletonWord.embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) := by
  rw [repeatedProgramFromTables_eq]
  exact GrandSingletonWord.repeatedProgram_raw_reference image pre e G P hMatch π bg t q X

/-- Flagship `H = 0` table-lowered multi-step density convergence endpoint:
executing `repeatedProgramFromTables` (lowered from `imageT` and `preT` via
`TableBlock.toData`) prepares a density operator within trace distance `√(c * u)`
of the encoded qsample target `sourceTarget π` with zero queries, zero measurements,
and at most `t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m)` gates. -/
theorem singleton_density_convergence_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    let chan := repeatedChannelFromTables imageT image preT pre e himage hpre t
    let prog := repeatedProgramFromTables imageT image preT pre e himage hpre t
    let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * u) ∧
      observedWellFormed prog ∧
      ∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates = t * (wordFromTables imageT image preT pre e himage hpre).length ∧
        tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
        tr.measurements = 0 := by
  dsimp only
  have hconv := GrandSingletonWord.singleton_density_convergence
    image pre e G P hMatch π bg t ρ hρ c u hc hmass hsurv
  dsimp only at hconv
  rw [repeatedChannelFromTables_map]
  refine ⟨hconv.1, hconv.2.1,
    repeatedProgramFromTables_wellFormed imageT image preT pre e himage hpre t, ?_⟩
  intro ψ tr htr
  rw [repeatedProgramFromTables_eq] at htr
  obtain ⟨hq, hg_eq, _, hm⟩ :=
    GrandSingletonWord.repeatedProgram_path_resources image pre e t ψ tr htr
  rw [← wordFromTables_eq imageT image preT pre e himage hpre] at hg_eq
  have hw := (wordFromTables_resources imageT image preT pre e himage hpre).2.2.2.2
  refine ⟨hq, hg_eq, ?_, hm⟩
  rw [hg_eq]
  exact Nat.mul_le_mul_left t hw

/-- When `n ≤ 1`, classical pair survival is identically zero and the table-lowered
`t`-step singleton program prepares the exact encoded qsample target. -/
theorem singleton_one_density_exact_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L)
    (hn : n ≤ 1) (t : ℕ) (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let Y := (repeatedChannelFromTables imageT image preT pre e himage hpre t).map
      (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) = 0 := by
  dsimp only
  rw [repeatedChannelFromTables_map]
  exact GrandSingletonWord.singleton_one_density_exact
    image pre e G P hMatch π bg hn t ρ hρ

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint
  (blockTable_zero_nodes copyDataFromTables clearDataFromTables pureWordFromTables
   pureWordFromTables_resources wordFromTables wordFromTables_eq wordFromTables_resources
   stepProgramFromTables stepProgramFromTables_eq stepProgramFromTables_wellFormed
   stepChannelFromTables stepChannelFromTables_map repeatedWordFromTables
   repeatedWordFromTables_eq repeatedWordFromTables_resources
   repeatedProgramFromTables repeatedProgramFromTables_eq
   repeatedProgramFromTables_wellFormed repeatedChannelFromTables
   repeatedChannelFromTables_map basis_fromTables coherent_fromTables
   raw_reference_fromTables repeatedProgram_raw_reference_fromTables
   singleton_density_convergence_fromTables singleton_one_density_exact_fromTables)
end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
