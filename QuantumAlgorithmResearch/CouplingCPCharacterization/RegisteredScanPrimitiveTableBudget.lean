import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFiniteSourcePlan
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceConvergence
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplier
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! # Primitive-Table Node, Gate-Count, and Classical Driver Bit-Budget Accounting

Provides explicit closed-form polynomial upper bounds on:
1. `(GrandDAGCounts.slotTable ...).nodes`, `(GrandDAGCounts.arrayTable ...).nodes`,
   `(RegisteredScanSourceBank.leafArrayTable ...).nodes`, and
   `(GrandDAGScan.blockTable ...).nodes` directly in terms of the four primitive table
   node counts `(imageT.nodes, preT.nodes, probT.nodes, ratioT.nodes)` (with zero
   `GrandDAGBlock` or `General.Matches` premises needed for the table-node inequalities),
2. `RegisteredScanCleanupLayout.Width`, `(partialCleanupWordFromTables ...).length`, and
   the `repeatedProgram` quantum trace gate count in terms of primitive table node counts,
3. `(RegisteredScanGateRecord.bits g).length`, `(RegisteredScanControlBits.word gs).length`,
   `(RegisteredScanControlBits.natList (ws.map Fin.val)).length`,
   `RegisteredScanDriverLoopStorage.budgetBits W ws V j`, and
   `RegisteredScanInitialEmit.budget W ws V j` under `finiteWordLegal`,
4. The unified primitive-table precision and resource theorem
   `original_density_precision_primitive_tables`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanFiniteSourcePlan
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Explicit `TableBlock.nodes` Bounds in Terms of Primitive Table Node Counts -/

/-- Closed-form polynomial upper bound on `(GrandDAGCounts.slotTable κ preT probT ratioT k hB r j).nodes`
in terms of `preT.nodes`, `probT.nodes`, `ratioT.nodes`, `b`, `B`, and `k`. -/
def slotTableNodeBound {b B R J : ℕ}
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B)) (k : ℕ) : ℕ :=
  probT.nodes + preT.nodes + ratioT.nodes +
    22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * b + 15

/-- Closed-form polynomial upper bound on
`(RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes`
in terms of `preT.nodes`, `probT.nodes`, `ratioT.nodes`, `p`, and `k`. -/
def leafArrayTableNodeBound {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B)) (p k : ℕ) : ℕ :=
  1 + slots p * slotTableNodeBound preT probT ratioT k

/-- Every slot table has at most `slotTableNodeBound preT probT ratioT k` internal nodes,
proven directly from `GrandDAGCounts.slotTable_nodes` without any `GrandDAGBlock` premise. -/
theorem slotTable_nodes_le {b B R J : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j).nodes ≤
      slotTableNodeBound preT probT ratioT k := by
  have hm := (boolean_word_mul_resources B).1
  have hd := (boolean_word_div_resources (k + 2 * B)).1
  rw [GrandDAGCounts.slotTable_nodes]
  split_ifs <;> dsimp only [slotTableNodeBound] <;> omega

/-- The full encoded count-array table has at most
`1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k` internal nodes. -/
theorem arrayTable_nodes_le {b B R J : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) :
    (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).nodes ≤
      1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k := by
  have hs : ∀ ps : List (GrandDAGCounts.Position R J),
      (ps.map (fun p => (GrandDAGCounts.slotTable κ preT probT ratioT k hB p.1 p.2).nodes)).sum ≤
        ps.length * slotTableNodeBound preT probT ratioT k := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := slotTable_nodes_le κ preT probT ratioT k hB p.1 p.2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  rw [GrandDAGCounts.arrayTable_nodes]
  have hl : (GrandDAGCounts.positions R J).length = 2 ^ R * 2 ^ J := by
    change ((List.finRange (2 ^ R)) ×ˢ (List.finRange (2 ^ J))).length = _
    rw [List.length_product]
    simp only [List.length_finRange]
  exact Nat.add_le_add_left (by simpa only [hl] using hs (GrandDAGCounts.positions R J)) 1

/-- The leaf-array table has at most `leafArrayTableNodeBound preT probT ratioT p k` internal nodes. -/
theorem leafArrayTable_nodes_le {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes ≤
      leafArrayTableNodeBound preT probT ratioT p k := by
  rw [RegisteredScanSourceBank.leafArrayTable_nodes]
  dsimp only [leafArrayTableNodeBound]
  rw [← RegisteredScanSourceBank.capacity_eq hcap]
  exact arrayTable_nodes_le κ preT probT ratioT k hB

/-- Closed-form polynomial upper bound on `(GrandDAGScan.blockTable (J := J) imageT preT).nodes`
in terms of `imageT.nodes`, `preT.nodes`, `b`, and `J`. -/
def scannerTableNodeBound {b R J : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) : ℕ :=
  imageT.nodes + 1 + 2 ^ J * (preT.nodes + 3 * b + 4 + 3 * J)

/-- Each scanner step table adds at most `preT.nodes + 3 * b + 4 + 3 * J` nodes. -/
theorem stepTable_nodes_le {m b R J : ℕ}
    (t : TableBlock m (GrandDAGScan.scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (j : Fin (2 ^ J)) :
    (GrandDAGScan.stepTable t preT j).nodes ≤
      t.nodes + (preT.nodes + 3 * b + 4 + 3 * J) := by
  dsimp only [GrandDAGScan.stepTable]
  rw [TableBlock.select_nodes]
  have hr := GrandDAGScan.rankLoopTable_nodes_le
    (GrandDAGScan.hitBlockTable t preT j) j (List.finRange J)
  rw [GrandDAGScan.hitBlockTable_nodes, List.length_finRange] at hr
  omega

/-- Iterating `stepTable` over a list `js` of rank candidates adds at most
`js.length * (preT.nodes + 3 * b + 4 + 3 * J)` nodes. -/
theorem loopTable_nodes_le {m b R J : ℕ}
    (t : TableBlock m (GrandDAGScan.scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (js : List (Fin (2 ^ J))) :
    (GrandDAGScan.loopTable t preT js).nodes ≤
      t.nodes + js.length * (preT.nodes + 3 * b + 4 + 3 * J) := by
  induction js generalizing t with
  | nil => simp [GrandDAGScan.loopTable]
  | cons j js ih =>
    dsimp only [GrandDAGScan.loopTable, List.length_cons]
    have hs := stepTable_nodes_le t preT j
    have hloop := ih (GrandDAGScan.stepTable t preT j)
    rw [Nat.succ_mul]
    omega

/-- The complete cleanup scanner table `GrandDAGScan.blockTable imageT preT` has at most
`scannerTableNodeBound imageT preT` internal nodes. -/
theorem blockTable_nodes_le {b R J : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) :
    (GrandDAGScan.blockTable (J := J) imageT preT).nodes ≤
      scannerTableNodeBound imageT preT := by
  dsimp only [GrandDAGScan.blockTable, scannerTableNodeBound]
  rw [TableBlock.select_nodes]
  have hl := loopTable_nodes_le
    (GrandDAGScan.initialTable (J := J) imageT) preT (List.finRange (2 ^ J))
  rw [GrandDAGScan.initialTable_nodes, List.length_finRange] at hl
  omega

/-! ## Part 2: Closed-Form Primitive-Table Width and Gate-Count Bounds -/

/-- Closed-form polynomial upper bound on the full partial-cleanup wire width
`RegisteredScanCleanupLayout.Width` in terms of the four primitive tables
`imageT`, `preT`, `probT`, `ratioT` and parameters `p, k, b`. -/
def primitiveCleanupWidthBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ) : ℕ :=
  let w := massWidth (k + 1) p
  (2 * w + (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 16 * b + 19) +
    (bankWidth (k + 1) p + RegisteredScanChooser.nodeCount (k + 1) p) +
    (m + leafArrayTableNodeBound preT probT ratioT p k) +
    (m + (preT.nodes + scannerTableNodeBound imageT preT))

/-- The physical wire width `RegisteredScanCleanupLayout.Width` is bounded above by
`primitiveCleanupWidthBound imageT preT probT ratioT p k b`. -/
theorem cleanupLayoutWidth_le_primitive {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    RegisteredScanCleanupLayout.Width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb
      pre.nodes (GrandDAGScan.block image pre).nodes ≤
      primitiveCleanupWidthBound imageT preT probT ratioT p k b := by
  rw [cleanupLayoutWidthFromTables_eq κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio]
  have hlayer : RegisteredScanLayer.width (k + 1) p b hb =
      RegisteredFrame.width (massWidth (k + 1) p) b hb +
        (bankWidth (k + 1) p + RegisteredScanChooser.nodeCount (k + 1) p) := rfl
  rw [hlayer, frameWidthFromTables_eq (massWidth (k + 1) p) b hb]
  have harith := RegisteredArithmetic.arithmeticTable_nodes_le (massWidth (k + 1) p) b hb
  have hleaf := leafArrayTable_nodes_le κ preT probT ratioT k hB hcap
  have hscan := blockTable_nodes_le (J := J) imageT preT
  dsimp only [primitiveCleanupWidthBound]
  omega

/-- Closed-form polynomial upper bound on `(partialCleanupWordFromTables ...).length`
in terms of the four primitive tables `imageT`, `preT`, `probT`, `ratioT` and `p, k, b`. -/
def primitiveWordGateBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ) : ℕ :=
  2 * (30 * leafArrayTableNodeBound preT probT ratioT p k +
      slots p * (k + 1)) +
    (p + 1) * RegisteredScanDepth.stageGateBound (k + 1) p b + 2 * p +
    (30 * (preT.nodes + scannerTableNodeBound imageT preT) + 2 * m + J)

/-- The table-lowered partial-cleanup word length is bounded above by
`primitiveWordGateBound imageT preT probT ratioT p k b`. -/
theorem partialCleanupWordFromTables_length_le_primitive {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio).length ≤
      primitiveWordGateBound imageT preT probT ratioT p k b := by
  have hg := partialCleanupWordFromTables_gate_bound κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio
  have hleaf := leafArrayTable_nodes_le κ preT probT ratioT k hB hcap
  have hscan := blockTable_nodes_le (J := J) imageT preT
  dsimp only [primitiveWordGateBound]
  omega

/-- Every observed trace of `RegisteredScanReturned.repeatedProgram` has zero oracle queries,
at most `j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m)` gates,
and at most `j * R` measurements. -/
theorem repeatedProgram_gate_bound_primitive {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    ∀ ψ tr, tr ∈ observedTraces 1 (RegisteredScanReturned.repeatedProgram g image pre b hb hcap j) ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
      tr.measurements ≤ j * R := by
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  intro ψ tr htr
  have hr := RegisteredScanReturned.repeatedProgram_resources g image pre b hb hcap j ψ tr htr
  have hlen := partialCleanupWordFromTables_length_le_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio
  rw [partialCleanupWordFromTables_eq] at hlen
  change (RegisteredScanPartialCleanup.word g image pre b hb hcap).length ≤
    primitiveWordGateBound imageT preT probT ratioT p k b at hlen
  refine ⟨hr.1, ?_, hr.2.2⟩
  exact hr.2.1.trans (Nat.mul_le_mul_left j (by omega))

/-! ## Part 3: Closed-Form Bit-Level Driver & Initial-Emit Budget Bounds Under `finiteWordLegal` -/

/-- Every legal gate record on `N` wires serializes to at most `7 + 2 * (natBits N).length` bits. -/
theorem bits_length_le_of_legal {N : ℕ} {g : FiniteGateCode}
    (hg : finiteCodeLegal N g = true) :
    (RegisteredScanGateRecord.bits g).length ≤ 7 + 2 * (natBits N).length := by
  have h0 : (natBits 0).length = 1 := rfl
  have h1 : (natBits 1).length = 3 := rfl
  have h2 : (natBits 2).length = 5 := rfl
  have h3 : (natBits 3).length = 5 := rfl
  have h4 : (natBits 4).length = 7 := rfl
  cases g with
  | h a =>
    simp only [finiteCodeLegal, decide_eq_true_eq] at hg
    have ha := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg)
    simp only [RegisteredScanGateRecord.bits, RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first, RegisteredScanGateRecord.second,
      Option.toList_none, List.flatMap_nil, List.append_nil, List.length_append, h0]
    omega
  | x a =>
    simp only [finiteCodeLegal, decide_eq_true_eq] at hg
    have ha := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg)
    simp only [RegisteredScanGateRecord.bits, RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first, RegisteredScanGateRecord.second,
      Option.toList_none, List.flatMap_nil, List.append_nil, List.length_append, h1]
    omega
  | t a =>
    simp only [finiteCodeLegal, decide_eq_true_eq] at hg
    have ha := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg)
    simp only [RegisteredScanGateRecord.bits, RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first, RegisteredScanGateRecord.second,
      Option.toList_none, List.flatMap_nil, List.append_nil, List.length_append, h2]
    omega
  | tdg a =>
    simp only [finiteCodeLegal, decide_eq_true_eq] at hg
    have ha := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg)
    simp only [RegisteredScanGateRecord.bits, RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first, RegisteredScanGateRecord.second,
      Option.toList_none, List.flatMap_nil, List.append_nil, List.length_append, h3]
    omega
  | cx a b =>
    simp only [finiteCodeLegal, decide_eq_true_eq] at hg
    have ha := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg.1)
    have hb := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt hg.2.1)
    simp only [RegisteredScanGateRecord.bits, RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first, RegisteredScanGateRecord.second,
      Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, h4]
    omega

/-- Every legal gate word `gs` on `N` wires serializes (with its tag-5 sentinel)
to at most `gs.length * (7 + 2 * (natBits N).length) + 7` bits. -/
theorem word_length_le_of_legal {N : ℕ} {gs : List FiniteGateCode}
    (h : finiteWordLegal N gs = true) :
    (RegisteredScanControlBits.word gs).length ≤
      gs.length * (7 + 2 * (natBits N).length) + 7 := by
  have h5 : (natBits 5).length = 7 := rfl
  induction gs with
  | nil =>
    rw [RegisteredScanControlBits.word_nil, h5]
    simp
  | cons g gs ih =>
    simp only [finiteWordLegal, List.all_cons, Bool.and_eq_true] at h
    have hg := bits_length_le_of_legal h.1
    have hgs := ih h.2
    rw [RegisteredScanControlBits.word_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Every wire list `ws : List (Fin N)` serializes to at most
`ws.length * (1 + (natBits N).length) + 1` bits. -/
theorem natList_fin_length_le {N : ℕ} (ws : List (Fin N)) :
    (RegisteredScanControlBits.natList (ws.map Fin.val)).length ≤
      ws.length * (1 + (natBits N).length) + 1 := by
  induction ws with
  | nil => simp [RegisteredScanControlBits.natList]
  | cons w ws ih =>
    have hw := RegisteredScanDriverLoopStorage.field_mono (Nat.le_of_lt w.isLt)
    simp only [List.map_cons, RegisteredScanControlBits.natList,
      List.length_append, List.length_cons, List.length_nil, Nat.succ_mul]
    omega

/-- The initial controller envelope length equals `budgetBits W ws V j + 4`. -/
theorem envelope_initial_length {N : ℕ}
    (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) (j : ℕ) :
    (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length =
      RegisteredScanDriverLoopStorage.budgetBits W ws V j + 4 := by
  simp only [RegisteredScanConfiguredGate.envelope, RegisteredScanInitialEmit.initial_state,
    RegisteredScanDriverLoopStorage.budgetBits, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-- Explicit upper bound on `RegisteredScanDriverLoopStorage.budgetBits W ws V j`
when `W` and `V` are legal gate words on `N` wires. -/
theorem budgetBits_le_of_legal {N : ℕ} {W V : List FiniteGateCode}
    (ws : List (Fin N)) (j : ℕ)
    (hW : finiteWordLegal N W = true) (hV : finiteWordLegal N V = true) :
    RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤
      (W.length + V.length) * (7 + 2 * (natBits N).length) +
        ws.length * (1 + (natBits N).length) +
        (natBits N).length + (natBits j).length + 16 := by
  have hw := word_length_le_of_legal hW
  have hv := word_length_le_of_legal hV
  have hws := natList_fin_length_le ws
  simp only [RegisteredScanDriverLoopStorage.budgetBits,
    RegisteredScanConfiguredGate.configBits, List.length_append, Nat.add_mul]
  omega

/-- Explicit upper bound on `RegisteredScanInitialEmit.budget W ws V j` in terms of
`RegisteredScanDriverLoopStorage.budgetBits W ws V j`, `W.length`, `V.length`, and `ws.length`. -/
theorem initialEmit_budget_le_of_legal {N : ℕ} {W V : List FiniteGateCode}
    (ws : List (Fin N)) (j : ℕ)
    (hW : finiteWordLegal N W = true) (hV : finiteWordLegal N V = true) :
    RegisteredScanInitialEmit.budget W ws V j ≤
      3 * RegisteredScanDriverLoopStorage.budgetBits W ws V j +
        45 * (W.length + V.length) + 28 * ws.length + 110 := by
  have _ : finiteWordLegal N W = true ∧ finiteWordLegal N V = true := ⟨hW, hV⟩
  have hi := RegisteredScanInitialEmit.input_length_le W ws V j
  have hw := RegisteredScanInitialEmit.work_plan W ws V j
  have henv := envelope_initial_length W ws V j
  unfold RegisteredScanInitialEmit.budget
  omega

/-- Closed-form primitive-table upper bound on `RegisteredScanDriverLoopStorage.budgetBits W' ws V j`
in terms of the four primitive tables `imageT`, `preT`, `probT`, `ratioT` and parameters
`p, k, b, j`. -/
def primitiveDriverBudgetBitsBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ) : ℕ :=
  let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
  let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
  (G_bound + 3 * m) * (7 + 2 * (natBits L_bound).length) +
    R * (1 + (natBits L_bound).length) +
    (natBits L_bound).length + (natBits j).length + 16

/-- Closed-form primitive-table upper bound on `RegisteredScanInitialEmit.budget W' ws V j`
in terms of the four primitive tables `imageT`, `preT`, `probT`, `ratioT` and parameters
`p, k, b, j`. -/
def primitiveInitialEmitBudgetBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b j : ℕ) : ℕ :=
  let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
  3 * primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j +
    45 * (G_bound + 3 * m) + 28 * R + 110

/-- Simultaneous primitive-table bounds on the physical layout width `L`, the table-lowered
partial-cleanup word length `W'.length`, the driver-loop bit budget `budgetBits W' ws V j`,
and the initial-emitter budget `RegisteredScanInitialEmit.budget W' ws V j`. -/
theorem partialCleanupFromTables_primitive_budgets {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
    W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio
  let ws := GrandObserved.seedWires e
  let V := GrandReturned.swapWord e
  have hL : L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b :=
    cleanupLayoutWidth_le_primitive κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
  have hW_len : W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b :=
    partialCleanupWordFromTables_length_le_primitive κ imageT image preT pre probT prob
      ratioT ratio k hB hcap b hb himage hpre hprob hratio
  have hW_legal : finiteWordLegal L W' = true :=
    (partialCleanupWordFromTables_resources κ imageT image preT pre probT prob
      ratioT ratio k hB hcap b hb himage hpre hprob hratio).1
  have hV_legal : finiteWordLegal L V = true := GrandReturned.swapWord_legal e
  have hV_len : V.length = 3 * m := GrandReturned.swapWord_length e
  have hws_len : ws.length = R := by simp [ws, GrandObserved.seedWires]
  have hL_bits :
      (natBits L).length ≤
        (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length :=
    RegisteredScanDriverLoopStorage.field_mono hL
  have hbb :
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        (W'.length + V.length) * (7 + 2 * (natBits L).length) +
          ws.length * (1 + (natBits L).length) +
          (natBits L).length + (natBits j).length + 16 :=
    budgetBits_le_of_legal ws j hW_legal hV_legal
  have hmul1 :
      (W'.length + V.length) * (7 + 2 * (natBits L).length) ≤
        (primitiveWordGateBound imageT preT probT ratioT p k b + 3 * m) *
          (7 + 2 * (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 :
      ws.length * (1 + (natBits L).length) ≤
        R * (1 + (natBits (primitiveCleanupWidthBound imageT preT probT ratioT p k b)).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hDriver :
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j := by
    dsimp only [primitiveDriverBudgetBitsBound]
    omega
  have hInit0 := initialEmit_budget_le_of_legal ws j hW_legal hV_legal
  have hInit :
      RegisteredScanInitialEmit.budget W' ws V j ≤
        primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j := by
    dsimp only [primitiveInitialEmitBudgetBound]
    omega
  exact ⟨hL, hW_len, hDriver, hInit⟩

/-- Unified primitive-table precision and resource theorem: combines the `ε` trace-norm density
convergence of `RegisteredScanSourceConvergence.original_density_precision` with closed-form
primitive-table upper bounds on the physical layout width `L`, the quantum trace gate count,
the classical driver-loop bit budget `budgetBits W' ws V j`, and the initial-emitter bit budget
`RegisteredScanInitialEmit.budget W' ws V j`. -/
theorem original_density_precision_primitive_tables {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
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
    (hpe : ∀ r : Fin κ, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).probabilityValue r - G.probability r| ≤ ep)
    (hre : ∀ x a : Fin n, |(GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio).ratioValue x a - π.prob x / π.prob a| ≤ er)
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
    let I := RegisteredScanObserved.inputFrame g image pre b hb n
    let Y := (RegisteredScanReturned.repeatedChannel g image pre b hb hcap j).map (I * ρ * I.conjTranspose)
    let prog := RegisteredScanReturned.repeatedProgram g image pre b hb hcap j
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
  have hconv := RegisteredScanSourceConvergence.original_density_precision
    G π P image pre hMatch prob ratio k hB hcap hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix
  dsimp only at hconv
  have hgate := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1, hgate, hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
