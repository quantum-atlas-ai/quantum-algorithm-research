import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Strict regression tests for `GrandDAGTableHostBill`:
literal type signatures and concrete instantiations for `TableBlock` and
`GrandBooleanFiniteData.Data` bit-level descriptor accounting, monotonicity,
combinator and `toData` bridge laws, composite `*Table` / `*TableData` descriptor
bit-bills across the registered-scan hierarchy, the parameterized host scale `U`,
and the unified host-bill / driver-budget endpoint, plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPTableHostBill
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTableHostBill
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- Part 1 & Part 2: Bit-level descriptor bounds, monotonicity, combinators, and `toData` bridge
example :
    addrBitWidth 0 = 1 ∧
    addrBitWidth 1 = 3 ∧
    nodeRecordBitBound 0 = 9 ∧
    nodeRecordBitBound 1 = 13 ∧
    descriptorBitBound (TableBlock.input 1) = 10 ∧
    tableBlockBitBill 1 0 1 = 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    addrBitWidth w₁ ≤ addrBitWidth w₂ ∧
    nodeRecordBitBound w₁ ≤ nodeRecordBitBound w₂ :=
  ⟨addrBitWidth_mono hw, nodeRecordBitBound_mono hw⟩

example {m o N : ℕ} (t : TableBlock m o) (hN : t.nodes ≤ N) :
    (tableBits t).length ≤ o * (1 + (natBits (m + t.nodes)).length) + 1 ∧
    descriptorBitBound t ≤ tableBlockBitBill m t.nodes o ∧
    descriptorBitBound t ≤ tableBlockBitBill m N o :=
  ⟨tableBits_length_le t,
   descriptorBitBound_le_bitBill t,
   descriptorBitBound_le_of_nodes_le t hN⟩

example {m₁ m₂ n₁ n₂ o₁ o₂ L₁ L₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (ho : o₁ ≤ o₂) (hL : L₁ ≤ L₂) :
    tableBlockBitBill m₁ n₁ o₁ ≤ tableBlockBitBill m₂ n₂ o₂ ∧
    dataBitBill m₁ n₁ o₁ L₁ ≤ dataBitBill m₂ n₂ o₂ L₂ :=
  ⟨tableBlockBitBill_mono hm hn ho,
   dataBitBill_mono hm hn ho hL⟩

example {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) :
    (Data.outputsBits d).length ≤ o * (1 + (natBits (m + n)).length) + 1 ∧
    (Data.physicalBits d).length ≤ (m + n + o) * (1 + (natBits L).length) + 1 ∧
    Data.descriptorBitBound d ≤ dataBitBill m n o L :=
  ⟨Data.outputsBits_length_le d,
   Data.physicalBits_length_le d,
   Data.descriptorBitBound_le_bitBill d⟩

example {m o L N L_bound : ℕ}
    (t : TableBlock m o) (emb : Fin (m + t.nodes + o) ↪ Fin L)
    (hN : t.nodes ≤ N) (hL : L ≤ L_bound) :
    Data.descriptorBitBound (t.toData emb) ≤ dataBitBill m t.nodes o L ∧
    Data.descriptorBitBound (t.toData emb) ≤ dataBitBill m N o L_bound :=
  ⟨toData_descriptorBitBound_le t emb,
   toData_descriptorBitBound_le_of_bounds t emb hN hL⟩

example {m o₁ d o₂ : ℕ}
    (t₁ : TableBlock m o₁) (t₂ : TableBlock d o₂)
    (f : Fin o₂ → Fin o₁) (g : Fin d → Fin o₁)
    (op : GrandDAGBlock.Op (Fin o₁)) :
    descriptorBitBound (TableBlock.input m) ≤ tableBlockBitBill m 0 m ∧
    descriptorBitBound (t₁.select f) ≤ tableBlockBitBill m t₁.nodes o₂ ∧
    descriptorBitBound (t₁.push op) ≤ tableBlockBitBill m (t₁.nodes + 1) (o₁ + 1) ∧
    descriptorBitBound (t₁.splice t₂ g) ≤
      tableBlockBitBill m (t₁.nodes + t₂.nodes) (o₁ + o₂) :=
  ⟨input_descriptorBitBound_le m,
   select_descriptorBitBound_le t₁ f,
   push_descriptorBitBound_le t₁ op,
   splice_descriptorBitBound_le t₁ t₂ g⟩

-- Part 3: Composite `*Table` and `*TableData` descriptor bit-bills across the hierarchy
example {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (c w b : ℕ) (hb : 0 < b) (stage : Fin (p + 1))
    (left right : Fin w → Fin m) :
    descriptorBitBound (GrandDAGScan.copyTable preT) ≤
      tableBlockBitBill (m + R + J) preT.nodes m ∧
    descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
      tableBlockBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) ∧
    descriptorBitBound (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j) ≤
      tableBlockBitBill m (slotTableNodeBound preT probT ratioT k) (k + 1) ∧
    descriptorBitBound (GrandDAGCounts.arrayTable κ preT probT ratioT k hB) ≤
      tableBlockBitBill m
        (1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k)
        (GrandDAGCounts.OutputWidth R J k) ∧
    descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
      tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) ∧
    descriptorBitBound (RegisteredScanChooser.chooseTable c p stage) ≤
      tableBlockBitBill (bankWidth c p) (RegisteredScanChooser.nodeCount c p) (2 * massWidth c p) ∧
    descriptorBitBound (RegisteredArithmetic.arithmeticTable w b hb) ≤
      tableBlockBitBill (2 * w) (arithmeticNodeBound w b) (RegisteredArithmetic.outputWidth b) ∧
    descriptorBitBound (RegisteredCompare.compareTable left right) ≤
      tableBlockBitBill m (RegisteredCompare.nodes w) 1 :=
  ⟨copyTable_descriptorBitBound_le preT,
   blockTable_descriptorBitBound_le imageT preT,
   slotTable_descriptorBitBound_le κ preT probT ratioT k hB r j,
   arrayTable_descriptorBitBound_le κ preT probT ratioT k hB,
   leafArrayTable_descriptorBitBound_le κ preT probT ratioT k hB hcap,
   chooseTable_descriptorBitBound_le c p stage,
   arithmeticTable_descriptorBitBound_le w b hb,
   compareTable_descriptorBitBound_le left right⟩

example {m B R J p L : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (c w b : ℕ) (hb : 0 < b)
    (stage : Fin (p + 1))
    (left right : Fin w → Fin m)
    (ecmp : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L)
    (escan : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    Data.descriptorBitBound (compareTableData left right ecmp) ≤
      dataBitBill m (RegisteredCompare.nodes w) 1 L ∧
    Data.descriptorBitBound (arithmeticTableData w b hb) ≤
      dataBitBill (2 * w) (arithmeticNodeBound w b)
        (RegisteredArithmetic.outputWidth b) (frameWidthBound w b) ∧
    Data.descriptorBitBound (chooseTableData c p b hb stage) ≤
      dataBitBill (bankWidth c p) (RegisteredScanChooser.nodeCount c p)
        (2 * massWidth c p) (layerWidthBound c p b) ∧
    Data.descriptorBitBound
      (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
      dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
        (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) ∧
    Data.descriptorBitBound (copyTableData image preT pre escan hpre) ≤
      dataBitBill (m + R + J) preT.nodes m L ∧
    Data.descriptorBitBound (clearTableData imageT image preT pre escan himage hpre) ≤
      dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L :=
  ⟨compareTableData_descriptorBitBound_le left right ecmp,
   arithmeticTableData_descriptorBitBound_le w b hb,
   chooseTableData_descriptorBitBound_le c p b hb stage,
   leafArrayTableData_descriptorBitBound_le κ preT pre probT prob ratioT ratio
     k hB hcap b hb hpre hprob hratio,
   copyTableData_descriptorBitBound_le image preT pre escan hpre,
   clearTableData_descriptorBitBound_le imageT image preT pre escan himage hpre⟩

-- Part 4: Parameterized host scale `U` and unified host-bill / driver-budget endpoint
example {m B R J p : ℕ} (κ : ℕ)
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    let L_bound := primitiveCleanupWidthBound imageT preT probT ratioT p k b
    let G_bound := primitiveWordGateBound imageT preT probT ratioT p k b
    primitiveDescriptorBill imageT preT probT ratioT ≤
      primitiveDescriptorBillBound imageT preT probT ratioT ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤
      hostScaleU imageT preT probT ratioT k b j ∧
    hostScaleU imageT preT probT ratioT k b j ≤
      hostScaleUBound imageT preT probT ratioT k b j ∧
    slots p ≤ hostScaleU imageT preT probT ratioT k b j ∧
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
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j ∧
    (∀ ψ tr, tr ∈ observedTraces 1 (RegisteredScanReturned.repeatedProgram g image pre b hb hcap j) ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (G_bound + R + 3 * m) ∧
      tr.measurements ≤ j * R) :=
  host_bill_and_driver_budget_endpoint κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j

-- Concrete `m = 1, B = 1, R = 1, J = 1, p = 1, k = 1, b = 1` fixture instantiations
private def sampleImage : GrandDAGBlock (1 + 1) (Fin 1) :=
  (GrandDAGBlock.input 2).select (fun _ => 0)

private def sampleImageT : TableBlock (1 + 1) 1 :=
  (TableBlock.input 2).select (fun _ => 0)

private theorem sampleImage_matches :
    Matches (WireEnum.fin 1) sampleImageT sampleImage :=
  TableBlock.matches_select (WireEnum.fin 2) (WireEnum.fin 1)
    (TableBlock.input 2) (GrandDAGBlock.input 2) (fun _ => 0)
    (TableBlock.matches_input 2)

private def samplePre : GrandDAGScan.Preimage 1 1 1 :=
  (GrandDAGBlock.input 3).select (fun i => ⟨i.val, by omega⟩)

private def samplePreT : TableBlock (1 + 1 + 1) (1 + 1) :=
  (TableBlock.input 3).select (fun i => ⟨i.val, by omega⟩)

private theorem samplePre_matches :
    Matches (WireEnum.fin (1 + 1)) samplePreT samplePre :=
  TableBlock.matches_select (WireEnum.fin 3) (WireEnum.fin (1 + 1))
    (TableBlock.input 3) (GrandDAGBlock.input 3) (fun i => ⟨i.val, by omega⟩)
    (TableBlock.matches_input 3)

private def sampleProb : GrandDAGBlock 1 (Fin (2 * 1)) :=
  (GrandDAGBlock.input 1).select (fun _ => 0)

private def sampleProbT : TableBlock 1 (2 * 1) :=
  (TableBlock.input 1).select (fun _ => 0)

private theorem sampleProb_matches :
    Matches (WireEnum.fin (2 * 1)) sampleProbT sampleProb :=
  TableBlock.matches_select (WireEnum.fin 1) (WireEnum.fin (2 * 1))
    (TableBlock.input 1) (GrandDAGBlock.input 1) (fun _ => 0)
    (TableBlock.matches_input 1)

private def sampleRatio : GrandDAGBlock (2 * 1) (Fin (2 * 1)) :=
  (GrandDAGBlock.input 2).select (fun i => i)

private def sampleRatioT : TableBlock (2 * 1) (2 * 1) :=
  (TableBlock.input 2).select (fun i => i)

private theorem sampleRatio_matches :
    Matches (WireEnum.fin (2 * 1)) sampleRatioT sampleRatio :=
  TableBlock.matches_select (WireEnum.fin 2) (WireEnum.fin (2 * 1))
    (TableBlock.input 2) (GrandDAGBlock.input 2) (fun i => i)
    (TableBlock.matches_input 2)

example (j : ℕ) :
    2 ≤ hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j ∧
    primitiveDescriptorBill sampleImageT samplePreT sampleProbT sampleRatioT ≤
      primitiveDescriptorBillBound sampleImageT samplePreT sampleProbT sampleRatioT ∧
    primitiveDescriptorBill sampleImageT samplePreT sampleProbT sampleRatioT ≤
      hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j ∧
    hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j ≤
      hostScaleUBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j ∧
    slots 1 ≤ hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j ∧
    descriptorBitBound (RegisteredScanSourceBank.leafArrayTable 1 samplePreT sampleProbT sampleRatioT
      1 (by decide) (p := 1) rfl) ≤
      tableBlockBitBill 1 (leafArrayTableNodeBound samplePreT sampleProbT sampleRatioT 1 1)
        (slots 1 * (1 + 1)) :=
  ⟨two_le_hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j,
   primitiveDescriptorBill_le_bound sampleImageT samplePreT sampleProbT sampleRatioT,
   primitiveDescriptorBill_le_hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j,
   hostScaleU_le_bound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j,
   slots_le_hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j rfl,
   leafArrayTable_descriptorBitBound_le 1 samplePreT sampleProbT sampleRatioT
     1 (by decide) (p := 1) rfl⟩

#print axioms addrBitWidth
#print axioms nodeRecordBitBound
#print axioms tableBits
#print axioms descriptorBitBound
#print axioms tableBlockBitBill
#print axioms Data.outputsBits
#print axioms Data.physicalBits
#print axioms Data.descriptorBitBound
#print axioms dataBitBill
#print axioms addrBitWidth_mono
#print axioms nodeRecordBitBound_mono
#print axioms natList_map_val_length_le
#print axioms tableBits_length_le
#print axioms descriptorBitBound_le_bitBill
#print axioms tableBlockBitBill_mono
#print axioms descriptorBitBound_le_of_nodes_le
#print axioms Data.outputsBits_length_le
#print axioms Data.physicalBits_length_le
#print axioms Data.descriptorBitBound_le_bitBill
#print axioms dataBitBill_mono
#print axioms toData_descriptorBitBound_le
#print axioms toData_descriptorBitBound_le_of_bounds
#print axioms input_descriptorBitBound_le
#print axioms select_descriptorBitBound_le
#print axioms push_descriptorBitBound_le
#print axioms splice_descriptorBitBound_le
#print axioms arithmeticNodeBound
#print axioms frameWidthBound
#print axioms layerWidthBound
#print axioms countFrameWidthBound
#print axioms frameWidth_le_bound
#print axioms layerWidth_le_bound
#print axioms countFrameWidth_le_bound
#print axioms copyTable_descriptorBitBound_le
#print axioms blockTable_descriptorBitBound_le
#print axioms slotTable_descriptorBitBound_le
#print axioms arrayTable_descriptorBitBound_le
#print axioms leafArrayTable_descriptorBitBound_le
#print axioms chooseTable_descriptorBitBound_le
#print axioms arithmeticTable_descriptorBitBound_le
#print axioms compareTable_descriptorBitBound_le
#print axioms compareTableData_descriptorBitBound_le
#print axioms arithmeticTableData_descriptorBitBound_le
#print axioms chooseTableData_descriptorBitBound_le
#print axioms leafArrayTableData_descriptorBitBound_le
#print axioms copyTableData_descriptorBitBound_le
#print axioms clearTableData_descriptorBitBound_le
#print axioms primitiveDescriptorBill
#print axioms primitiveDescriptorBillBound
#print axioms hostScaleU
#print axioms hostScaleUBound
#print axioms primitiveDescriptorBill_le_bound
#print axioms hostScaleU_le_bound
#print axioms two_le_hostScaleU
#print axioms primitiveDescriptorBill_le_hostScaleU
#print axioms slots_le_hostScaleU
#print axioms host_bill_and_driver_budget_endpoint

end Tests.CouplingCPTableHostBill
