import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrimitiveTableBudget
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! # Bit-Level Descriptor Accounting for `TableBlock` and `GrandBooleanFiniteData.Data` and Parameterized Host Scale `U`

Formalizes the bit-level descriptor size accounting for concrete finite-table DAG blocks
(`TableBlock m o`) and lowered finite-data payloads (`GrandBooleanFiniteData.Data m n o L`),
proving:
1. Closed-form polynomial upper bounds `tableBlockBitBill m nodes o` and
   `dataBitBill m n o L` on `TableBlock.descriptorBitBound` and `Data.descriptorBitBound`,
   together with monotonicity in `(m, nodes, o, L)` and the `TableBlock.toData` bridge
   `toData_descriptorBitBound_le` / `toData_descriptorBitBound_le_of_bounds`;
2. Descriptor bit-bill laws for primitive combinators (`input`, `select`, `push`, `splice`)
   and composite `*Table` / `*TableData` blocks across the full registered-scan hierarchy
   (`copyTable`, `blockTable`, `slotTable`, `arrayTable`, `leafArrayTable`, `chooseTable`,
   `arithmeticTable`, `compareTable`, and their `*TableData` counterparts);
3. The four-table primitive descriptor bill `primitiveDescriptorBill`, its closed-form bound
   `primitiveDescriptorBillBound`, the parameterized host scale `hostScaleU` matching the
   analytic `U` parameter of `ordered-scan-depth.md`, and the unified host-bill and
   driver-budget endpoint `host_bill_and_driver_budget_endpoint`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTableHostBill
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanFiniteSourcePlan RegisteredScanPrimitiveTableBudget
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Bit-Level Descriptor Accounting for `TableBlock` and `GrandBooleanFiniteData.Data` -/

/-- Canonical bit-field width of a natural-number wire bound `w`. -/
def addrBitWidth (w : ℕ) : ℕ :=
  (natBits w).length

/-- Upper bound on the bit length of a single topological DAG node record whose
inputs are bounded by `w` (up to a 7-bit op tag plus at most two `addrBitWidth w` operands). -/
def nodeRecordBitBound (w : ℕ) : ℕ :=
  7 + 2 * addrBitWidth w

/-- Serialized bit list of a `TableBlock`'s output wire-address table using
`RegisteredScanControlBits.natList`. -/
def tableBits {m o : ℕ} (t : TableBlock m o) : Bits :=
  RegisteredScanControlBits.natList (t.table.map Fin.val)

/-- Bit-level descriptor size bound for a concrete `TableBlock m o`, charging
the `(m, t.nodes, o)` dimension headers, `t.nodes` topological node records on
`m + t.nodes` wires, and the complete serialized output table `tableBits t`. -/
def descriptorBitBound {m o : ℕ} (t : TableBlock m o) : ℕ :=
  (natBits m).length + (natBits t.nodes).length + (natBits o).length +
    t.nodes * nodeRecordBitBound (m + t.nodes) + (tableBits t).length

/-- Closed-form upper bound on `descriptorBitBound t` as a function of `(m, nodes, o)`. -/
def tableBlockBitBill (m nodes o : ℕ) : ℕ :=
  (natBits m).length + (natBits nodes).length + (natBits o).length +
    nodes * (7 + 2 * (natBits (m + nodes)).length) +
    o * (1 + (natBits (m + nodes)).length) + 1

namespace Data

/-- Serialized bit list of the output wire-address table `d.outputs` of a
`GrandBooleanFiniteData.Data m n o L` payload. -/
def outputsBits {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) : Bits :=
  RegisteredScanControlBits.natList (d.outputs.map Fin.val)

/-- Serialized bit list of the physical wire-embedding table `d.physical` of a
`GrandBooleanFiniteData.Data m n o L` payload. -/
def physicalBits {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) : Bits :=
  RegisteredScanControlBits.natList (d.physical.map Fin.val)

/-- Bit-level descriptor size bound for a lowered `GrandBooleanFiniteData.Data m n o L`
payload, charging `(m, n, o, L)` headers, `n` node records, `outputsBits d`, and `physicalBits d`. -/
def descriptorBitBound {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) : ℕ :=
  (natBits m).length + (natBits n).length + (natBits o).length + (natBits L).length +
    n * nodeRecordBitBound (m + n) + (outputsBits d).length + (physicalBits d).length

end Data

/-- Closed-form upper bound on `Data.descriptorBitBound d` as a function of `(m, n, o, L)`. -/
def dataBitBill (m n o L : ℕ) : ℕ :=
  (natBits m).length + (natBits n).length + (natBits o).length + (natBits L).length +
    n * (7 + 2 * (natBits (m + n)).length) +
    o * (1 + (natBits (m + n)).length) +
    (m + n + o) * (1 + (natBits L).length) + 2

/-! ## Part 2: Core Monotonicity, List-Serialization, Combinator, and `toData` Bridge Theorems -/

theorem addrBitWidth_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    addrBitWidth w₁ ≤ addrBitWidth w₂ :=
  RegisteredScanDriverLoopStorage.field_mono hw

theorem nodeRecordBitBound_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    nodeRecordBitBound w₁ ≤ nodeRecordBitBound w₂ := by
  have h := addrBitWidth_mono hw
  dsimp only [nodeRecordBitBound]
  omega

/-- Every list of bounded natural numbers `xs : List (Fin W)` serializes via `natList`
to at most `xs.length * (1 + (natBits W).length) + 1` bits. -/
theorem natList_map_val_length_le {W : ℕ} (xs : List (Fin W)) :
    (RegisteredScanControlBits.natList (xs.map Fin.val)).length ≤
      xs.length * (1 + (natBits W).length) + 1 :=
  natList_fin_length_le xs

/-- The serialized output table `tableBits t` of `t : TableBlock m o` has bit length at most
`o * (1 + (natBits (m + t.nodes)).length) + 1`. -/
theorem tableBits_length_le {m o : ℕ} (t : TableBlock m o) :
    (tableBits t).length ≤ o * (1 + (natBits (m + t.nodes)).length) + 1 := by
  have h := natList_map_val_length_le t.table
  rw [t.table_length] at h
  exact h

/-- `descriptorBitBound t` is bounded above by the closed-form `tableBlockBitBill m t.nodes o`. -/
theorem descriptorBitBound_le_bitBill {m o : ℕ} (t : TableBlock m o) :
    descriptorBitBound t ≤ tableBlockBitBill m t.nodes o := by
  have h := tableBits_length_le t
  dsimp only [descriptorBitBound, tableBlockBitBill, nodeRecordBitBound, addrBitWidth]
  omega

/-- `tableBlockBitBill m nodes o` is monotone in all three arguments `(m, nodes, o)`. -/
theorem tableBlockBitBill_mono {m₁ m₂ n₁ n₂ o₁ o₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (ho : o₁ ≤ o₂) :
    tableBlockBitBill m₁ n₁ o₁ ≤ tableBlockBitBill m₂ n₂ o₂ := by
  have hm_bits := RegisteredScanDriverLoopStorage.field_mono hm
  have hn_bits := RegisteredScanDriverLoopStorage.field_mono hn
  have ho_bits := RegisteredScanDriverLoopStorage.field_mono ho
  have hmn_bits := RegisteredScanDriverLoopStorage.field_mono (Nat.add_le_add hm hn)
  have hmul1 :
      n₁ * (7 + 2 * (natBits (m₁ + n₁)).length) ≤
        n₂ * (7 + 2 * (natBits (m₂ + n₂)).length) :=
    Nat.mul_le_mul hn (by omega)
  have hmul2 :
      o₁ * (1 + (natBits (m₁ + n₁)).length) ≤
        o₂ * (1 + (natBits (m₂ + n₂)).length) :=
    Nat.mul_le_mul ho (by omega)
  dsimp only [tableBlockBitBill]
  omega

/-- Any upper bound `t.nodes ≤ N` induces `descriptorBitBound t ≤ tableBlockBitBill m N o`. -/
theorem descriptorBitBound_le_of_nodes_le {m o N : ℕ}
    (t : TableBlock m o) (hN : t.nodes ≤ N) :
    descriptorBitBound t ≤ tableBlockBitBill m N o :=
  (descriptorBitBound_le_bitBill t).trans
    (tableBlockBitBill_mono (Nat.le_refl m) hN (Nat.le_refl o))

namespace Data

/-- The serialized output table `outputsBits d` of `d : Data m n o L` has bit length at most
`o * (1 + (natBits (m + n)).length) + 1`. -/
theorem outputsBits_length_le {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) :
    (outputsBits d).length ≤ o * (1 + (natBits (m + n)).length) + 1 := by
  have h := natList_map_val_length_le d.outputs
  rw [d.outputs_length] at h
  exact h

/-- The serialized physical wire table `physicalBits d` of `d : Data m n o L` has bit length at most
`(m + n + o) * (1 + (natBits L).length) + 1`. -/
theorem physicalBits_length_le {m n o L : ℕ} (d : GrandBooleanFiniteData.Data m n o L) :
    (physicalBits d).length ≤ (m + n + o) * (1 + (natBits L).length) + 1 := by
  have h := natList_map_val_length_le d.physical
  rw [d.physical_length] at h
  exact h

/-- `Data.descriptorBitBound d` is bounded above by the closed-form `dataBitBill m n o L`. -/
theorem descriptorBitBound_le_bitBill {m n o L : ℕ}
    (d : GrandBooleanFiniteData.Data m n o L) :
    descriptorBitBound d ≤ dataBitBill m n o L := by
  have ho := outputsBits_length_le d
  have hp := physicalBits_length_le d
  dsimp only [descriptorBitBound, dataBitBill, nodeRecordBitBound, addrBitWidth]
  omega

end Data

/-- `dataBitBill m n o L` is monotone in all four arguments `(m, n, o, L)`. -/
theorem dataBitBill_mono {m₁ m₂ n₁ n₂ o₁ o₂ L₁ L₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (ho : o₁ ≤ o₂) (hL : L₁ ≤ L₂) :
    dataBitBill m₁ n₁ o₁ L₁ ≤ dataBitBill m₂ n₂ o₂ L₂ := by
  have hm_bits := RegisteredScanDriverLoopStorage.field_mono hm
  have hn_bits := RegisteredScanDriverLoopStorage.field_mono hn
  have ho_bits := RegisteredScanDriverLoopStorage.field_mono ho
  have hL_bits := RegisteredScanDriverLoopStorage.field_mono hL
  have hmn_bits := RegisteredScanDriverLoopStorage.field_mono (Nat.add_le_add hm hn)
  have hmul1 :
      n₁ * (7 + 2 * (natBits (m₁ + n₁)).length) ≤
        n₂ * (7 + 2 * (natBits (m₂ + n₂)).length) :=
    Nat.mul_le_mul hn (by omega)
  have hmul2 :
      o₁ * (1 + (natBits (m₁ + n₁)).length) ≤
        o₂ * (1 + (natBits (m₂ + n₂)).length) :=
    Nat.mul_le_mul ho (by omega)
  have hmul3 :
      (m₁ + n₁ + o₁) * (1 + (natBits L₁).length) ≤
        (m₂ + n₂ + o₂) * (1 + (natBits L₂).length) :=
    Nat.mul_le_mul (by omega) (by omega)
  dsimp only [dataBitBill]
  omega

/-- Converting `t : TableBlock m o` to `GrandBooleanFiniteData.Data` via `t.toData emb`
yields a descriptor bit-bill bounded by `dataBitBill m t.nodes o L`. -/
theorem toData_descriptorBitBound_le {m o L : ℕ}
    (t : TableBlock m o) (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    Data.descriptorBitBound (t.toData emb) ≤ dataBitBill m t.nodes o L :=
  Data.descriptorBitBound_le_bitBill (t.toData emb)

/-- Any upper bounds `t.nodes ≤ N` and `L ≤ L_bound` induce
`Data.descriptorBitBound (t.toData emb) ≤ dataBitBill m N o L_bound`. -/
theorem toData_descriptorBitBound_le_of_bounds {m o L N L_bound : ℕ}
    (t : TableBlock m o) (emb : Fin (m + t.nodes + o) ↪ Fin L)
    (hN : t.nodes ≤ N) (hL : L ≤ L_bound) :
    Data.descriptorBitBound (t.toData emb) ≤ dataBitBill m N o L_bound :=
  (toData_descriptorBitBound_le t emb).trans
    (dataBitBill_mono (Nat.le_refl m) hN (Nat.le_refl o) hL)

/-! ### Combinator Descriptor Bit-Bill Laws -/

theorem input_descriptorBitBound_le (m : ℕ) :
    descriptorBitBound (TableBlock.input m) ≤ tableBlockBitBill m 0 m := by
  simpa only [TableBlock.input_nodes] using descriptorBitBound_le_bitBill (TableBlock.input m)

theorem select_descriptorBitBound_le {m o₁ o₂ : ℕ}
    (t : TableBlock m o₁) (f : Fin o₂ → Fin o₁) :
    descriptorBitBound (t.select f) ≤ tableBlockBitBill m t.nodes o₂ := by
  simpa only [TableBlock.select_nodes] using descriptorBitBound_le_bitBill (t.select f)

theorem push_descriptorBitBound_le {m o : ℕ}
    (t : TableBlock m o) (op : GrandDAGBlock.Op (Fin o)) :
    descriptorBitBound (t.push op) ≤ tableBlockBitBill m (t.nodes + 1) (o + 1) := by
  simpa only [TableBlock.push_nodes] using descriptorBitBound_le_bitBill (t.push op)

theorem splice_descriptorBitBound_le {m o₁ d o₂ : ℕ}
    (t₁ : TableBlock m o₁) (t₂ : TableBlock d o₂) (f : Fin d → Fin o₁) :
    descriptorBitBound (t₁.splice t₂ f) ≤
      tableBlockBitBill m (t₁.nodes + t₂.nodes) (o₁ + o₂) := by
  simpa only [TableBlock.splice_nodes] using descriptorBitBound_le_bitBill (t₁.splice t₂ f)

/-! ## Part 3: Composite `*Table` and `*TableData` Descriptor Bit-Bills Across the Hierarchy -/

/-- Closed-form polynomial upper bound on `(RegisteredArithmetic.arithmeticTable w b hb).nodes`. -/
def arithmeticNodeBound (w b : ℕ) : ℕ :=
  256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65

/-- Closed-form polynomial upper bound on `RegisteredFrame.width w b hb`. -/
def frameWidthBound (w b : ℕ) : ℕ :=
  2 * w + arithmeticNodeBound w b + 16 * b + 19

/-- Closed-form polynomial upper bound on `RegisteredScanLayer.width c p b hb`. -/
def layerWidthBound (c p b : ℕ) : ℕ :=
  frameWidthBound (massWidth c p) b +
    (bankWidth c p + RegisteredScanChooser.nodeCount c p)

/-- Closed-form polynomial upper bound on `RegisteredScanCountFrame.width` in terms of
primitive table node counts. -/
def countFrameWidthBound {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (p k b : ℕ) : ℕ :=
  layerWidthBound (k + 1) p b + (m + leafArrayTableNodeBound preT probT ratioT p k)

theorem frameWidth_le_bound (w b : ℕ) (hb : 0 < b) :
    RegisteredFrame.width w b hb ≤ frameWidthBound w b := by
  rw [frameWidthFromTables_eq w b hb]
  have ha := RegisteredArithmetic.arithmeticTable_nodes_le w b hb
  dsimp only [frameWidthBound, arithmeticNodeBound]
  omega

theorem layerWidth_le_bound (c p b : ℕ) (hb : 0 < b) :
    RegisteredScanLayer.width c p b hb ≤ layerWidthBound c p b := by
  have hlayer : RegisteredScanLayer.width c p b hb =
      RegisteredFrame.width (massWidth c p) b hb +
        (bankWidth c p + RegisteredScanChooser.nodeCount c p) := rfl
  rw [hlayer]
  have hf := frameWidth_le_bound (massWidth c p) b hb
  dsimp only [layerWidthBound]
  omega

theorem countFrameWidth_le_bound {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    RegisteredScanCountFrame.width
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb ≤
      countFrameWidthBound preT probT ratioT p k b := by
  rw [countFrameWidthFromTables_eq κ preT pre probT prob ratioT ratio
    k hB hcap b hb hpre hprob hratio]
  have hl := layerWidth_le_bound (k + 1) p b hb
  have hleaf := leafArrayTable_nodes_le κ preT probT ratioT k hB hcap
  dsimp only [countFrameWidthBound]
  omega

/-- Descriptor bit-bill bound for `GrandDAGScan.copyTable preT`. -/
theorem copyTable_descriptorBitBound_le {b R J : ℕ}
    (preT : TableBlock (b + R + J) (b + 1)) :
    descriptorBitBound (GrandDAGScan.copyTable preT) ≤
      tableBlockBitBill (b + R + J) preT.nodes b := by
  simpa only [GrandDAGScan.copyTable_nodes] using
    descriptorBitBound_le_bitBill (GrandDAGScan.copyTable preT)

/-- Descriptor bit-bill bound for `GrandDAGScan.blockTable imageT preT`. -/
theorem blockTable_descriptorBitBound_le {b R J : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) :
    descriptorBitBound (GrandDAGScan.blockTable (J := J) imageT preT) ≤
      tableBlockBitBill (b + R) (scannerTableNodeBound imageT preT) (b + J) :=
  descriptorBitBound_le_of_nodes_le _ (blockTable_nodes_le imageT preT)

/-- Descriptor bit-bill bound for `GrandDAGCounts.slotTable`. -/
theorem slotTable_descriptorBitBound_le {b B R J : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    descriptorBitBound (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j) ≤
      tableBlockBitBill b (slotTableNodeBound preT probT ratioT k) (k + 1) :=
  descriptorBitBound_le_of_nodes_le _ (slotTable_nodes_le κ preT probT ratioT k hB r j)

/-- Descriptor bit-bill bound for `GrandDAGCounts.arrayTable`. -/
theorem arrayTable_descriptorBitBound_le {b B R J : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) :
    descriptorBitBound (GrandDAGCounts.arrayTable κ preT probT ratioT k hB) ≤
      tableBlockBitBill b
        (1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k)
        (GrandDAGCounts.OutputWidth R J k) :=
  descriptorBitBound_le_of_nodes_le _ (arrayTable_nodes_le κ preT probT ratioT k hB)

/-- Descriptor bit-bill bound for `RegisteredScanSourceBank.leafArrayTable`. -/
theorem leafArrayTable_descriptorBitBound_le {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    descriptorBitBound (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) ≤
      tableBlockBitBill m (leafArrayTableNodeBound preT probT ratioT p k) (slots p * (k + 1)) :=
  descriptorBitBound_le_of_nodes_le _ (leafArrayTable_nodes_le κ preT probT ratioT k hB hcap)

/-- Descriptor bit-bill bound for `RegisteredScanChooser.chooseTable`. -/
theorem chooseTable_descriptorBitBound_le (c p : ℕ) (stage : Fin (p + 1)) :
    descriptorBitBound (RegisteredScanChooser.chooseTable c p stage) ≤
      tableBlockBitBill (bankWidth c p) (RegisteredScanChooser.nodeCount c p) (2 * massWidth c p) :=
  descriptorBitBound_le_of_nodes_le _
    (Nat.le_of_eq (RegisteredScanChooser.chooseTable_nodes c p stage))

/-- Descriptor bit-bill bound for `RegisteredArithmetic.arithmeticTable`. -/
theorem arithmeticTable_descriptorBitBound_le (w b : ℕ) (hb : 0 < b) :
    descriptorBitBound (RegisteredArithmetic.arithmeticTable w b hb) ≤
      tableBlockBitBill (2 * w) (arithmeticNodeBound w b) (RegisteredArithmetic.outputWidth b) :=
  descriptorBitBound_le_of_nodes_le _ (RegisteredArithmetic.arithmeticTable_nodes_le w b hb)

/-- Descriptor bit-bill bound for `RegisteredCompare.compareTable`. -/
theorem compareTable_descriptorBitBound_le {m w : ℕ} (left right : Fin w → Fin m) :
    descriptorBitBound (RegisteredCompare.compareTable left right) ≤
      tableBlockBitBill m (RegisteredCompare.nodes w) 1 :=
  descriptorBitBound_le_of_nodes_le _
    (Nat.le_of_eq (RegisteredCompare.compareTable_nodes left right))

/-- Descriptor bit-bill bound for `compareTableData`. -/
theorem compareTableData_descriptorBitBound_le {m w L : ℕ}
    (left right : Fin w → Fin m)
    (e : Fin (m + RegisteredCompare.nodes w + 1) ↪ Fin L) :
    Data.descriptorBitBound (compareTableData left right e) ≤
      dataBitBill m (RegisteredCompare.nodes w) 1 L :=
  toData_descriptorBitBound_le_of_bounds (RegisteredCompare.compareTable left right)
    (TableBlock.castEmbedding (RegisteredCompare.compareTable_nodes left right) e)
    (Nat.le_of_eq (RegisteredCompare.compareTable_nodes left right)) (Nat.le_refl L)

/-- Descriptor bit-bill bound for `arithmeticTableData`. -/
theorem arithmeticTableData_descriptorBitBound_le (w b : ℕ) (hb : 0 < b) :
    Data.descriptorBitBound (arithmeticTableData w b hb) ≤
      dataBitBill (2 * w) (arithmeticNodeBound w b)
        (RegisteredArithmetic.outputWidth b) (frameWidthBound w b) :=
  toData_descriptorBitBound_le_of_bounds (RegisteredArithmetic.arithmeticTable w b hb)
    (TableBlock.castEmbedding (RegisteredArithmetic.arithmeticTable_nodes w b hb)
      (RegisteredFrame.sourceEmbedding w b hb))
    (RegisteredArithmetic.arithmeticTable_nodes_le w b hb)
    (frameWidth_le_bound w b hb)

/-- Descriptor bit-bill bound for `chooseTableData`. -/
theorem chooseTableData_descriptorBitBound_le (c p b : ℕ) (hb : 0 < b) (stage : Fin (p + 1)) :
    Data.descriptorBitBound (chooseTableData c p b hb stage) ≤
      dataBitBill (bankWidth c p) (RegisteredScanChooser.nodeCount c p)
        (2 * massWidth c p) (layerWidthBound c p b) :=
  toData_descriptorBitBound_le_of_bounds (RegisteredScanChooser.chooseTable c p stage)
    (TableBlock.castEmbedding (RegisteredScanChooser.chooseTable_nodes c p stage)
      (RegisteredScanLayer.chooseEmbedding c p b hb))
    (Nat.le_of_eq (RegisteredScanChooser.chooseTable_nodes c p stage))
    (layerWidth_le_bound c p b hb)

/-- Descriptor bit-bill bound for `leafArrayTableData`. -/
theorem leafArrayTableData_descriptorBitBound_le {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    Data.descriptorBitBound
      (leafArrayTableData κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio) ≤
      dataBitBill m (leafArrayTableNodeBound preT probT ratioT p k)
        (slots p * (k + 1)) (countFrameWidthBound preT probT ratioT p k b) :=
  toData_descriptorBitBound_le_of_bounds
    (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap) _
    (leafArrayTable_nodes_le κ preT probT ratioT k hB hcap)
    (countFrameWidth_le_bound κ preT pre probT prob ratioT ratio k hB hcap b hb hpre hprob hratio)

/-- Descriptor bit-bill bound for `copyTableData`. -/
theorem copyTableData_descriptorBitBound_le {m R J L : ℕ}
    (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
      dataBitBill (m + R + J) preT.nodes m L :=
  toData_descriptorBitBound_le_of_bounds (GrandDAGScan.copyTable preT) _
    (Nat.le_of_eq (GrandDAGScan.copyTable_nodes preT)) (Nat.le_refl L)

/-- Descriptor bit-bill bound for `clearTableData`. -/
theorem clearTableData_descriptorBitBound_le {m R J L : ℕ}
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (e : GrandDAGWord.Wires m J R pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : General.Matches (WireEnum.fin m) imageT image)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre) :
    Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
      dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J) L :=
  toData_descriptorBitBound_le_of_bounds (GrandDAGScan.blockTable imageT preT) _
    (blockTable_nodes_le imageT preT) (Nat.le_refl L)

/-! ## Part 4: Parameterized Host Scale `U` and Unified Host-Bill / Driver-Budget Endpoint -/

/-- Total descriptor bit-bill `D_prim` of the four primitive tables
`imageT`, `preT`, `probT`, `ratioT`. -/
def primitiveDescriptorBill {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B)) : ℕ :=
  descriptorBitBound imageT +
    descriptorBitBound preT +
    descriptorBitBound probT +
    descriptorBitBound ratioT

/-- Closed-form upper bound on `primitiveDescriptorBill imageT preT probT ratioT`
in terms of `(imageT.nodes, preT.nodes, probT.nodes, ratioT.nodes)` and `(m, B, R, J)`. -/
def primitiveDescriptorBillBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B)) : ℕ :=
  tableBlockBitBill (m + R) imageT.nodes m +
    tableBlockBitBill (m + R + J) preT.nodes (m + 1) +
    tableBlockBitBill R probT.nodes (2 * B) +
    tableBlockBitBill (2 * m) ratioT.nodes (2 * B)

/-- The parameterized host scale
`U = 2 + D_prim + m + R + J + B + k + b + (2 ^ R * 2 ^ J) + (natBits j).length`
matching the analytic `U` parameter of `ordered-scan-depth.md`. -/
def hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) : ℕ :=
  2 + primitiveDescriptorBill imageT preT probT ratioT +
    m + R + J + B + k + b + (2 ^ R * 2 ^ J) + (natBits j).length

/-- Closed-form upper bound on `hostScaleU imageT preT probT ratioT k b j`. -/
def hostScaleUBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) : ℕ :=
  2 + primitiveDescriptorBillBound imageT preT probT ratioT +
    m + R + J + B + k + b + (2 ^ R * 2 ^ J) + (natBits j).length

/-- `primitiveDescriptorBill` is bounded above by `primitiveDescriptorBillBound`. -/
theorem primitiveDescriptorBill_le_bound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B)) :
    primitiveDescriptorBill imageT preT probT ratioT ≤
      primitiveDescriptorBillBound imageT preT probT ratioT := by
  have h1 := descriptorBitBound_le_bitBill imageT
  have h2 := descriptorBitBound_le_bitBill preT
  have h3 := descriptorBitBound_le_bitBill probT
  have h4 := descriptorBitBound_le_bitBill ratioT
  dsimp only [primitiveDescriptorBill, primitiveDescriptorBillBound]
  omega

/-- `hostScaleU` is bounded above by `hostScaleUBound`. -/
theorem hostScaleU_le_bound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    hostScaleU imageT preT probT ratioT k b j ≤
      hostScaleUBound imageT preT probT ratioT k b j := by
  have hp := primitiveDescriptorBill_le_bound imageT preT probT ratioT
  dsimp only [hostScaleU, hostScaleUBound]
  omega

theorem two_le_hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    2 ≤ hostScaleU imageT preT probT ratioT k b j := by
  dsimp only [hostScaleU]
  omega

theorem primitiveDescriptorBill_le_hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    primitiveDescriptorBill imageT preT probT ratioT ≤
      hostScaleU imageT preT probT ratioT k b j := by
  dsimp only [hostScaleU]
  omega

theorem slots_le_hostScaleU {m B R J p : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) (hcap : R + J = p + 1) :
    slots p ≤ hostScaleU imageT preT probT ratioT k b j := by
  rw [← RegisteredScanSourceBank.capacity_eq hcap]
  dsimp only [hostScaleU]
  omega

/-- Unified host descriptor bit-bill, parameterized scale `U`, quantum gate-count, and
classical driver bit-budget endpoint for the table-lowered registered scan pipeline. -/
theorem host_bill_and_driver_budget_endpoint {m B R J p : ℕ} (κ : ℕ)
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
      tr.measurements ≤ j * R) := by
  dsimp only
  let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
  let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
  let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
  have hbud := partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hgate := repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  have hcopy_data :
      Data.descriptorBitBound (copyTableData image preT pre e hpre) ≤
        dataBitBill (m + R + J) preT.nodes m
          (primitiveCleanupWidthBound imageT preT probT ratioT p k b) :=
    (copyTableData_descriptorBitBound_le image preT pre e hpre).trans
      (dataBitBill_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hbud.1)
  have hclear_data :
      Data.descriptorBitBound (clearTableData imageT image preT pre e himage hpre) ≤
        dataBitBill (m + R) (scannerTableNodeBound imageT preT) (m + J)
          (primitiveCleanupWidthBound imageT preT probT ratioT p k b) :=
    (clearTableData_descriptorBitBound_le imageT image preT pre e himage hpre).trans
      (dataBitBill_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hbud.1)
  exact ⟨primitiveDescriptorBill_le_bound imageT preT probT ratioT,
    primitiveDescriptorBill_le_hostScaleU imageT preT probT ratioT k b j,
    hostScaleU_le_bound imageT preT probT ratioT k b j,
    slots_le_hostScaleU imageT preT probT ratioT k b j hcap,
    leafArrayTable_descriptorBitBound_le κ preT probT ratioT k hB hcap,
    copyTable_descriptorBitBound_le preT,
    blockTable_descriptorBitBound_le imageT preT,
    leafArrayTableData_descriptorBitBound_le κ preT pre probT prob ratioT ratio
      k hB hcap b hb hpre hprob hratio,
    hcopy_data,
    hclear_data,
    hbud.1,
    hbud.2.1,
    hbud.2.2.1,
    hbud.2.2.2,
    hgate⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTableHostBill

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace TableBlock
export GrandDAGTableHostBill (tableBits descriptorBitBound
  tableBits_length_le descriptorBitBound_le_bitBill descriptorBitBound_le_of_nodes_le
  toData_descriptorBitBound_le toData_descriptorBitBound_le_of_bounds
  input_descriptorBitBound_le select_descriptorBitBound_le
  push_descriptorBitBound_le splice_descriptorBitBound_le)
end TableBlock

namespace GrandBooleanFiniteData.Data
export GrandDAGTableHostBill.Data (outputsBits physicalBits descriptorBitBound
  outputsBits_length_le physicalBits_length_le descriptorBitBound_le_bitBill)
end GrandBooleanFiniteData.Data

export GrandDAGTableHostBill (addrBitWidth nodeRecordBitBound
  tableBlockBitBill dataBitBill
  addrBitWidth_mono nodeRecordBitBound_mono natList_map_val_length_le
  tableBits_length_le descriptorBitBound_le_bitBill
  tableBlockBitBill_mono descriptorBitBound_le_of_nodes_le
  dataBitBill_mono toData_descriptorBitBound_le toData_descriptorBitBound_le_of_bounds
  input_descriptorBitBound_le select_descriptorBitBound_le
  push_descriptorBitBound_le splice_descriptorBitBound_le
  arithmeticNodeBound frameWidthBound layerWidthBound countFrameWidthBound
  frameWidth_le_bound layerWidth_le_bound countFrameWidth_le_bound
  copyTable_descriptorBitBound_le blockTable_descriptorBitBound_le
  slotTable_descriptorBitBound_le arrayTable_descriptorBitBound_le
  leafArrayTable_descriptorBitBound_le chooseTable_descriptorBitBound_le
  arithmeticTable_descriptorBitBound_le compareTable_descriptorBitBound_le
  compareTableData_descriptorBitBound_le arithmeticTableData_descriptorBitBound_le
  chooseTableData_descriptorBitBound_le leafArrayTableData_descriptorBitBound_le
  copyTableData_descriptorBitBound_le clearTableData_descriptorBitBound_le
  primitiveDescriptorBill primitiveDescriptorBillBound
  hostScaleU hostScaleUBound
  primitiveDescriptorBill_le_bound hostScaleU_le_bound
  two_le_hostScaleU primitiveDescriptorBill_le_hostScaleU slots_le_hostScaleU
  host_bill_and_driver_budget_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTableHostBill
  (addrBitWidth nodeRecordBitBound
   tableBlockBitBill dataBitBill
   addrBitWidth_mono nodeRecordBitBound_mono natList_map_val_length_le
   tableBits_length_le descriptorBitBound_le_bitBill
   tableBlockBitBill_mono descriptorBitBound_le_of_nodes_le
   dataBitBill_mono toData_descriptorBitBound_le toData_descriptorBitBound_le_of_bounds
   input_descriptorBitBound_le select_descriptorBitBound_le
   push_descriptorBitBound_le splice_descriptorBitBound_le
   arithmeticNodeBound frameWidthBound layerWidthBound countFrameWidthBound
   frameWidth_le_bound layerWidth_le_bound countFrameWidth_le_bound
   copyTable_descriptorBitBound_le blockTable_descriptorBitBound_le
   slotTable_descriptorBitBound_le arrayTable_descriptorBitBound_le
   leafArrayTable_descriptorBitBound_le chooseTable_descriptorBitBound_le
   arithmeticTable_descriptorBitBound_le compareTable_descriptorBitBound_le
   compareTableData_descriptorBitBound_le arithmeticTableData_descriptorBitBound_le
   chooseTableData_descriptorBitBound_le leafArrayTableData_descriptorBitBound_le
   copyTableData_descriptorBitBound_le clearTableData_descriptorBitBound_le
   primitiveDescriptorBill primitiveDescriptorBillBound
   hostScaleU hostScaleUBound
   primitiveDescriptorBill_le_bound hostScaleU_le_bound
   two_le_hostScaleU primitiveDescriptorBill_le_hostScaleU slots_le_hostScaleU
   host_bill_and_driver_budget_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
