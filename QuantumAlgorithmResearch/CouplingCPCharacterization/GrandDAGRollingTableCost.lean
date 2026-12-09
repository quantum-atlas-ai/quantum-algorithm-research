import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableHostBill
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! # Rolling-Table Construction Cost Ledger and Polynomial Host-Scale Bounds

Formalizes the rolling-table construction cost model for `TableBlock` combinators,
`GrandBooleanFiniteData.Data` lowering, and the complete registered-scan source
table constructor pipeline, proving:
1. Active record counts `TableBlock.recordCount` and `dataRecordCount`, the
   three-component rolling cost ledger `RollingCost` (`workSteps`, `bitTraffic`,
   `peakLiveBits`), sequential composition `RollingCost.seq` (where work steps
   and bit traffic add while peak live bits take the maximum across rolling banks),
   and the `RollingCost.BoundedBy` calculus (`BoundedBy.refl`, `BoundedBy.mono`,
   `BoundedBy.seq`, `BoundedBy.traffic_le`);
2. Explicit rolling cost ledgers and `BoundedBy` certificates for the primitive
   combinators (`inputRollingCost`, `selectRollingCost`, `pushRollingCost`,
   `spliceRollingCost`, `toDataRollingCost`);
3. Stage rolling costs (`blockTableRollingCost`, `slotTableRollingCost`,
   `arrayTableRollingCost`, `leafArrayTableRollingCost`, `chooseTableRollingCost`,
   `arithmeticTableRollingCost`, `compareTableRollingCost`, `copyTableRollingCost`,
   `clearTableRollingCost`), their sequential composition `fullSourceRollingCost`,
   and closed-form upper bounds `fullSourceStepBound`, `fullSourceWidthBound`,
   and `fullSourceLiveBitBound`;
4. Explicit polynomial domination of `fullSourceStepBound`, `fullSourceWidthBound`,
   `fullSourceLiveBitBound`, and `fullSourceRollingCost` by powers of
   `hostScaleU` and `hostScaleUBound` (`fullSource_bounds_le_poly_hostScaleU`),
   together with the unified rolling-table constructor, host descriptor bit-bill,
   quantum gate-count, and classical driver bit-budget endpoint
   `rolling_table_constructor_and_host_endpoint`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanFiniteSourcePlan RegisteredScanPrimitiveTableBudget
open GrandDAGTableHostBill
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Record Count & Rolling-Table Cost Model -/

/-- Active record count `m + T.nodes + o` of a finite-table block `T : TableBlock m o`,
charging input wire headers, internal topological DAG node records, and output wire-table entries. -/
def TableBlock.recordCount {m o : ℕ} (T : TableBlock m o) : ℕ :=
  m + T.nodes + o

/-- Active record count `m + n + o` of a `GrandBooleanFiniteData.Data m n o L` payload. -/
def dataRecordCount (m n o : ℕ) : ℕ :=
  m + n + o

/-- Three-component cost ledger for a rolling-table construction pass:
- `workSteps`: number of sequential record-level scan/rewrite steps;
- `bitTraffic`: total bit-level read/write/scan traffic across those steps;
- `peakLiveBits`: peak simultaneously live descriptor/table bits in rolling banks. -/
structure RollingCost where
  workSteps : ℕ
  bitTraffic : ℕ
  peakLiveBits : ℕ
  deriving DecidableEq, Repr

namespace RollingCost

/-- Zero rolling cost for an empty pass. -/
def zero : RollingCost :=
  ⟨0, 0, 0⟩

/-- Sequential composition of two rolling-table passes: work steps and bit traffic add,
while peak live bits take the maximum over the two passes (reusing rolling banks). -/
def seq (c₁ c₂ : RollingCost) : RollingCost :=
  ⟨c₁.workSteps + c₂.workSteps,
   c₁.bitTraffic + c₂.bitTraffic,
   max c₁.peakLiveBits c₂.peakLiveBits⟩

/-- Predicate certifying that rolling cost `c` executes in at most `S` record steps,
at most `S * W` bit-level traffic (at record bit-width bound `W`), and at most `L`
peak live bits. -/
def BoundedBy (c : RollingCost) (S W L : ℕ) : Prop :=
  c.workSteps ≤ S ∧ c.bitTraffic ≤ S * W ∧ c.peakLiveBits ≤ L

namespace BoundedBy

theorem refl (S W L : ℕ) :
    BoundedBy ⟨S, S * W, L⟩ S W L :=
  ⟨Nat.le_refl S, Nat.le_refl (S * W), Nat.le_refl L⟩

theorem zero_bounded (S W L : ℕ) :
    BoundedBy RollingCost.zero S W L := by
  dsimp only [BoundedBy, RollingCost.zero]
  omega

theorem mono {c : RollingCost} {S₁ W₁ L₁ S₂ W₂ L₂ : ℕ}
    (h : c.BoundedBy S₁ W₁ L₁) (hS : S₁ ≤ S₂) (hW : W₁ ≤ W₂) (hL : L₁ ≤ L₂) :
    c.BoundedBy S₂ W₂ L₂ := by
  refine ⟨h.1.trans hS, ?_, h.2.2.trans hL⟩
  exact h.2.1.trans (Nat.mul_le_mul hS hW)

theorem seq {c₁ c₂ : RollingCost} {S₁ W₁ L₁ S₂ W₂ L₂ W : ℕ}
    (h₁ : c₁.BoundedBy S₁ W₁ L₁) (h₂ : c₂.BoundedBy S₂ W₂ L₂)
    (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W) :
    (c₁.seq c₂).BoundedBy (S₁ + S₂) W (max L₁ L₂) := by
  refine ⟨Nat.add_le_add h₁.1 h₂.1, ?_, max_le_max h₁.2.2 h₂.2.2⟩
  dsimp only [RollingCost.seq]
  have ht₁ : c₁.bitTraffic ≤ S₁ * W := h₁.2.1.trans (Nat.mul_le_mul_left S₁ hW₁)
  have ht₂ : c₂.bitTraffic ≤ S₂ * W := h₂.2.1.trans (Nat.mul_le_mul_left S₂ hW₂)
  calc c₁.bitTraffic + c₂.bitTraffic
      ≤ S₁ * W + S₂ * W := Nat.add_le_add ht₁ ht₂
    _ = (S₁ + S₂) * W := (Nat.add_mul S₁ S₂ W).symm

theorem seq_same {c₁ c₂ : RollingCost} {S₁ S₂ W L : ℕ}
    (h₁ : c₁.BoundedBy S₁ W L) (h₂ : c₂.BoundedBy S₂ W L) :
    (c₁.seq c₂).BoundedBy (S₁ + S₂) W L := by
  have h := seq h₁ h₂ (Nat.le_refl W) (Nat.le_refl W)
  simpa only [Nat.max_self] using h

theorem traffic_le {c : RollingCost} {S W L : ℕ}
    (h : c.BoundedBy S W L) :
    c.bitTraffic ≤ S * W :=
  h.2.1

end BoundedBy
end RollingCost

export RollingCost (BoundedBy)
namespace BoundedBy
export RollingCost.BoundedBy (refl zero_bounded mono seq seq_same traffic_le)
end BoundedBy

/-! ## Part 2: Primitive Combinator Rolling Costs & Bounds -/

/-- Rolling cost of constructing `TableBlock.input m`. -/
def inputRollingCost (m : ℕ) : RollingCost :=
  let T := TableBlock.input m
  let S := TableBlock.recordCount T
  let W := nodeRecordBitBound (m + T.nodes)
  ⟨S, S * W, descriptorBitBound T⟩

/-- Rolling cost of constructing `T.select f` from `T : TableBlock m o₁` and `f : Fin o₂ → Fin o₁`,
charging `TableBlock.recordCount T` graph-copy steps plus `o₂` full scans of `T` to resolve
each output selector entry, while holding both `T` and `T.select f` in rolling banks. -/
def selectRollingCost {m o₁ o₂ : ℕ}
    (T : TableBlock m o₁) (f : Fin o₂ → Fin o₁) : RollingCost :=
  let T' := T.select f
  let S := TableBlock.recordCount T + o₂ * TableBlock.recordCount T
  let W := nodeRecordBitBound (m + T'.nodes)
  ⟨S, S * W, descriptorBitBound T + descriptorBitBound T'⟩

/-- Rolling cost of constructing `T.push op` from `T : TableBlock m o`, charging sequential
scans over `T` and `T.push op` and holding both tables in rolling banks. -/
def pushRollingCost {m o : ℕ}
    (T : TableBlock m o) (op : GrandDAGBlock.Op (Fin o)) : RollingCost :=
  let T' := T.push op
  let S := TableBlock.recordCount T + TableBlock.recordCount T'
  let W := nodeRecordBitBound (m + T'.nodes)
  ⟨S, S * W, descriptorBitBound T + descriptorBitBound T'⟩

/-- Rolling cost of constructing `T₁.splice T₂ f` from `T₁ : TableBlock m o₁`,
`T₂ : TableBlock d o₂`, and `f : Fin d → Fin o₁`, charging argument freeze scans,
node/output re-indexing scans, and holding `T₁`, `T₂`, and `T₁.splice T₂ f` in rolling banks. -/
def spliceRollingCost {m o₁ d o₂ : ℕ}
    (T₁ : TableBlock m o₁) (T₂ : TableBlock d o₂) (f : Fin d → Fin o₁) : RollingCost :=
  let T' := T₁.splice T₂ f
  let S := TableBlock.recordCount T₁ + d * TableBlock.recordCount T₁ +
    TableBlock.recordCount T₂ * TableBlock.recordCount T₁ + TableBlock.recordCount T'
  let W := nodeRecordBitBound (m + T'.nodes)
  ⟨S, S * W, descriptorBitBound T₁ + descriptorBitBound T₂ + descriptorBitBound T'⟩

/-- Rolling cost of lowering `T : TableBlock m o` into a `GrandBooleanFiniteData.Data` payload,
charging `TableBlock.recordCount T` steps and `descriptorBitBound T + dataBitBill m T.nodes o (30 * T.nodes + o)`
peak live bits. -/
def toDataRollingCost {m o : ℕ} (T : TableBlock m o) : RollingCost :=
  let S := TableBlock.recordCount T
  let W := nodeRecordBitBound (m + T.nodes + (30 * T.nodes + o))
  ⟨S, S * W, descriptorBitBound T + dataBitBill m T.nodes o (30 * T.nodes + o)⟩

theorem inputRollingCost_bounded (m : ℕ) :
    (inputRollingCost m).BoundedBy
      (2 * m) (nodeRecordBitBound m) (tableBlockBitBill m 0 m) := by
  have hnodes : (TableBlock.input m).nodes = 0 := TableBlock.input_nodes m
  have hrec : TableBlock.recordCount (TableBlock.input m) = 2 * m := by
    dsimp only [TableBlock.recordCount]
    omega
  have hdesc := input_descriptorBitBound_le m
  refine ⟨?_, ?_, hdesc⟩
  · dsimp only [inputRollingCost]
    omega
  · dsimp only [inputRollingCost]
    rw [hrec, hnodes, Nat.add_zero]

theorem selectRollingCost_bounded {m o₁ o₂ : ℕ}
    (T : TableBlock m o₁) (f : Fin o₂ → Fin o₁) :
    (selectRollingCost T f).BoundedBy
      (TableBlock.recordCount T + o₂ * TableBlock.recordCount T)
      (nodeRecordBitBound (m + T.nodes))
      (tableBlockBitBill m T.nodes o₁ + tableBlockBitBill m T.nodes o₂) := by
  have hnodes : (T.select f).nodes = T.nodes := TableBlock.select_nodes T f
  have hd₁ := descriptorBitBound_le_bitBill T
  have hd₂ := select_descriptorBitBound_le T f
  refine ⟨Nat.le_refl _, ?_, Nat.add_le_add hd₁ hd₂⟩
  dsimp only [selectRollingCost]
  rw [hnodes]

theorem pushRollingCost_bounded {m o : ℕ}
    (T : TableBlock m o) (op : GrandDAGBlock.Op (Fin o)) :
    (pushRollingCost T op).BoundedBy
      (TableBlock.recordCount T + (m + (T.nodes + 1) + (o + 1)))
      (nodeRecordBitBound (m + (T.nodes + 1)))
      (tableBlockBitBill m T.nodes o + tableBlockBitBill m (T.nodes + 1) (o + 1)) := by
  have hnodes : (T.push op).nodes = T.nodes + 1 := TableBlock.push_nodes T op
  have hd₁ := descriptorBitBound_le_bitBill T
  have hd₂ := push_descriptorBitBound_le T op
  refine ⟨?_, ?_, Nat.add_le_add hd₁ hd₂⟩
  · dsimp only [pushRollingCost, TableBlock.recordCount]
    rw [hnodes]
  · dsimp only [pushRollingCost, TableBlock.recordCount]
    rw [hnodes]

theorem spliceRollingCost_bounded {m o₁ d o₂ : ℕ}
    (T₁ : TableBlock m o₁) (T₂ : TableBlock d o₂) (f : Fin d → Fin o₁) :
    (spliceRollingCost T₁ T₂ f).BoundedBy
      (TableBlock.recordCount T₁ + d * TableBlock.recordCount T₁ +
        TableBlock.recordCount T₂ * TableBlock.recordCount T₁ +
        (m + (T₁.nodes + T₂.nodes) + (o₁ + o₂)))
      (nodeRecordBitBound (m + (T₁.nodes + T₂.nodes)))
      (tableBlockBitBill m T₁.nodes o₁ + tableBlockBitBill d T₂.nodes o₂ +
        tableBlockBitBill m (T₁.nodes + T₂.nodes) (o₁ + o₂)) := by
  have hnodes : (T₁.splice T₂ f).nodes = T₁.nodes + T₂.nodes :=
    TableBlock.splice_nodes T₁ T₂ f
  have hd₁ := descriptorBitBound_le_bitBill T₁
  have hd₂ := descriptorBitBound_le_bitBill T₂
  have hd₃ := splice_descriptorBitBound_le T₁ T₂ f
  refine ⟨?_, ?_, by dsimp only [spliceRollingCost]; omega⟩
  · dsimp only [spliceRollingCost, TableBlock.recordCount]
    rw [hnodes]
  · dsimp only [spliceRollingCost, TableBlock.recordCount]
    rw [hnodes]

theorem toDataRollingCost_bounded {m o : ℕ} (T : TableBlock m o) :
    (toDataRollingCost T).BoundedBy
      (TableBlock.recordCount T)
      (nodeRecordBitBound (m + T.nodes + (30 * T.nodes + o)))
      (tableBlockBitBill m T.nodes o + dataBitBill m T.nodes o (30 * T.nodes + o)) := by
  have hd := descriptorBitBound_le_bitBill T
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
  dsimp only [toDataRollingCost]
  omega

/-! ## Part 3: Composite Stage & Full Source-Constructor Rolling Costs -/

/-- Rolling cost record for the scanner `blockTable` stage (`GrandDAGScan.blockTable`). -/
def blockTableRollingCost {b R J : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) : RollingCost :=
  let m_in := b + R
  let n := scannerTableNodeBound imageT preT
  let o := b + J
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n)
  let L := tableBlockBitBill m_in n o
  ⟨S, S * W, L⟩

/-- Rolling cost record for a single count-slot table stage (`GrandDAGCounts.slotTable`). -/
def slotTableRollingCost {b B R J : ℕ}
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) : RollingCost :=
  let m_in := b
  let n := slotTableNodeBound preT probT ratioT k
  let o := k + 1
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n)
  let L := tableBlockBitBill m_in n o
  ⟨S, S * W, L⟩

/-- Rolling cost record for the full count-array table stage (`GrandDAGCounts.arrayTable`). -/
def arrayTableRollingCost {b B R J : ℕ}
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) : RollingCost :=
  let m_in := b
  let n := 1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k
  let o := GrandDAGCounts.OutputWidth R J k
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n)
  let L := tableBlockBitBill m_in n o
  ⟨S, S * W, L⟩

/-- Rolling cost record for the leaf-array table and `toData` lowering stage
(`RegisteredScanSourceBank.leafArrayTable` / `leafArrayTableData`). -/
def leafArrayTableRollingCost {m B R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) : RollingCost :=
  let m_in := m
  let n := 1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k
  let o := GrandDAGCounts.OutputWidth R J k
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Rolling cost record for the chooser table and `toData` lowering stage
(`RegisteredScanChooser.chooseTable` / `chooseTableData`). -/
def chooseTableRollingCost (c p : ℕ) : RollingCost :=
  let m_in := bankWidth c p
  let n := RegisteredScanChooser.nodeCount c p
  let o := 2 * massWidth c p
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Rolling cost record for the two-root RR arithmetic table and `toData` lowering stage
(`RegisteredArithmetic.arithmeticTable` / `arithmeticTableData`). -/
def arithmeticTableRollingCost (w b : ℕ) : RollingCost :=
  let m_in := 2 * w
  let n := arithmeticNodeBound w b
  let o := RegisteredArithmetic.outputWidth b
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Rolling cost record for the RR comparator table and `toData` lowering stage
(`RegisteredCompare.compareTable` / `compareTableData`). -/
def compareTableRollingCost (m w : ℕ) : RollingCost :=
  let m_in := m
  let n := RegisteredCompare.nodes w
  let o := 1
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Rolling cost record for the preimage copy table and `toData` lowering stage
(`GrandDAGScan.copyTable` / `copyTableData`). -/
def copyTableRollingCost {m R J : ℕ}
    (preT : TableBlock (m + R + J) (m + 1)) : RollingCost :=
  let m_in := m + R + J
  let n := preT.nodes
  let o := m
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Rolling cost record for the scanner clear table and `toData` lowering stage
(`clearTableData`). -/
def clearTableRollingCost {m R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1)) : RollingCost :=
  let m_in := m + R
  let n := scannerTableNodeBound imageT preT
  let o := m + J
  let L_phys := 30 * n + o
  let S := dataRecordCount m_in n o
  let W := nodeRecordBitBound (m_in + n + L_phys)
  let L := tableBlockBitBill m_in n o + dataBitBill m_in n o L_phys
  ⟨S, S * W, L⟩

/-- Sequential composition of all stage rolling costs across the registered-scan
table constructor pipeline. -/
def fullSourceRollingCost {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) : RollingCost :=
  let wMass := massWidth (k + 1) (R + J)
  ((((((((slotTableRollingCost preT probT ratioT k).seq
    (arrayTableRollingCost preT probT ratioT k)).seq
    (leafArrayTableRollingCost preT probT ratioT k)).seq
    (chooseTableRollingCost (k + 1) (R + J))).seq
    (arithmeticTableRollingCost wMass b)).seq
    (compareTableRollingCost (2 * wMass) wMass)).seq
    (copyTableRollingCost preT)).seq
    (blockTableRollingCost imageT preT)).seq
    (clearTableRollingCost imageT preT)

/-- Closed-form upper bound on `(fullSourceRollingCost imageT preT probT ratioT k b).workSteps`
in terms of `(m, R, J, B, k, b, imageT.nodes, preT.nodes, probT.nodes, ratioT.nodes)`. -/
def fullSourceStepBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) : ℕ :=
  let nSlot := slotTableNodeBound preT probT ratioT k
  let nArr := 1 + (2 ^ R * 2 ^ J) * nSlot
  let oArr := GrandDAGCounts.OutputWidth R J k
  let wMass := massWidth (k + 1) (R + J)
  let nScan := scannerTableNodeBound imageT preT
  dataRecordCount m nSlot (k + 1) +
    dataRecordCount m nArr oArr +
    dataRecordCount m nArr oArr +
    dataRecordCount (bankWidth (k + 1) (R + J))
      (RegisteredScanChooser.nodeCount (k + 1) (R + J)) (2 * wMass) +
    dataRecordCount (2 * wMass) (arithmeticNodeBound wMass b)
      (RegisteredArithmetic.outputWidth b) +
    dataRecordCount (2 * wMass) (RegisteredCompare.nodes wMass) 1 +
    dataRecordCount (m + R + J) preT.nodes m +
    dataRecordCount (m + R) nScan (m + J) +
    dataRecordCount (m + R) nScan (m + J)

/-- Closed-form upper bound on the record bit-width across all stages of
`fullSourceRollingCost imageT preT probT ratioT k b`. -/
def fullSourceWidthBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) : ℕ :=
  nodeRecordBitBound (32 * fullSourceStepBound imageT preT probT ratioT k b)

/-- Closed-form upper bound on `(fullSourceRollingCost imageT preT probT ratioT k b).peakLiveBits`
in terms of `(m, R, J, B, k, b, imageT.nodes, preT.nodes, probT.nodes, ratioT.nodes)`. -/
def fullSourceLiveBitBound {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) : ℕ :=
  let M := 32 * fullSourceStepBound imageT preT probT ratioT k b
  tableBlockBitBill M M M + dataBitBill M M M M

/-! ## Part 4: Main Rolling-Cost & Host-Scale Polynomial Theorems -/

private theorem pureStage_bounded {m n o M : ℕ} (hM : dataRecordCount m n o ≤ M) :
    (⟨dataRecordCount m n o,
      dataRecordCount m n o * nodeRecordBitBound (m + n),
      tableBlockBitBill m n o⟩ : RollingCost).BoundedBy
      (dataRecordCount m n o)
      (nodeRecordBitBound (32 * M))
      (tableBlockBitBill (32 * M) (32 * M) (32 * M) +
        dataBitBill (32 * M) (32 * M) (32 * M) (32 * M)) := by
  have hm : m ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have hn : n ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have ho : o ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have hW := nodeRecordBitBound_mono (show m + n ≤ 32 * M by dsimp [dataRecordCount] at hM; omega)
  have hB := tableBlockBitBill_mono hm hn ho
  exact (BoundedBy.refl (dataRecordCount m n o) (nodeRecordBitBound (m + n))
    (tableBlockBitBill m n o)).mono (Nat.le_refl _) hW (by omega)

private theorem dataStage_bounded {m n o M : ℕ} (hM : dataRecordCount m n o ≤ M) :
    (⟨dataRecordCount m n o,
      dataRecordCount m n o * nodeRecordBitBound (m + n + (30 * n + o)),
      tableBlockBitBill m n o + dataBitBill m n o (30 * n + o)⟩ : RollingCost).BoundedBy
      (dataRecordCount m n o)
      (nodeRecordBitBound (32 * M))
      (tableBlockBitBill (32 * M) (32 * M) (32 * M) +
        dataBitBill (32 * M) (32 * M) (32 * M) (32 * M)) := by
  have hm : m ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have hn : n ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have ho : o ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have hL : 30 * n + o ≤ 32 * M := by dsimp [dataRecordCount] at hM; omega
  have hW := nodeRecordBitBound_mono
    (show m + n + (30 * n + o) ≤ 32 * M by dsimp [dataRecordCount] at hM; omega)
  have hB₁ := tableBlockBitBill_mono hm hn ho
  have hB₂ := dataBitBill_mono hm hn ho hL
  exact (BoundedBy.refl (dataRecordCount m n o)
    (nodeRecordBitBound (m + n + (30 * n + o)))
    (tableBlockBitBill m n o + dataBitBill m n o (30 * n + o))).mono
    (Nat.le_refl _) hW (Nat.add_le_add hB₁ hB₂)

/-- `fullSourceRollingCost` is bounded by `(fullSourceStepBound, fullSourceWidthBound, fullSourceLiveBitBound)`. -/
theorem fullSourceRollingCost_bounded {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) :
    (fullSourceRollingCost imageT preT probT ratioT k b).BoundedBy
      (fullSourceStepBound imageT preT probT ratioT k b)
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) := by
  set S := fullSourceStepBound imageT preT probT ratioT k b
  have h1 : (slotTableRollingCost preT probT ratioT k).BoundedBy
      (dataRecordCount m (slotTableNodeBound preT probT ratioT k) (k + 1))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    pureStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h2 : (arrayTableRollingCost preT probT ratioT k).BoundedBy
      (dataRecordCount m (1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k)
        (GrandDAGCounts.OutputWidth R J k))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    pureStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h3 : (leafArrayTableRollingCost preT probT ratioT k).BoundedBy
      (dataRecordCount m (1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k)
        (GrandDAGCounts.OutputWidth R J k))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h4 : (chooseTableRollingCost (k + 1) (R + J)).BoundedBy
      (dataRecordCount (bankWidth (k + 1) (R + J))
        (RegisteredScanChooser.nodeCount (k + 1) (R + J))
        (2 * massWidth (k + 1) (R + J)))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h5 : (arithmeticTableRollingCost (massWidth (k + 1) (R + J)) b).BoundedBy
      (dataRecordCount (2 * massWidth (k + 1) (R + J))
        (arithmeticNodeBound (massWidth (k + 1) (R + J)) b)
        (RegisteredArithmetic.outputWidth b))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h6 : (compareTableRollingCost (2 * massWidth (k + 1) (R + J))
      (massWidth (k + 1) (R + J))).BoundedBy
      (dataRecordCount (2 * massWidth (k + 1) (R + J))
        (RegisteredCompare.nodes (massWidth (k + 1) (R + J))) 1)
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h7 : (copyTableRollingCost preT).BoundedBy
      (dataRecordCount (m + R + J) preT.nodes m)
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h8 : (blockTableRollingCost imageT preT).BoundedBy
      (dataRecordCount (m + R) (scannerTableNodeBound imageT preT) (m + J))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    pureStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  have h9 : (clearTableRollingCost imageT preT).BoundedBy
      (dataRecordCount (m + R) (scannerTableNodeBound imageT preT) (m + J))
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) :=
    dataStage_bounded (by dsimp [S, fullSourceStepBound]; omega)
  exact (((((((h1.seq_same h2).seq_same h3).seq_same h4).seq_same h5).seq_same h6).seq_same h7).seq_same h8).seq_same h9

/-- Total bit-level traffic of `fullSourceRollingCost` is bounded by
`fullSourceStepBound * fullSourceWidthBound`. -/
theorem fullSourceRollingCost_traffic_le {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b : ℕ) :
    (fullSourceRollingCost imageT preT probT ratioT k b).bitTraffic ≤
      fullSourceStepBound imageT preT probT ratioT k b *
        fullSourceWidthBound imageT preT probT ratioT k b :=
  (fullSourceRollingCost_bounded imageT preT probT ratioT k b).traffic_le

theorem natBits_length_le (w : ℕ) : (natBits w).length ≤ 2 * w + 1 := by
  have h1 : w.bits.length ≤ w := by
    rw [Nat.size_eq_bits_len]
    induction w using Nat.binaryRec with
    | zero => simp
    | bit b n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · cases b <;> simp
      · rw [Nat.size_bit (by cases b <;> simp [hn]), Nat.bit_val]
        cases b <;> omega
  rw [natBits_length]
  omega

theorem nodeRecordBitBound_le_linear (w : ℕ) :
    nodeRecordBitBound w ≤ 4 * w + 9 := by
  have h := natBits_length_le w
  dsimp only [nodeRecordBitBound, addrBitWidth]
  omega

theorem tableBlockBitBill_le_quad {m n o M : ℕ}
    (hm : m ≤ M) (hn : n ≤ M) (ho : o ≤ M) :
    tableBlockBitBill m n o ≤ 12 * M ^ 2 + 17 * M + 4 := by
  have hm_b := (RegisteredScanDriverLoopStorage.field_mono hm).trans (natBits_length_le M)
  have hn_b := (RegisteredScanDriverLoopStorage.field_mono hn).trans (natBits_length_le M)
  have ho_b := (RegisteredScanDriverLoopStorage.field_mono ho).trans (natBits_length_le M)
  have hmn : m + n ≤ 2 * M := by omega
  have hmn_b := (RegisteredScanDriverLoopStorage.field_mono hmn).trans (natBits_length_le (2 * M))
  have hmul1 : n * (7 + 2 * (natBits (m + n)).length) ≤ M * (8 * M + 9) :=
    Nat.mul_le_mul hn (by omega)
  have hmul2 : o * (1 + (natBits (m + n)).length) ≤ M * (4 * M + 2) :=
    Nat.mul_le_mul ho (by omega)
  have hring : M * (8 * M + 9) + M * (4 * M + 2) = 12 * M ^ 2 + 11 * M := by ring
  dsimp only [tableBlockBitBill]
  omega

theorem dataBitBill_le_quad {m n o L M : ℕ}
    (hm : m ≤ M) (hn : n ≤ M) (ho : o ≤ M) (hL : L ≤ M) :
    dataBitBill m n o L ≤ 18 * M ^ 2 + 25 * M + 6 := by
  have hm_b := (RegisteredScanDriverLoopStorage.field_mono hm).trans (natBits_length_le M)
  have hn_b := (RegisteredScanDriverLoopStorage.field_mono hn).trans (natBits_length_le M)
  have ho_b := (RegisteredScanDriverLoopStorage.field_mono ho).trans (natBits_length_le M)
  have hL_b := (RegisteredScanDriverLoopStorage.field_mono hL).trans (natBits_length_le M)
  have hmn : m + n ≤ 2 * M := by omega
  have hmn_b := (RegisteredScanDriverLoopStorage.field_mono hmn).trans (natBits_length_le (2 * M))
  have hmul1 : n * (7 + 2 * (natBits (m + n)).length) ≤ M * (8 * M + 9) :=
    Nat.mul_le_mul hn (by omega)
  have hmul2 : o * (1 + (natBits (m + n)).length) ≤ M * (4 * M + 2) :=
    Nat.mul_le_mul ho (by omega)
  have hmul3 : (m + n + o) * (1 + (natBits L).length) ≤ (3 * M) * (2 * M + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hring : M * (8 * M + 9) + M * (4 * M + 2) + (3 * M) * (2 * M + 2) = 18 * M ^ 2 + 17 * M := by ring
  dsimp only [dataBitBill]
  omega

theorem nodes_le_descriptorBitBound {m o : ℕ} (t : TableBlock m o) :
    t.nodes ≤ descriptorBitBound t := by
  have h : t.nodes * 1 ≤ t.nodes * nodeRecordBitBound (m + t.nodes) :=
    Nat.mul_le_mul_left t.nodes (by dsimp [nodeRecordBitBound]; omega)
  dsimp only [descriptorBitBound]
  omega

private theorem slots_add_eq (R J : ℕ) :
    slots (R + J) = 2 * (2 ^ R * 2 ^ J) := by
  dsimp only [slots]
  rw [Nat.pow_succ, Nat.pow_add]
  ring

private theorem pow_J_le_mul_pow (R J : ℕ) :
    2 ^ J ≤ 2 ^ R * 2 ^ J := by
  have hR : 1 ≤ 2 ^ R := Nat.one_le_two_pow
  calc 2 ^ J = 1 * 2 ^ J := (Nat.one_mul _).symm
    _ ≤ 2 ^ R * 2 ^ J := Nat.mul_le_mul_right (2 ^ J) hR

private theorem pow_step_le {U : ℕ} (hU : 2 ≤ U) :
    U ≤ U ^ 2 ∧ U ^ 2 ≤ U ^ 3 ∧ U ^ 3 ≤ U ^ 4 ∧ U ^ 4 ≤ U ^ 8 := by
  have h1 : U * 1 ≤ U * U := Nat.mul_le_mul_left U (by omega)
  have h2 : U ^ 2 * 1 ≤ U ^ 2 * U := Nat.mul_le_mul_left (U ^ 2) (by omega)
  have h3 : U ^ 3 * 1 ≤ U ^ 3 * U := Nat.mul_le_mul_left (U ^ 3) (by omega)
  have h4pos : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U (by omega)
  have h4 : U ^ 4 * 1 ≤ U ^ 4 * U ^ 4 := Nat.mul_le_mul_left (U ^ 4) h4pos
  refine ⟨by linarith [show U ^ 2 = U * U by ring],
    by linarith [show U ^ 3 = U ^ 2 * U by ring],
    by linarith [show U ^ 4 = U ^ 3 * U by ring],
    by linarith [show U ^ 8 = U ^ 4 * U ^ 4 by ring]⟩

theorem slotTableNodeBound_le_hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    slotTableNodeBound preT probT ratioT k ≤
      300 * (hostScaleU imageT preT probT ratioT k b j) ^ 2 := by
  set U := hostScaleU imageT preT probT ratioT k b j
  have hpre : preT.nodes ≤ U := (nodes_le_descriptorBitBound preT).trans
    (by dsimp [U, hostScaleU, primitiveDescriptorBill]; omega)
  have hprob : probT.nodes ≤ U := (nodes_le_descriptorBitBound probT).trans
    (by dsimp [U, hostScaleU, primitiveDescriptorBill]; omega)
  have hratio : ratioT.nodes ≤ U := (nodes_le_descriptorBitBound ratioT).trans
    (by dsimp [U, hostScaleU, primitiveDescriptorBill]; omega)
  have hm : m ≤ U := by dsimp [U, hostScaleU]; omega
  have hB : B ≤ U := by dsimp [U, hostScaleU]; omega
  have hk : k ≤ U := by dsimp [U, hostScaleU]; omega
  have hU : 2 ≤ U := two_le_hostScaleU imageT preT probT ratioT k b j
  have hpow := pow_step_le hU
  have hB2 : B ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hB 2
  have hk2B : (k + 2 * B) ^ 2 ≤ 9 * U ^ 2 := by
    have h1 : k + 2 * B ≤ 3 * U := by omega
    calc (k + 2 * B) ^ 2 ≤ (3 * U) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 9 * U ^ 2 := by ring
  dsimp only [slotTableNodeBound]
  omega

theorem fullSourceStepBound_le_hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    fullSourceStepBound imageT preT probT ratioT k b ≤
      20000 * (hostScaleU imageT preT probT ratioT k b j) ^ 4 := by
  set U := hostScaleU imageT preT probT ratioT k b j
  have hU : 2 ≤ U := two_le_hostScaleU imageT preT probT ratioT k b j
  have hpow := pow_step_le hU
  have himg : imageT.nodes ≤ U := (nodes_le_descriptorBitBound imageT).trans
    (by dsimp [U, hostScaleU, primitiveDescriptorBill]; omega)
  have hpre : preT.nodes ≤ U := (nodes_le_descriptorBitBound preT).trans
    (by dsimp [U, hostScaleU, primitiveDescriptorBill]; omega)
  have hm : m ≤ U := by dsimp [U, hostScaleU]; omega
  have hR : R ≤ U := by dsimp [U, hostScaleU]; omega
  have hJ : J ≤ U := by dsimp [U, hostScaleU]; omega
  have hk : k ≤ U := by dsimp [U, hostScaleU]; omega
  have hb : b ≤ U := by dsimp [U, hostScaleU]; omega
  have hS : 2 ^ R * 2 ^ J ≤ U := by dsimp [U, hostScaleU]; omega
  have hJpow : 2 ^ J ≤ U := (pow_J_le_mul_pow R J).trans hS
  have hslot : slotTableNodeBound preT probT ratioT k ≤ 300 * U ^ 2 :=
    slotTableNodeBound_le_hostScaleU imageT preT probT ratioT k b j
  have harr : 1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k ≤ 301 * U ^ 3 := by
    have hmul : (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k ≤ U * (300 * U ^ 2) :=
      Nat.mul_le_mul hS hslot
    have hring : U * (300 * U ^ 2) = 300 * U ^ 3 := by ring
    omega
  have hoArr : GrandDAGCounts.OutputWidth R J k ≤ 2 * U ^ 2 := by
    dsimp only [GrandDAGCounts.OutputWidth]
    rw [← Nat.mul_assoc]
    have hmul : (2 ^ R * 2 ^ J) * (k + 1) ≤ U * (2 * U) := Nat.mul_le_mul hS (by omega)
    have hring : U * (2 * U) = 2 * U ^ 2 := by ring
    omega
  have hwMass : massWidth (k + 1) (R + J) ≤ 4 * U := by
    dsimp only [massWidth]; omega
  have hslotsRJ : slots (R + J) ≤ 2 * U := by
    rw [slots_add_eq]; omega
  have hbank : bankWidth (k + 1) (R + J) ≤ 6 * U ^ 2 := by
    dsimp only [bankWidth]
    have hmul : slots (R + J) * (k + 1) ≤ (2 * U) * (2 * U) := Nat.mul_le_mul hslotsRJ (by omega)
    have hring : (2 * U) * (2 * U) = 4 * U ^ 2 := by ring
    omega
  have hchoose : RegisteredScanChooser.nodeCount (k + 1) (R + J) ≤ 220 * U ^ 2 := by
    dsimp only [RegisteredScanChooser.nodeCount]
    have hmul : slots (R + J) * (16 * massWidth (k + 1) (R + J) + 3 * (R + J + 1)) ≤
        (2 * U) * (73 * U) := Nat.mul_le_mul hslotsRJ (by omega)
    have hring : (2 * U) * (73 * U) = 146 * U ^ 2 := by ring
    omega
  have harith : arithmeticNodeBound (massWidth (k + 1) (R + J)) b ≤ 17000 * U ^ 3 := by
    dsimp only [arithmeticNodeBound]
    have hwb : massWidth (k + 1) (R + J) + b + 3 ≤ 8 * U := by omega
    have hsq : (massWidth (k + 1) (R + J) + b + 3) ^ 2 ≤ 64 * U ^ 2 := by
      calc (massWidth (k + 1) (R + J) + b + 3) ^ 2 ≤ (8 * U) ^ 2 := Nat.pow_le_pow_left hwb 2
        _ = 64 * U ^ 2 := by ring
    have hmul : 256 * b * (massWidth (k + 1) (R + J) + b + 3) ^ 2 ≤ (256 * U) * (64 * U ^ 2) :=
      Nat.mul_le_mul (by omega) hsq
    have hring : (256 * U) * (64 * U ^ 2) = 16384 * U ^ 3 := by ring
    omega
  have houtArith : RegisteredArithmetic.outputWidth b ≤ 7 * U := by
    dsimp only [RegisteredArithmetic.outputWidth]; omega
  have hcmp : RegisteredCompare.nodes (massWidth (k + 1) (R + J)) ≤ 42 * U := by
    dsimp only [RegisteredCompare.nodes]; omega
  have hscan : scannerTableNodeBound imageT preT ≤ 11 * U ^ 2 := by
    dsimp only [scannerTableNodeBound]
    have hmul : 2 ^ J * (preT.nodes + 3 * m + 4 + 3 * J) ≤ U * (9 * U) :=
      Nat.mul_le_mul hJpow (by omega)
    have hring : U * (9 * U) = 9 * U ^ 2 := by ring
    omega
  dsimp only [fullSourceStepBound, dataRecordCount]
  omega

/-- Explicit polynomial domination of `fullSourceStepBound`, `fullSourceWidthBound`,
`fullSourceLiveBitBound`, and `fullSourceRollingCost` (`workSteps`, `bitTraffic`,
`peakLiveBits`) by powers of `hostScaleU` and `hostScaleUBound`. -/
theorem fullSource_bounds_le_poly_hostScaleU {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    let U := hostScaleU imageT preT probT ratioT k b j
    let U_bound := hostScaleUBound imageT preT probT ratioT k b j
    let c := fullSourceRollingCost imageT preT probT ratioT k b
    fullSourceStepBound imageT preT probT ratioT k b ≤ 20000 * U ^ 4 ∧
    fullSourceWidthBound imageT preT probT ratioT k b ≤ 2560010 * U ^ 4 ∧
    fullSourceLiveBitBound imageT preT probT ratioT k b ≤ 12300000000000 * U ^ 8 ∧
    c.workSteps ≤ 20000 * U ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U ^ 8 ∧
    c.workSteps ≤ 20000 * U_bound ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U_bound ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U_bound ^ 8 := by
  dsimp only
  set U := hostScaleU imageT preT probT ratioT k b j
  set U_bound := hostScaleUBound imageT preT probT ratioT k b j
  have hU : 2 ≤ U := two_le_hostScaleU imageT preT probT ratioT k b j
  have hU4_pos : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U (by omega)
  have hU8_pos : 1 ≤ U ^ 8 := Nat.one_le_pow 8 U (by omega)
  have hpow := pow_step_le hU
  have hS : fullSourceStepBound imageT preT probT ratioT k b ≤ 20000 * U ^ 4 :=
    fullSourceStepBound_le_hostScaleU imageT preT probT ratioT k b j
  have hW : fullSourceWidthBound imageT preT probT ratioT k b ≤ 2560010 * U ^ 4 := by
    have hlin := nodeRecordBitBound_le_linear
      (32 * fullSourceStepBound imageT preT probT ratioT k b)
    dsimp only [fullSourceWidthBound]
    omega
  have hL : fullSourceLiveBitBound imageT preT probT ratioT k b ≤ 12300000000000 * U ^ 8 := by
    dsimp only [fullSourceLiveBitBound]
    have htb := tableBlockBitBill_le_quad
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
    have hdb := dataBitBill_le_quad
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
      (Nat.le_refl (32 * fullSourceStepBound imageT preT probT ratioT k b))
    have hM : 32 * fullSourceStepBound imageT preT probT ratioT k b ≤ 640000 * U ^ 4 := by omega
    have hM2 : (32 * fullSourceStepBound imageT preT probT ratioT k b) ^ 2 ≤ 409600000000 * U ^ 8 := by
      calc (32 * fullSourceStepBound imageT preT probT ratioT k b) ^ 2
          ≤ (640000 * U ^ 4) ^ 2 := Nat.pow_le_pow_left hM 2
        _ = 409600000000 * U ^ 8 := by ring
    omega
  have hbounded := fullSourceRollingCost_bounded imageT preT probT ratioT k b
  have htraffic :
      (fullSourceRollingCost imageT preT probT ratioT k b).bitTraffic ≤ 51200200000 * U ^ 8 := by
    have ht := hbounded.traffic_le
    have hmul : fullSourceStepBound imageT preT probT ratioT k b *
        fullSourceWidthBound imageT preT probT ratioT k b ≤
        (20000 * U ^ 4) * (2560010 * U ^ 4) := Nat.mul_le_mul hS hW
    have hring : (20000 * U ^ 4) * (2560010 * U ^ 4) = 51200200000 * U ^ 8 := by ring
    omega
  have hU_le : U ≤ U_bound := hostScaleU_le_bound imageT preT probT ratioT k b j
  have hU4_le : U ^ 4 ≤ U_bound ^ 4 := Nat.pow_le_pow_left hU_le 4
  have hU8_le : U ^ 8 ≤ U_bound ^ 8 := Nat.pow_le_pow_left hU_le 8
  refine ⟨hS, hW, hL, hbounded.1.trans hS, htraffic, hbounded.2.2.trans hL, ?_, ?_, ?_⟩
  · exact (hbounded.1.trans hS).trans (Nat.mul_le_mul_left 20000 hU4_le)
  · exact htraffic.trans (Nat.mul_le_mul_left 51200200000 hU8_le)
  · exact (hbounded.2.2.trans hL).trans (Nat.mul_le_mul_left 12300000000000 hU8_le)

/-- Unified rolling-table constructor, host scale `U`, descriptor bit-bill, quantum
gate-count, and classical driver bit-budget endpoint. -/
theorem rolling_table_constructor_and_host_endpoint {m B R J p : ℕ} (κ : ℕ)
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
    let U := hostScaleU imageT preT probT ratioT k b j
    let c := fullSourceRollingCost imageT preT probT ratioT k b
    c.BoundedBy
      (fullSourceStepBound imageT preT probT ratioT k b)
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) ∧
    c.workSteps ≤ 20000 * U ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U ^ 8 ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤
      primitiveDescriptorBillBound imageT preT probT ratioT ∧
    primitiveDescriptorBill imageT preT probT ratioT ≤ U ∧
    U ≤ hostScaleUBound imageT preT probT ratioT k b j ∧
    slots p ≤ U ∧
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
  have hrc := fullSourceRollingCost_bounded imageT preT probT ratioT k b
  have hpoly := fullSource_bounds_le_poly_hostScaleU imageT preT probT ratioT k b j
  have hhost := host_bill_and_driver_budget_endpoint κ imageT image preT pre probT prob
    ratioT ratio k hB hcap b hb himage hpre hprob hratio j
  exact ⟨hrc,
    hpoly.2.2.2.1,
    hpoly.2.2.2.2.1,
    hpoly.2.2.2.2.2.1,
    hhost.1,
    hhost.2.1,
    hhost.2.2.1,
    hhost.2.2.2.1,
    hhost.2.2.2.2.2.2.2.2.2.2.1,
    hhost.2.2.2.2.2.2.2.2.2.2.2.1,
    hhost.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hhost.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hhost.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace TableBlock
export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost.TableBlock (recordCount)
end TableBlock

namespace BoundedBy
export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost.RollingCost.BoundedBy
  (refl zero_bounded mono seq seq_same traffic_le)
end BoundedBy

export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
  (dataRecordCount RollingCost BoundedBy
   inputRollingCost selectRollingCost pushRollingCost spliceRollingCost toDataRollingCost
   inputRollingCost_bounded selectRollingCost_bounded pushRollingCost_bounded
   spliceRollingCost_bounded toDataRollingCost_bounded
   blockTableRollingCost slotTableRollingCost arrayTableRollingCost leafArrayTableRollingCost
   chooseTableRollingCost arithmeticTableRollingCost compareTableRollingCost
   copyTableRollingCost clearTableRollingCost fullSourceRollingCost
   fullSourceStepBound fullSourceWidthBound fullSourceLiveBitBound
   fullSourceRollingCost_bounded fullSourceRollingCost_traffic_le
   natBits_length_le nodeRecordBitBound_le_linear
   tableBlockBitBill_le_quad dataBitBill_le_quad nodes_le_descriptorBitBound
   slotTableNodeBound_le_hostScaleU fullSourceStepBound_le_hostScaleU
   fullSource_bounds_le_poly_hostScaleU rolling_table_constructor_and_host_endpoint)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
namespace BoundedBy
export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost.RollingCost.BoundedBy
  (refl zero_bounded mono seq seq_same traffic_le)
end BoundedBy

export QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
  (dataRecordCount RollingCost BoundedBy
   inputRollingCost selectRollingCost pushRollingCost spliceRollingCost toDataRollingCost
   inputRollingCost_bounded selectRollingCost_bounded pushRollingCost_bounded
   spliceRollingCost_bounded toDataRollingCost_bounded
   blockTableRollingCost slotTableRollingCost arrayTableRollingCost leafArrayTableRollingCost
   chooseTableRollingCost arithmeticTableRollingCost compareTableRollingCost
   copyTableRollingCost clearTableRollingCost fullSourceRollingCost
   fullSourceStepBound fullSourceWidthBound fullSourceLiveBitBound
   fullSourceRollingCost_bounded fullSourceRollingCost_traffic_le
   natBits_length_le nodeRecordBitBound_le_linear
   tableBlockBitBill_le_quad dataBitBill_le_quad nodes_le_descriptorBitBound
   slotTableNodeBound_le_hostScaleU fullSourceStepBound_le_hostScaleU
   fullSource_bounds_le_poly_hostScaleU rolling_table_constructor_and_host_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
