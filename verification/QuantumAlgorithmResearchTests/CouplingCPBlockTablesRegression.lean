import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanBlockTables
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Strict regression tests for `GrandDAGTableCombinators`, `GrandDAGSlotTable`,
and `RegisteredScanBlockTables`: literal type restatements, concrete finite-table
evaluations, and `#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPBlockTables
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

-- 1. `GrandDAGTableCombinators` literal type restatements
example {m o N : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) (hn : g.nodes = N) :
    Matches e t
      ⟨N, hn ▸ g.graph, fun i => Fin.cast (congrArg (m + ·) hn) (g.out i)⟩ :=
  h.cast_nodes hn

example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (ps : List (ι × ι)) (ht : Matches e t g) :
    Matches (e.sum WireEnum.unit)
      (t.equal (ps.map (fun p => (e.toFin p.1, e.toFin p.2))))
      (g.equal ps) :=
  matches_equal e t g ps ht

example {m o : ℕ} {ι : Type} [DecidableEq ι]
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (target hit : ι) (ht : Matches e t g) :
    Matches e (t.orAt (e.toFin target) (e.toFin hit)) (g.orAt target hit) :=
  matches_orAt e t g target hit ht

example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (tss : List (TableStep ι)) (ss : List (GrandDAGCounts.Step ι))
    (ht : Matches e t g)
    (hss : List.Forall₂ TableStep.Matches tss ss) :
    Matches e (t.tableRun e tss) (GrandDAGCounts.run g ss) :=
  matches_tableRun e t g tss ss ht hss

example {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).out = t.lookup ∧
    (t.toData emb).embedding = emb ∧
    (t.toData emb).code = grandBooleanCode t.graph t.lookup emb :=
  ⟨t.toData_out emb, t.toData_embedding emb, t.toData_code emb⟩

example {m o L : ℕ} (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.toData (TableBlock.castEmbedding h.nodes_eq emb)).code =
      grandBooleanCode g.graph g.out emb :=
  t.toData_code_eq_of_matches_fin g h emb

example {ι : Type} {tss : List (TableStep ι)} {ss : List (GrandDAGCounts.Step ι)}
    (hss : List.Forall₂ TableStep.Matches tss ss) :
    (tss.map TableStep.nodeCost).sum = (ss.map GrandDAGCounts.Step.nodeCost).sum :=
  TableStep.Matches.sum_nodeCost_eq hss

example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (ss : List (TableStep ι)) :
    (t.tableRun e ss).nodes = t.nodes + (ss.map TableStep.nodeCost).sum :=
  tableRun_nodes e t ss

example {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) (j : Fin o) :
    (t.toData emb).outputs.length = o ∧
    (t.toData emb).physical.length = m + t.nodes + o ∧
    ((t.toData emb).out j).val < m + t.nodes ∧
    (t.toData emb).code.length ≤ 30 * t.nodes + o ∧
    o ≤ (t.toData emb).code.length :=
  ⟨t.toData_outputs_length emb,
   t.toData_physical_length emb,
   t.toData_out_val_lt emb j,
   t.toData_code_length_le emb,
   t.o_le_toData_code_length emb⟩

-- 2. `GrandDAGSlotTable` literal type restatements
example {b B R J k : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : GrandDAGScan.Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (hpre : Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    Matches (WireEnum.fin (k + 1))
      (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j)
      (GrandDAGCounts.slot κ pre prob ratio k hB r j) :=
  GrandDAGCounts.matches_slotTable κ preT pre probT prob ratioT ratio k hB r j
    hpre hprob hratio

example {b B R J k : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : GrandDAGScan.Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (hB : 0 < B)
    (hpre : Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    Matches (WireEnum.fin (GrandDAGCounts.OutputWidth R J k))
      (GrandDAGCounts.arrayTable κ preT probT ratioT k hB)
      (GrandDAGCounts.array κ pre prob ratio k hB) ∧
    (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).outs =
      GrandDAGCounts.outputAddresses κ pre prob ratio k hB :=
  ⟨GrandDAGCounts.matches_arrayTable κ preT pre probT prob ratioT ratio k hB
      hpre hprob hratio,
   GrandDAGCounts.arrayTable_outs_eq_outputAddresses κ preT pre probT prob
      ratioT ratio k hB hpre hprob hratio⟩

example {m B R J k p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (hB : 0 < B) (hcap : R + J = p + 1)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    Matches (WireEnum.fin (slots p * (k + 1)))
      (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap)
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) ∧
    (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).outs =
      GrandDAGCounts.outputAddresses κ pre prob ratio k hB :=
  ⟨RegisteredScanSourceBank.matches_leafArrayTable κ preT pre probT prob ratioT ratio
      k hB hcap hpre hprob hratio,
   RegisteredScanSourceBank.leafArrayTable_outs_eq_outputAddresses κ preT pre probT prob
      ratioT ratio k hB hcap hpre hprob hratio⟩

example {b R J : ℕ}
    (imageT : TableBlock (b + R) b) (image : GrandDAGBlock (b + R) (Fin b))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : GrandDAGScan.Preimage b R J)
    (himage : Matches (WireEnum.fin b) imageT image)
    (hpre : Matches (WireEnum.fin (b + 1)) preT pre) :
    Matches (WireEnum.fin (b + J))
      (GrandDAGScan.blockTable imageT preT) (GrandDAGScan.block image pre) ∧
    (GrandDAGScan.blockTable imageT preT).outs =
      List.ofFn (fun j : Fin (b + J) => ((GrandDAGScan.block image pre).out j).val) ∧
    Matches (WireEnum.fin b)
      (GrandDAGScan.copyTable preT) (pre.select Fin.succ) ∧
    (GrandDAGScan.copyTable preT).outs =
      List.ofFn (fun j : Fin b => (pre.out j.succ).val) :=
  ⟨GrandDAGScan.matches_blockTable imageT image preT pre himage hpre,
   GrandDAGScan.blockTable_outs_eq imageT image preT pre himage hpre,
   GrandDAGScan.matches_copyTable preT pre hpre,
   GrandDAGScan.copyTable_outs_eq preT pre hpre⟩

example {b B R J k : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (GrandDAGCounts.beforeCountTable preT probT ratioT r j).nodes =
      probT.nodes + preT.nodes + ratioT.nodes +
        2 * (booleanWordMulProgram B).nodes + 35 * B + 3 * b + 9 ∧
    (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j).outs.length = k + 1 ∧
    (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).outs.length =
      GrandDAGCounts.OutputWidth R J k :=
  ⟨GrandDAGCounts.beforeCountTable_nodes preT probT ratioT r j,
   GrandDAGCounts.slotTable_outs_length κ preT probT ratioT k hB r j,
   GrandDAGCounts.arrayTable_outs_length κ preT probT ratioT k hB⟩

-- 3. `RegisteredScanBlockTables` literal type restatements
example {m w L : ℕ} (left right : Fin w → Fin m)
    (emb : Fin (m + (RegisteredCompare.compareTable left right).nodes + 1) ↪ Fin L) :
    Matches (WireEnum.fin 1)
      (RegisteredCompare.compareTable left right)
      (RegisteredCompare.program left right) ∧
    (RegisteredCompare.compareTable left right).nodes = RegisteredCompare.nodes w ∧
    (RegisteredCompare.compareTable left right).outs =
      List.ofFn (fun j : Fin 1 => ((RegisteredCompare.program left right).out j).val) ∧
    ((RegisteredCompare.compareTable left right).code emb).length ≤ 300 * w + 91 :=
  ⟨RegisteredCompare.matches_compareTable left right,
   RegisteredCompare.compareTable_nodes left right,
   RegisteredCompare.compareTable_outs_eq left right,
   RegisteredCompare.compareTable_code_length_le left right emb⟩

example (c h : ℕ) (stage : Fin (h + 1)) {L : ℕ}
    (emb : Fin (bankWidth c h + (RegisteredScanChooser.chooseTable c h stage).nodes +
      2 * massWidth c h) ↪ Fin L) :
    Matches (WireEnum.fin (2 * massWidth c h))
      (RegisteredScanChooser.chooseTable c h stage)
      (RegisteredScanChooser.choose c h stage) ∧
    (RegisteredScanChooser.chooseTable c h stage).nodes =
      RegisteredScanChooser.nodeCount c h ∧
    (RegisteredScanChooser.chooseTable c h stage).nodes ≤
      30 * slots h * massWidth c h ∧
    (RegisteredScanChooser.chooseTable c h stage).outs =
      List.ofFn (fun j : Fin (2 * massWidth c h) =>
        ((RegisteredScanChooser.choose c h stage).out j).val) ∧
    ((RegisteredScanChooser.chooseTable c h stage).code emb).length ≤
      30 * RegisteredScanChooser.nodeCount c h + 2 * massWidth c h :=
  ⟨RegisteredScanChooser.matches_chooseTable c h stage,
   RegisteredScanChooser.chooseTable_nodes c h stage,
   RegisteredScanChooser.chooseTable_nodes_le c h stage,
   RegisteredScanChooser.chooseTable_outs_eq c h stage,
   RegisteredScanChooser.chooseTable_code_length_le c h stage emb⟩

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin b))
      (RegisteredRoot.quarterTable e t u v b)
      (RegisteredRoot.quarter g u v b) ∧
    (RegisteredRoot.quarterTable e t u v b).nodes ≤
      t.nodes + 3 + 128 * b * (w + b + 3) ^ 2 :=
  ⟨RegisteredRoot.matches_quarterTable e t g u v b ht,
   RegisteredRoot.quarterTable_nodes_le e t u v b⟩

example (w b : ℕ) (hb : 0 < b) {L : ℕ}
    (emb : Fin (2 * w + (RegisteredArithmetic.arithmeticTable w b hb).nodes +
      RegisteredArithmetic.outputWidth b) ↪ Fin L) :
    Matches (WireEnum.fin (RegisteredArithmetic.outputWidth b))
      (RegisteredArithmetic.arithmeticTable w b hb)
      ((RegisteredArithmetic.arithmetic w b hb).select (RegisteredArithmetic.address b)) ∧
    (RegisteredArithmetic.arithmeticTable w b hb).nodes =
      (RegisteredArithmetic.arithmetic w b hb).nodes ∧
    (RegisteredArithmetic.arithmeticTable w b hb).nodes ≤
      256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65 ∧
    (RegisteredArithmetic.arithmeticTable w b hb).outs =
      List.ofFn (fun j : Fin (RegisteredArithmetic.outputWidth b) =>
        ((RegisteredArithmetic.arithmetic w b hb).out (RegisteredArithmetic.address b j)).val) ∧
    ((RegisteredArithmetic.arithmeticTable w b hb).code emb).length ≤
      30 * (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 5 * b + 3 :=
  ⟨RegisteredArithmetic.matches_arithmeticTable w b hb,
   RegisteredArithmetic.arithmeticTable_nodes w b hb,
   RegisteredArithmetic.arithmeticTable_nodes_le w b hb,
   RegisteredArithmetic.arithmeticTable_outs_eq w b hb,
   RegisteredArithmetic.arithmeticTable_code_length_le w b hb emb⟩

-- 4. Concrete small-parameter sanity checks
example :
    (RegisteredCompare.compareTable (m := 2) (w := 1)
      (fun _ => ⟨0, by decide⟩) (fun _ => ⟨1, by decide⟩)).nodes = 13 ∧
    (RegisteredCompare.compareTable (m := 2) (w := 1)
      (fun _ => ⟨0, by decide⟩) (fun _ => ⟨1, by decide⟩)).outs = [14] := by
  decide

example :
    (RegisteredScanChooser.chooseTable 1 0 0).nodes = 108 ∧
    (RegisteredScanChooser.chooseTable 1 0 0).outs.length = 4 := by
  constructor
  · rw [RegisteredScanChooser.chooseTable_nodes]
    decide
  · rw [(RegisteredScanChooser.chooseTable 1 0 0).outs_length]
    decide

example :
    (RegisteredArithmetic.arithmeticTable 1 1 (by decide)).outs.length = 8 := by
  rw [(RegisteredArithmetic.arithmeticTable 1 1 (by decide)).outs_length]
  decide

#print axioms WireEnum.bool
#print axioms WireEnum.equiv
#print axioms TableBlock.equalStep
#print axioms TableBlock.matches_equalStep
#print axioms TableBlock.equalLoop
#print axioms TableBlock.matches_equalLoop
#print axioms TableBlock.equal
#print axioms TableBlock.matches_equal
#print axioms TableBlock.orAt
#print axioms TableBlock.matches_orAt
#print axioms TableBlock.tableStep
#print axioms TableBlock.matches_tableStep
#print axioms TableBlock.tableRun
#print axioms TableBlock.matches_tableRun
#print axioms TableBlock.outs
#print axioms TableBlock.toData
#print axioms TableBlock.toData_out
#print axioms TableBlock.toData_embedding
#print axioms TableBlock.toData_code
#print axioms TableBlock.toData_code_eq_of_matches_fin
#print axioms TableStep.nodeCost
#print axioms TableStep.Matches.nodeCost_eq
#print axioms TableStep.Matches.sum_nodeCost_eq
#print axioms TableBlock.equalStep_nodes
#print axioms TableBlock.equalLoop_nodes
#print axioms TableBlock.equal_nodes
#print axioms TableBlock.orAt_nodes
#print axioms TableBlock.tableStep_nodes
#print axioms TableBlock.tableRun_nodes
#print axioms TableBlock.outs_length_le_code_length
#print axioms TableBlock.toData_outputs_length
#print axioms TableBlock.toData_physical_length
#print axioms TableBlock.toData_out_val_lt
#print axioms TableBlock.toData_resources
#print axioms TableBlock.toData_code_length_le
#print axioms TableBlock.o_le_toData_code_length
#print axioms GrandDAGCounts.slotInitialTable_nodes
#print axioms GrandDAGCounts.beforeCountTable_nodes
#print axioms GrandDAGCounts.slotTable
#print axioms GrandDAGCounts.slotTable_nodes
#print axioms GrandDAGCounts.slotTable_nodes_eq
#print axioms GrandDAGCounts.slotTable_outs_length
#print axioms GrandDAGCounts.matches_slotTable
#print axioms GrandDAGCounts.arrayInitialTable_nodes
#print axioms GrandDAGCounts.addSlotTable_nodes
#print axioms GrandDAGCounts.arrayLoopTable_nodes
#print axioms GrandDAGCounts.arrayTable
#print axioms GrandDAGCounts.arrayTable_nodes
#print axioms GrandDAGCounts.arrayTable_nodes_eq
#print axioms GrandDAGCounts.arrayTable_outs_length
#print axioms GrandDAGCounts.matches_arrayTable
#print axioms GrandDAGCounts.arrayTable_outs_eq_outputAddresses
#print axioms RegisteredScanSourceBank.leafArrayTable
#print axioms RegisteredScanSourceBank.leafArrayTable_nodes
#print axioms RegisteredScanSourceBank.leafArrayTable_nodes_eq
#print axioms RegisteredScanSourceBank.leafArrayTable_outs_length
#print axioms RegisteredScanSourceBank.matches_leafArrayTable
#print axioms RegisteredScanSourceBank.leafArrayTable_outs_eq_outputAddresses
#print axioms GrandDAGScan.initialTable_nodes
#print axioms GrandDAGScan.hitEqualPairs_length
#print axioms GrandDAGScan.hitBlockTable_nodes
#print axioms GrandDAGScan.rankLoopTable_nodes_le
#print axioms GrandDAGScan.blockTable
#print axioms GrandDAGScan.matches_blockTable
#print axioms GrandDAGScan.blockTable_nodes_eq
#print axioms GrandDAGScan.blockTable_outs_length
#print axioms GrandDAGScan.blockTable_outs_eq
#print axioms GrandDAGScan.copyTable
#print axioms GrandDAGScan.copyTable_nodes
#print axioms GrandDAGScan.copyTable_nodes_eq
#print axioms GrandDAGScan.copyTable_outs_length
#print axioms GrandDAGScan.matches_copyTable
#print axioms GrandDAGScan.copyTable_outs_eq
#print axioms RegisteredCompare.compareTable
#print axioms RegisteredCompare.matches_compareTable
#print axioms RegisteredCompare.compareTable_nodes
#print axioms RegisteredCompare.compareTable_outs_eq
#print axioms RegisteredCompare.compareTable_outs_length
#print axioms RegisteredCompare.compareTable_code_length_le
#print axioms RegisteredScanChooser.initialTable_nodes
#print axioms RegisteredScanChooser.addLowTable_nodes
#print axioms RegisteredScanChooser.prefixKernelTable_nodes
#print axioms RegisteredScanChooser.chooseTable
#print axioms RegisteredScanChooser.matches_chooseTable
#print axioms RegisteredScanChooser.chooseTable_nodes
#print axioms RegisteredScanChooser.chooseTable_nodes_le
#print axioms RegisteredScanChooser.chooseTable_outs_eq
#print axioms RegisteredScanChooser.chooseTable_outs_length
#print axioms RegisteredScanChooser.chooseTable_code_length_le
#print axioms RegisteredRoot.rootTableBlock_nodes
#print axioms RegisteredRoot.quarterTable
#print axioms RegisteredRoot.quarterTable_nodes
#print axioms RegisteredRoot.quarterTable_nodes_le
#print axioms RegisteredRoot.matches_quarterTable
#print axioms RegisteredArithmetic.subTableBlock_nodes
#print axioms RegisteredArithmetic.addTableBlock_nodes
#print axioms RegisteredArithmetic.halfTableBlock_nodes
#print axioms RegisteredArithmetic.rootTable_nodes
#print axioms RegisteredArithmetic.xorTableBlock_nodes
#print axioms RegisteredArithmetic.andNotTableBlock_nodes
#print axioms RegisteredArithmetic.arithmeticTable
#print axioms RegisteredArithmetic.matches_arithmeticTable
#print axioms RegisteredArithmetic.arithmeticTable_nodes
#print axioms RegisteredArithmetic.arithmeticTable_nodes_exact
#print axioms RegisteredArithmetic.arithmeticTable_nodes_le
#print axioms RegisteredArithmetic.arithmeticTable_outs_eq
#print axioms RegisteredArithmetic.arithmeticTable_outs_length
#print axioms RegisteredArithmetic.arithmeticTable_code_length_le

end Tests.CouplingCPBlockTables
