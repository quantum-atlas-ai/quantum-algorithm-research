import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingTableCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Strict regression tests for `GrandDAGRollingTableCost`:
literal type signatures, `#check` assertions, concrete numerical evaluations,
and fixture instantiations for `TableBlock.recordCount`, `dataRecordCount`,
`RollingCost`, `RollingCost.BoundedBy`, primitive combinator rolling costs,
stage and full-source rolling costs, polynomial domination by `hostScaleU`,
and the unified rolling-table constructor and host endpoint, plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPRollingTableCost
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGTableHostBill
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- `#check` assertions on all main declarations
#check @TableBlock.recordCount
#check @dataRecordCount
#check @RollingCost
#check @RollingCost.zero
#check @RollingCost.seq
#check @RollingCost.BoundedBy
#check @BoundedBy.refl
#check @BoundedBy.mono
#check @BoundedBy.seq
#check @BoundedBy.traffic_le
#check @inputRollingCost
#check @selectRollingCost
#check @pushRollingCost
#check @spliceRollingCost
#check @toDataRollingCost
#check @inputRollingCost_bounded
#check @selectRollingCost_bounded
#check @pushRollingCost_bounded
#check @spliceRollingCost_bounded
#check @toDataRollingCost_bounded
#check @blockTableRollingCost
#check @slotTableRollingCost
#check @arrayTableRollingCost
#check @leafArrayTableRollingCost
#check @chooseTableRollingCost
#check @arithmeticTableRollingCost
#check @compareTableRollingCost
#check @copyTableRollingCost
#check @clearTableRollingCost
#check @fullSourceRollingCost
#check @fullSourceStepBound
#check @fullSourceWidthBound
#check @fullSourceLiveBitBound
#check @fullSourceRollingCost_bounded
#check @fullSourceRollingCost_traffic_le
#check @fullSource_bounds_le_poly_hostScaleU
#check @rolling_table_constructor_and_host_endpoint

-- Concrete numerical evaluation checks
example :
    TableBlock.recordCount (TableBlock.input 1) = 2 ∧
    dataRecordCount 1 0 1 = 2 ∧
    RollingCost.zero = ⟨0, 0, 0⟩ ∧
    RollingCost.seq ⟨2, 10, 5⟩ ⟨3, 12, 8⟩ = ⟨5, 22, 8⟩ ∧
    inputRollingCost 1 = ⟨2, 26, 10⟩ ∧
    (toDataRollingCost (TableBlock.input 1)).workSteps = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Part 1: `RollingCost` & `BoundedBy` calculus
example {c₁ c₂ : RollingCost} {S₁ W₁ L₁ S₂ W₂ L₂ W : ℕ}
    (h₁ : c₁.BoundedBy S₁ W₁ L₁) (h₂ : c₂.BoundedBy S₂ W₂ L₂)
    (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W) :
    (RollingCost.mk S₁ (S₁ * W₁) L₁).BoundedBy S₁ W₁ L₁ ∧
    c₁.BoundedBy (S₁ + S₂) W (max L₁ L₂) ∧
    (c₁.seq c₂).BoundedBy (S₁ + S₂) W (max L₁ L₂) ∧
    (c₁.seq c₂).bitTraffic ≤ (S₁ + S₂) * W :=
  ⟨BoundedBy.refl S₁ W₁ L₁,
   h₁.mono (Nat.le_add_right S₁ S₂) hW₁ (Nat.le_max_left L₁ L₂),
   h₁.seq h₂ hW₁ hW₂,
   (h₁.seq h₂ hW₁ hW₂).traffic_le⟩

-- Part 2: Primitive combinator rolling costs and bounds
example {m o₁ d o₂ : ℕ}
    (T₁ : TableBlock m o₁) (T₂ : TableBlock d o₂)
    (f : Fin o₂ → Fin o₁) (g : Fin d → Fin o₁)
    (op : GrandDAGBlock.Op (Fin o₁)) :
    (inputRollingCost m).BoundedBy
      (2 * m) (nodeRecordBitBound m) (tableBlockBitBill m 0 m) ∧
    (selectRollingCost T₁ f).BoundedBy
      (TableBlock.recordCount T₁ + o₂ * TableBlock.recordCount T₁)
      (nodeRecordBitBound (m + T₁.nodes))
      (tableBlockBitBill m T₁.nodes o₁ + tableBlockBitBill m T₁.nodes o₂) ∧
    (pushRollingCost T₁ op).BoundedBy
      (TableBlock.recordCount T₁ + (m + (T₁.nodes + 1) + (o₁ + 1)))
      (nodeRecordBitBound (m + (T₁.nodes + 1)))
      (tableBlockBitBill m T₁.nodes o₁ + tableBlockBitBill m (T₁.nodes + 1) (o₁ + 1)) ∧
    (spliceRollingCost T₁ T₂ g).BoundedBy
      (TableBlock.recordCount T₁ + d * TableBlock.recordCount T₁ +
        TableBlock.recordCount T₂ * TableBlock.recordCount T₁ +
        (m + (T₁.nodes + T₂.nodes) + (o₁ + o₂)))
      (nodeRecordBitBound (m + (T₁.nodes + T₂.nodes)))
      (tableBlockBitBill m T₁.nodes o₁ + tableBlockBitBill d T₂.nodes o₂ +
        tableBlockBitBill m (T₁.nodes + T₂.nodes) (o₁ + o₂)) ∧
    (toDataRollingCost T₁).BoundedBy
      (TableBlock.recordCount T₁)
      (nodeRecordBitBound (m + T₁.nodes + (30 * T₁.nodes + o₁)))
      (tableBlockBitBill m T₁.nodes o₁ + dataBitBill m T₁.nodes o₁ (30 * T₁.nodes + o₁)) :=
  ⟨inputRollingCost_bounded m,
   selectRollingCost_bounded T₁ f,
   pushRollingCost_bounded T₁ op,
   spliceRollingCost_bounded T₁ T₂ g,
   toDataRollingCost_bounded T₁⟩

-- Part 3 & Part 4: Full-source rolling cost bounds and polynomial domination by `hostScaleU`
example {m B R J : ℕ}
    (imageT : TableBlock (m + R) m)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k b j : ℕ) :
    let U := hostScaleU imageT preT probT ratioT k b j
    let U_bound := hostScaleUBound imageT preT probT ratioT k b j
    let c := fullSourceRollingCost imageT preT probT ratioT k b
    c.BoundedBy
      (fullSourceStepBound imageT preT probT ratioT k b)
      (fullSourceWidthBound imageT preT probT ratioT k b)
      (fullSourceLiveBitBound imageT preT probT ratioT k b) ∧
    c.bitTraffic ≤
      fullSourceStepBound imageT preT probT ratioT k b *
        fullSourceWidthBound imageT preT probT ratioT k b ∧
    (fullSourceStepBound imageT preT probT ratioT k b ≤ 20000 * U ^ 4 ∧
     fullSourceWidthBound imageT preT probT ratioT k b ≤ 2560010 * U ^ 4 ∧
     fullSourceLiveBitBound imageT preT probT ratioT k b ≤ 12300000000000 * U ^ 8 ∧
     c.workSteps ≤ 20000 * U ^ 4 ∧
     c.bitTraffic ≤ 51200200000 * U ^ 8 ∧
     c.peakLiveBits ≤ 12300000000000 * U ^ 8 ∧
     c.workSteps ≤ 20000 * U_bound ^ 4 ∧
     c.bitTraffic ≤ 51200200000 * U_bound ^ 8 ∧
     c.peakLiveBits ≤ 12300000000000 * U_bound ^ 8) :=
  ⟨fullSourceRollingCost_bounded imageT preT probT ratioT k b,
   fullSourceRollingCost_traffic_le imageT preT probT ratioT k b,
   fullSource_bounds_le_poly_hostScaleU imageT preT probT ratioT k b j⟩

-- Unified rolling-table constructor and host endpoint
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
      tr.measurements ≤ j * R) :=
  rolling_table_constructor_and_host_endpoint κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j

-- Concrete `m = 1, B = 1, R = 1, J = 1, p = 1, k = 1, b = 1` fixture instantiations
private def sampleImageT : TableBlock (1 + 1) 1 :=
  (TableBlock.input 2).select (fun _ => 0)

private def samplePreT : TableBlock (1 + 1 + 1) (1 + 1) :=
  (TableBlock.input 3).select (fun i => ⟨i.val, by omega⟩)

private def sampleProbT : TableBlock 1 (2 * 1) :=
  (TableBlock.input 1).select (fun _ => 0)

private def sampleRatioT : TableBlock (2 * 1) (2 * 1) :=
  (TableBlock.input 2).select (fun i => i)

example (j : ℕ) :
    let U := hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j
    let c := fullSourceRollingCost sampleImageT samplePreT sampleProbT sampleRatioT 1 1
    c.BoundedBy
      (fullSourceStepBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1)
      (fullSourceWidthBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1)
      (fullSourceLiveBitBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1) ∧
    c.workSteps ≤ 20000 * U ^ 4 ∧
    c.bitTraffic ≤ 51200200000 * U ^ 8 ∧
    c.peakLiveBits ≤ 12300000000000 * U ^ 8 := by
  have hrc := fullSourceRollingCost_bounded sampleImageT samplePreT sampleProbT sampleRatioT 1 1
  have hp := fullSource_bounds_le_poly_hostScaleU sampleImageT samplePreT sampleProbT sampleRatioT 1 1 j
  exact ⟨hrc, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

#print axioms TableBlock.recordCount
#print axioms dataRecordCount
#print axioms RollingCost.zero
#print axioms RollingCost.seq
#print axioms RollingCost.BoundedBy
#print axioms BoundedBy.refl
#print axioms BoundedBy.zero_bounded
#print axioms BoundedBy.mono
#print axioms BoundedBy.seq
#print axioms BoundedBy.seq_same
#print axioms BoundedBy.traffic_le
#print axioms inputRollingCost
#print axioms selectRollingCost
#print axioms pushRollingCost
#print axioms spliceRollingCost
#print axioms toDataRollingCost
#print axioms inputRollingCost_bounded
#print axioms selectRollingCost_bounded
#print axioms pushRollingCost_bounded
#print axioms spliceRollingCost_bounded
#print axioms toDataRollingCost_bounded
#print axioms blockTableRollingCost
#print axioms slotTableRollingCost
#print axioms arrayTableRollingCost
#print axioms leafArrayTableRollingCost
#print axioms chooseTableRollingCost
#print axioms arithmeticTableRollingCost
#print axioms compareTableRollingCost
#print axioms copyTableRollingCost
#print axioms clearTableRollingCost
#print axioms fullSourceRollingCost
#print axioms fullSourceStepBound
#print axioms fullSourceWidthBound
#print axioms fullSourceLiveBitBound
#print axioms fullSourceRollingCost_bounded
#print axioms fullSourceRollingCost_traffic_le
#print axioms natBits_length_le
#print axioms nodeRecordBitBound_le_linear
#print axioms tableBlockBitBill_le_quad
#print axioms dataBitBill_le_quad
#print axioms nodes_le_descriptorBitBound
#print axioms slotTableNodeBound_le_hostScaleU
#print axioms fullSourceStepBound_le_hostScaleU
#print axioms fullSource_bounds_le_poly_hostScaleU
#print axioms rolling_table_constructor_and_host_endpoint

end Tests.CouplingCPRollingTableCost
