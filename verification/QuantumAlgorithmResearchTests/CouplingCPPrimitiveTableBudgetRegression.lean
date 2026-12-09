import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrimitiveTableBudget
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Strict regression tests for `RegisteredScanPrimitiveTableBudget`:
literal type signatures and concrete instantiations for primitive-table node bounds,
physical cleanup layout width bounds, table-lowered word gate bounds,
legal gate-record and classical driver bit-budget bounds,
and the unified primitive-table precision and resource theorem,
plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix GrandDAGScan GrandObserved
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- Part 1: Primitive-table node bounds (`slotTable_nodes_le`, `arrayTable_nodes_le`,
-- `leafArrayTable_nodes_le`, `stepTable_nodes_le`, `loopTable_nodes_le`, `blockTable_nodes_le`)
example {b B R J : ℕ} (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (GrandDAGCounts.slotTable κ preT probT ratioT k hB r j).nodes ≤
      slotTableNodeBound preT probT ratioT k ∧
    (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).nodes ≤
      1 + (2 ^ R * 2 ^ J) * slotTableNodeBound preT probT ratioT k :=
  ⟨slotTable_nodes_le κ preT probT ratioT k hB r j,
   arrayTable_nodes_le κ preT probT ratioT k hB⟩

example {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    (RegisteredScanSourceBank.leafArrayTable κ preT probT ratioT k hB hcap).nodes ≤
      leafArrayTableNodeBound preT probT ratioT p k :=
  leafArrayTable_nodes_le κ preT probT ratioT k hB hcap

example {m b R J : ℕ}
    (t : TableBlock m (GrandDAGScan.scanWireWidth b R J))
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1))
    (j : Fin (2 ^ J)) (js : List (Fin (2 ^ J))) :
    (GrandDAGScan.stepTable t preT j).nodes ≤
      t.nodes + (preT.nodes + 3 * b + 4 + 3 * J) ∧
    (GrandDAGScan.loopTable t preT js).nodes ≤
      t.nodes + js.length * (preT.nodes + 3 * b + 4 + 3 * J) ∧
    (GrandDAGScan.blockTable (J := J) imageT preT).nodes ≤
      scannerTableNodeBound imageT preT :=
  ⟨stepTable_nodes_le t preT j,
   loopTable_nodes_le t preT js,
   blockTable_nodes_le imageT preT⟩

-- Part 2: Primitive-table width and gate-count bounds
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
    RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes ≤
      primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
    (partialCleanupWordFromTables κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio).length ≤
      primitiveWordGateBound imageT preT probT ratioT p k b ∧
    (∀ ψ tr, tr ∈ observedTraces 1 (RegisteredScanReturned.repeatedProgram g image pre b hb hcap j) ψ →
      tr.queries = 0 ∧
      tr.gates ≤ j * (primitiveWordGateBound imageT preT probT ratioT p k b + R + 3 * m) ∧
      tr.measurements ≤ j * R) :=
  ⟨cleanupLayoutWidth_le_primitive κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   partialCleanupWordFromTables_length_le_primitive κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio,
   repeatedProgram_gate_bound_primitive κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio j⟩

-- Part 3: Legal gate-record and classical driver bit-budget bounds
example {N : ℕ} {g : FiniteGateCode} {W V : List FiniteGateCode}
    (ws : List (Fin N)) (j : ℕ)
    (hg : finiteCodeLegal N g = true)
    (hW : finiteWordLegal N W = true) (hV : finiteWordLegal N V = true) :
    (RegisteredScanGateRecord.bits g).length ≤ 7 + 2 * (natBits N).length ∧
    (RegisteredScanControlBits.word W).length ≤
      W.length * (7 + 2 * (natBits N).length) + 7 ∧
    (RegisteredScanControlBits.natList (ws.map Fin.val)).length ≤
      ws.length * (1 + (natBits N).length) + 1 ∧
    (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length =
      RegisteredScanDriverLoopStorage.budgetBits W ws V j + 4 ∧
    RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤
      (W.length + V.length) * (7 + 2 * (natBits N).length) +
        ws.length * (1 + (natBits N).length) +
        (natBits N).length + (natBits j).length + 16 ∧
    RegisteredScanInitialEmit.budget W ws V j ≤
      3 * RegisteredScanDriverLoopStorage.budgetBits W ws V j +
        45 * (W.length + V.length) + 28 * ws.length + 110 :=
  ⟨bits_length_le_of_legal hg,
   word_length_le_of_legal hW,
   natList_fin_length_le ws,
   envelope_initial_length W ws V j,
   budgetBits_le_of_legal ws j hW hV,
   initialEmit_budget_le_of_legal ws j hW hV⟩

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
    L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
    W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
  partialCleanupFromTables_primitive_budgets κ imageT image preT pre probT prob ratioT ratio
    k hB hcap b hb himage hpre hprob hratio j

example {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G (2 ^ J))
    (imageT : TableBlock (m + R) m) (image : GrandDAGBlock (m + R) (Fin m))
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (hMatch : MatchesLookup G P.lookup image pre)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : Matches (WireEnum.fin (2 * B)) ratioT ratio)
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
      primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
  original_density_precision_primitive_tables G π P imageT image preT pre hMatch probT prob
    ratioT ratio k hB hcap himage hpre hprob hratio hp hd C ep er hC0 hep her hC hpe hre
    b hb hb2 j hj ε hε hε1 hrot hepb herb hround ρ hρ c u hc hmass hsurv hmix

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

example :
    (GrandDAGCounts.slotTable 1 samplePreT sampleProbT sampleRatioT 1 (by decide) 0 0).nodes ≤
      slotTableNodeBound samplePreT sampleProbT sampleRatioT 1 ∧
    (GrandDAGCounts.arrayTable 1 samplePreT sampleProbT sampleRatioT 1 (by decide)).nodes ≤
      1 + (2 ^ 1 * 2 ^ 1) * slotTableNodeBound samplePreT sampleProbT sampleRatioT 1 ∧
    (RegisteredScanSourceBank.leafArrayTable 1 samplePreT sampleProbT sampleRatioT
      1 (by decide) (p := 1) rfl).nodes ≤
      leafArrayTableNodeBound samplePreT sampleProbT sampleRatioT 1 1 ∧
    (GrandDAGScan.blockTable (J := 1) sampleImageT samplePreT).nodes ≤
      scannerTableNodeBound sampleImageT samplePreT ∧
    (RegisteredScanGateRecord.bits (.cx 0 1)).length ≤ 7 + 2 * (natBits 2).length ∧
    (RegisteredScanControlBits.word [.h 0, .cx 0 1]).length ≤
      2 * (7 + 2 * (natBits 2).length) + 7 :=
  ⟨slotTable_nodes_le 1 samplePreT sampleProbT sampleRatioT 1 (by decide) 0 0,
   arrayTable_nodes_le 1 samplePreT sampleProbT sampleRatioT 1 (by decide),
   leafArrayTable_nodes_le 1 samplePreT sampleProbT sampleRatioT 1 (by decide) (p := 1) rfl,
   blockTable_nodes_le sampleImageT samplePreT,
   bits_length_le_of_legal (N := 2) (g := .cx 0 1) rfl,
   word_length_le_of_legal (N := 2) (gs := [.h 0, .cx 0 1]) rfl⟩

example (j : ℕ) :
    let g := RegisteredScanSourceBank.leafArray 1 samplePre sampleProb sampleRatio 1 (by decide) (p := 1) rfl
    let L := RegisteredScanCleanupLayout.Width g 1 (by decide)
      samplePre.nodes (GrandDAGScan.block sampleImage samplePre).nodes
    let e := RegisteredScanCleanupLayout.wires g 1 (by decide) rfl
      samplePre.nodes (GrandDAGScan.block sampleImage samplePre).nodes
    let W' := partialCleanupWordFromTables 1 sampleImageT sampleImage samplePreT samplePre
      sampleProbT sampleProb sampleRatioT sampleRatio 1 (by decide) (p := 1) rfl 1 (by decide)
      sampleImage_matches samplePre_matches sampleProb_matches sampleRatio_matches
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    L ≤ primitiveCleanupWidthBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 1 ∧
    W'.length ≤ primitiveWordGateBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 1 ∧
    RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
      primitiveDriverBudgetBitsBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 1 j ∧
    RegisteredScanInitialEmit.budget W' ws V j ≤
      primitiveInitialEmitBudgetBound sampleImageT samplePreT sampleProbT sampleRatioT 1 1 1 j :=
  partialCleanupFromTables_primitive_budgets 1 sampleImageT sampleImage samplePreT samplePre
    sampleProbT sampleProb sampleRatioT sampleRatio 1 (by decide) (p := 1) rfl 1 (by decide)
    sampleImage_matches samplePre_matches sampleProb_matches sampleRatio_matches j

#print axioms slotTableNodeBound
#print axioms leafArrayTableNodeBound
#print axioms slotTable_nodes_le
#print axioms arrayTable_nodes_le
#print axioms leafArrayTable_nodes_le
#print axioms scannerTableNodeBound
#print axioms stepTable_nodes_le
#print axioms loopTable_nodes_le
#print axioms blockTable_nodes_le
#print axioms primitiveCleanupWidthBound
#print axioms cleanupLayoutWidth_le_primitive
#print axioms primitiveWordGateBound
#print axioms partialCleanupWordFromTables_length_le_primitive
#print axioms repeatedProgram_gate_bound_primitive
#print axioms bits_length_le_of_legal
#print axioms word_length_le_of_legal
#print axioms natList_fin_length_le
#print axioms envelope_initial_length
#print axioms budgetBits_le_of_legal
#print axioms initialEmit_budget_le_of_legal
#print axioms primitiveDriverBudgetBitsBound
#print axioms primitiveInitialEmitBudgetBound
#print axioms partialCleanupFromTables_primitive_budgets
#print axioms original_density_precision_primitive_tables

end Tests.CouplingCPPrimitiveTableBudget
