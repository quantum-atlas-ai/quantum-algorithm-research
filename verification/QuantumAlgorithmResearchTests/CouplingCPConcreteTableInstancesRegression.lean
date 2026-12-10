import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict regression tests for `GrandDAGConcreteTableInstances`:
literal type restatements, kernel-checked (`rfl` / `decide`) concrete `outs` and
`toData.code` gate lists for `(identityImageTable 2 1)`, `(identityPreimageTable 2 1 0)`,
and `(unitPairTable 2 2)`, and `#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPConcreteTableInstances
open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFiniteSourcePlan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrimitiveTableBudget
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- 1. Literal type restatements for the four primitive TableBlock families
example (m o : ℕ) (v : Bool) :
    (constBlock m o v).nodes = 1 ∧
      (constTable m o v).nodes = 1 ∧
      (zeroBlock m o).nodes = 1 ∧
      (zeroTable m o).nodes = 1 ∧
      Matches (WireEnum.fin o) (constTable m o v) (constBlock m o v) ∧
      Matches (WireEnum.fin o) (zeroTable m o) (zeroBlock m o) :=
  ⟨constBlock_nodes m o v, constTable_nodes m o v,
   zeroBlock_nodes m o, zeroTable_nodes m o,
   matches_constTable m o v, matches_zeroTable m o⟩

example {m o L : ℕ} (v : Bool) (x : Reg m) (i : Fin o)
    (emb : Fin (m + (constTable m o v).nodes + o) ↪ Fin L) :
    (constBlock m o v).value x i = v ∧
      ((constTable m o v).toData emb).code.length ≤ 30 + o :=
  ⟨constBlock_value m o v x i, constTable_code_length_le v emb⟩

example (m B : ℕ) :
    (unitPairBlock m B).nodes = 2 ∧
      (unitPairTable m B).nodes = 2 ∧
      Matches (WireEnum.fin (2 * B)) (unitPairTable m B) (unitPairBlock m B) :=
  ⟨unitPairBlock_nodes m B, unitPairTable_nodes m B, matches_unitPairTable m B⟩

example {m B L : ℕ} (hB : 0 < B) (x : Reg m) (i : Fin (2 * B))
    (emb : Fin (m + (unitPairTable m B).nodes + 2 * B) ↪ Fin L) :
    (unitPairBlock m B).value x i = decide (i.val = 0 ∨ i.val = B) ∧
      GrandDAGCounts.decodePair ((unitPairBlock m B).value x) = (1, 1) ∧
      ((unitPairTable m B).toData emb).code.length ≤ 60 + 2 * B :=
  ⟨unitPairBlock_value m B x i,
   unitPairBlock_decodePair m B hB x,
   unitPairTable_code_length_le emb⟩

example (m R : ℕ) :
    (identityImageBlock m R).nodes = 0 ∧
      (identityImageTable m R).nodes = 0 ∧
      Matches (WireEnum.fin m) (identityImageTable m R) (identityImageBlock m R) :=
  ⟨identityImageBlock_nodes m R, identityImageTable_nodes m R,
   matches_identityImageTable m R⟩

example {m R L : ℕ} (x : Reg (m + R)) (a : Reg m) (r : Reg R) (i : Fin m)
    (emb : Fin ((m + R) + (identityImageTable m R).nodes + m) ↪ Fin L) :
    (identityImageBlock m R).value x i = x (Fin.castAdd R i) ∧
      (identityImageBlock m R).value (Fin.addCases a r) i = a i ∧
      ((identityImageTable m R).toData emb).code.length ≤ m :=
  ⟨identityImageBlock_value m R x i,
   identityImageBlock_value_addCases m R a r i,
   identityImageTable_code_length_le emb⟩

example (m R J : ℕ) :
    (identityPreimageBlock m R J).nodes = 1 ∧
      (identityPreimageTable m R J).nodes = 1 ∧
      Matches (WireEnum.fin (m + 1))
        (identityPreimageTable m R J) (identityPreimageBlock m R J) :=
  ⟨identityPreimageBlock_nodes m R J, identityPreimageTable_nodes m R J,
   matches_identityPreimageTable m R J⟩

example {n κ m R J L : ℕ} (x : Reg (m + R + J))
    (a : Fin n) (r : Fin κ) (j : Fin (2 ^ J)) (i : Fin m)
    (emb : Fin ((m + R + J) + (identityPreimageTable m R J).nodes + (m + 1)) ↪ Fin L) :
    (identityPreimageBlock m R J).value x 0 = true ∧
      (identityPreimageBlock m R J).value x i.succ = x (Fin.castAdd J (Fin.castAdd R i)) ∧
      (identityPreimageBlock m R J).value
        (GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j) i.succ =
        GrandDAGScan.bits m a.val i ∧
      ((identityPreimageTable m R J).toData emb).code.length ≤ 31 + m :=
  ⟨identityPreimageBlock_value_zero m R J x,
   identityPreimageBlock_value_succ m R J x i,
   identityPreimageBlock_rawPreimage a r j i,
   identityPreimageTable_code_length_le emb⟩

-- 2. Literal type restatements for the H = 0 singleton and positive-height concrete instantiations
example (m : ℕ) :
    (GrandDAGScan.blockTable (J := 0)
      (identityImageTable m 0) (identityPreimageTable m 0 0)).nodes = 3 * m + 6 :=
  identity_singleton_scanner_nodes m

example {m L : ℕ}
    (eT : GrandDAGWord.Wires m 0 0 (identityPreimageTable m 0 0).nodes
      (GrandDAGScan.blockTable (J := 0)
        (identityImageTable m 0) (identityPreimageTable m 0 0)).nodes ↪ Fin L) :
    let W := pureWordFromTables (identityImageTable m 0) (identityPreimageTable m 0 0) eT
    finiteWordLegal L W = true ∧
      QueryCount (finiteCodeCircuit L W) = 0 ∧
      GateCount (finiteCodeCircuit L W) = W.length ∧
      5 * m ≤ W.length ∧
      W.length ≤ 95 * m + 210 :=
  identity_singleton_pureWordFromTables_bounds eT

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (e : GrandDAGWord.Wires m 0 0 (identityPreimageBlock m 0 0).nodes
      (GrandDAGScan.block (identityImageBlock m 0) (identityPreimageBlock m 0 0)).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup
      (identityImageBlock m 0) (identityPreimageBlock m 0 0))
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    let imageT := identityImageTable m 0
    let image := identityImageBlock m 0
    let preT := identityPreimageTable m 0 0
    let pre := identityPreimageBlock m 0 0
    let himage := matches_identityImageTable m 0
    let hpre := matches_identityPreimageTable m 0 0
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
        tr.gates ≤ t * (95 * m + 210) ∧
        tr.measurements = 0 :=
  identity_singleton_convergence_fromTables e G P hMatch π bg t ρ hρ c u hc hmass hsurv

example {m B R J : ℕ} (κ k : ℕ) (hB : 0 < B)
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (GrandDAGCounts.slotTable κ (identityPreimageTable m R J)
      (unitPairTable R B) (unitPairTable (2 * m) B) k hB r j).nodes ≤
      22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * m + 20 ∧
    (GrandDAGScan.blockTable (J := J)
      (identityImageTable m R) (identityPreimageTable m R J)).nodes ≤
      1 + 2 ^ J * (3 * m + 3 * J + 5) ∧
    (GrandDAGScan.copyTable (identityPreimageTable m R J)).nodes = 1 :=
  ⟨concrete_slotTable_nodes_le κ k hB r j,
   concrete_blockTable_nodes_le m R J,
   concrete_copyTable_nodes m R J⟩

example {m B R J p : ℕ} (κ k : ℕ)
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    let imageT := identityImageTable m R
    let image := identityImageBlock m R
    let preT := identityPreimageTable m R J
    let pre := identityPreimageBlock m R J
    let probT := unitPairTable R B
    let prob := unitPairBlock R B
    let ratioT := unitPairTable (2 * m) B
    let ratio := unitPairBlock (2 * m) B
    let himage := matches_identityImageTable m R
    let hpre := matches_identityPreimageTable m R J
    let hprob := matches_unitPairTable R B
    let hratio := matches_unitPairTable (2 * m) B
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes (GrandDAGScan.block image pre).nodes
    let W' := partialCleanupWordFromTables
      κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
      finiteWordLegal L W' = true ∧
      QueryCount (finiteCodeCircuit L W') = 0 ∧
      GateCount (finiteCodeCircuit L W') = W'.length ∧
      L ≤ primitiveCleanupWidthBound imageT preT probT ratioT p k b ∧
      W'.length ≤ primitiveWordGateBound imageT preT probT ratioT p k b ∧
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        primitiveDriverBudgetBitsBound imageT preT probT ratioT p k b j ∧
      RegisteredScanInitialEmit.budget W' ws V j ≤
        primitiveInitialEmitBudgetBound imageT preT probT ratioT p k b j :=
  concrete_partialCleanupWordFromTables_bounds κ k hB hcap b hb j

-- 3. Kernel-checked (`rfl` / `decide`) concrete `outs` and `toData.code` gate lists
example : (identityImageTable 2 1).outs = [0, 1] := rfl

example :
    ((identityImageTable 2 1).toData (Function.Embedding.refl _)).code =
      [.cx 0 3, .cx 1 4] := rfl

example : (identityPreimageTable 2 1 0).outs = [3, 0, 1] := rfl

example :
    ((identityPreimageTable 2 1 0).toData (Function.Embedding.refl _)).code =
      [.x 3, .cx 3 4, .cx 0 5, .cx 1 6, .x 3] := rfl

example : (unitPairTable 2 2).outs = [3, 2, 3, 2] := rfl

example :
    ((unitPairTable 2 2).toData (Function.Embedding.refl _)).code =
      [.x 3, .cx 3 4, .cx 2 5, .cx 3 6, .cx 2 7, .x 3] := rfl

example : (constTable 2 3 true).outs = [2, 2, 2] := rfl

example :
    ((constTable 2 3 true).toData (Function.Embedding.refl _)).code =
      [.x 2, .cx 2 3, .cx 2 4, .cx 2 5, .x 2] := rfl

example :
    (GrandDAGScan.blockTable (J := 0)
      (identityImageTable 1 0) (identityPreimageTable 1 0 0)).nodes = 9 := rfl

-- 4. Axiom audit checks
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.constBlock
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.constTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.zeroBlock
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.zeroTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matches_constTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matches_zeroTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.constBlock_value
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.constTable_code_length_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.unitPairBlock
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.unitPairTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matches_unitPairTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.unitPairBlock_value
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.unitPairBlock_decodePair
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.unitPairTable_code_length_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityImageBlock
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityImageTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matches_identityImageTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityImageBlock_value
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityImageBlock_value_addCases
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityImageTable_code_length_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageBlock
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matches_identityPreimageTable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageBlock_value_zero
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageBlock_value_succ
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageBlock_rawPreimage
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identityPreimageTable_code_length_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.matchesLookup_identity
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identity_singleton_scanner_nodes
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identity_singleton_pureWordFromTables_bounds
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.identity_singleton_convergence_fromTables
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.concrete_slotTable_nodes_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.concrete_blockTable_nodes_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.concrete_copyTable_nodes
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances.concrete_partialCleanupWordFromTables_bounds

end Tests.CouplingCPConcreteTableInstances
