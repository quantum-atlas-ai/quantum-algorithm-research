import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrimitiveTableBudget
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Explicit General-Parameter Concrete `TableBlock` Instances & End-to-End Instantiations

This module constructs four general-parameter (`m, B, R, J, o : ℕ`) primitive `TableBlock`
families purely from `TableBlock.input`, `TableBlock.push`, and `TableBlock.select`
(with zero `TableBlock.ofBlock` calls), proves their `General.Matches` correspondence with
the corresponding `GrandDAGBlock` families, and instantiates both the `H = 0` singleton
table endpoint (`GrandSingletonTableEndpoint`) and the general positive-height primitive
table budget pipeline (`RegisteredScanPrimitiveTableBudget`):
1. `constTable` / `constBlock` and `zeroTable` / `zeroBlock` (`1` internal node).
2. `unitPairTable` / `unitPairBlock` (`2` internal nodes, decoding to `(1, 1)` when `0 < B`).
3. `identityImageTable` / `identityImageBlock` (`0` internal nodes).
4. `identityPreimageTable` / `identityPreimageBlock` (`1` internal node).
5. End-to-end concrete instantiations:
   `identity_singleton_scanner_nodes` (`3 * m + 6` nodes),
   `identity_singleton_pureWordFromTables_bounds` (`5 * m ≤ W.length ≤ 95 * m + 210`),
   `identity_singleton_convergence_fromTables` (`≤ t * (95 * m + 210)` gates),
   and `concrete_slotTable_nodes_le`, `concrete_blockTable_nodes_le`,
   `concrete_copyTable_nodes`, and `concrete_partialCleanupWordFromTables_bounds`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan FixedAngle GrandObserved

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanFiniteSourcePlan
open RegisteredScanPrimitiveTableBudget GrandSingletonTableEndpoint
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## 1. Constant Table (`constTable` / `constBlock`) & Zero Table (`zeroTable` / `zeroBlock`) -/

/-- Constant-`v` semantic `GrandDAGBlock` with `m` inputs, `1` node, and `o` outputs. -/
def constBlock (m o : ℕ) (v : Bool) : GrandDAGBlock m (Fin o) :=
  ((GrandDAGBlock.input m).push (.constant v)).select (fun _ : Fin o => .inr ())

/-- Constant-`v` finite `TableBlock` with `m` inputs, `1` node, and `o` outputs,
constructed purely from `TableBlock.input`, `TableBlock.push`, and `TableBlock.select`
without `TableBlock.ofBlock`. -/
def constTable (m o : ℕ) (v : Bool) : TableBlock m o :=
  ((TableBlock.input m).push (.constant v)).select (fun _ : Fin o => Fin.natAdd m 0)

/-- Constant-`false` semantic `GrandDAGBlock` with `m` inputs, `1` node, and `o` outputs. -/
def zeroBlock (m o : ℕ) : GrandDAGBlock m (Fin o) :=
  constBlock m o false

/-- Constant-`false` finite `TableBlock` with `m` inputs, `1` node, and `o` outputs. -/
def zeroTable (m o : ℕ) : TableBlock m o :=
  constTable m o false

@[simp] theorem constBlock_nodes (m o : ℕ) (v : Bool) :
    (constBlock m o v).nodes = 1 := rfl

@[simp] theorem constTable_nodes (m o : ℕ) (v : Bool) :
    (constTable m o v).nodes = 1 := rfl

@[simp] theorem zeroBlock_nodes (m o : ℕ) :
    (zeroBlock m o).nodes = 1 := rfl

@[simp] theorem zeroTable_nodes (m o : ℕ) :
    (zeroTable m o).nodes = 1 := rfl

/-- `constTable m o v` matches `constBlock m o v` under `WireEnum.fin o`. -/
theorem matches_constTable (m o : ℕ) (v : Bool) :
    General.Matches (WireEnum.fin o) (constTable m o v) (constBlock m o v) := by
  have hp := TableBlock.matches_push (WireEnum.fin m) (TableBlock.input m)
    (GrandDAGBlock.input m) (.constant v) (TableBlock.matches_input m)
  exact TableBlock.matches_select ((WireEnum.fin m).sum WireEnum.unit) (WireEnum.fin o)
    _ _ (fun _ : Fin o => .inr ()) hp

/-- `zeroTable m o` matches `zeroBlock m o` under `WireEnum.fin o`. -/
theorem matches_zeroTable (m o : ℕ) :
    General.Matches (WireEnum.fin o) (zeroTable m o) (zeroBlock m o) :=
  matches_constTable m o false

@[simp] theorem constBlock_value (m o : ℕ) (v : Bool) (x : Reg m) (i : Fin o) :
    (constBlock m o v).value x i = v := by
  simp [constBlock, GrandDAGBlock.Op.value]

@[simp] theorem zeroBlock_value (m o : ℕ) (x : Reg m) (i : Fin o) :
    (zeroBlock m o).value x i = false :=
  constBlock_value m o false x i

/-- The finite-data gate word emitted by `constTable m o v` has length at most `30 + o`. -/
theorem constTable_code_length_le {m o L : ℕ} (v : Bool)
    (emb : Fin (m + (constTable m o v).nodes + o) ↪ Fin L) :
    ((constTable m o v).toData emb).code.length ≤ 30 + o := by
  have h := (constTable m o v).toData_code_length_le emb
  have hn : (constTable m o v).nodes = 1 := rfl
  omega

/-- The finite-data gate word emitted by `zeroTable m o` has length at most `30 + o`. -/
theorem zeroTable_code_length_le {m o L : ℕ}
    (emb : Fin (m + (zeroTable m o).nodes + o) ↪ Fin L) :
    ((zeroTable m o).toData emb).code.length ≤ 30 + o :=
  constTable_code_length_le false emb

/-! ## 2. Unit-Ratio / Unit-Probability Pair Table (`unitPairTable` / `unitPairBlock`) -/

/-- Wire selector for `unitPairBlock`: maps bit `0` and bit `B` (the LSBs of the
`B`-bit numerator and `B`-bit denominator) to the constant-`true` node `.inr ()`,
and all other bit positions to the constant-`false` node `.inl (.inr ())`. -/
def unitPairSelector (m B : ℕ) (i : Fin (2 * B)) : (Fin m ⊕ Unit) ⊕ Unit :=
  if i.val = 0 ∨ i.val = B then .inr () else .inl (.inr ())

/-- Semantic `GrandDAGBlock` emitting the `2 * B`-bit pair `(1, 1)` (for `0 < B`)
using `2` constant nodes. -/
def unitPairBlock (m B : ℕ) : GrandDAGBlock m (Fin (2 * B)) :=
  (((GrandDAGBlock.input m).push (.constant false)).push (.constant true)).select
    (unitPairSelector m B)

/-- Finite `TableBlock` counterpart of `unitPairBlock`, constructed without
`TableBlock.ofBlock`. -/
def unitPairTable (m B : ℕ) : TableBlock m (2 * B) :=
  let e0 := ((WireEnum.fin m).sum WireEnum.unit).sum WireEnum.unit
  (((TableBlock.input m).push (.constant false)).push (.constant true)).select
    (fun i : Fin (2 * B) => e0.toFin (unitPairSelector m B i))

@[simp] theorem unitPairBlock_nodes (m B : ℕ) :
    (unitPairBlock m B).nodes = 2 := rfl

@[simp] theorem unitPairTable_nodes (m B : ℕ) :
    (unitPairTable m B).nodes = 2 := rfl

/-- `unitPairTable m B` matches `unitPairBlock m B` under `WireEnum.fin (2 * B)`. -/
theorem matches_unitPairTable (m B : ℕ) :
    General.Matches (WireEnum.fin (2 * B)) (unitPairTable m B) (unitPairBlock m B) := by
  have h1 := TableBlock.matches_push (WireEnum.fin m) (TableBlock.input m)
    (GrandDAGBlock.input m) (.constant false) (TableBlock.matches_input m)
  have h2 := TableBlock.matches_push ((WireEnum.fin m).sum WireEnum.unit) _ _
    (.constant true) h1
  exact TableBlock.matches_select (((WireEnum.fin m).sum WireEnum.unit).sum WireEnum.unit)
    (WireEnum.fin (2 * B)) _ _ (unitPairSelector m B) h2

@[simp] theorem unitPairBlock_value (m B : ℕ) (x : Reg m) (i : Fin (2 * B)) :
    (unitPairBlock m B).value x i = decide (i.val = 0 ∨ i.val = B) := by
  by_cases h : i.val = 0 ∨ i.val = B <;>
    simp [unitPairBlock, unitPairSelector, h, GrandDAGBlock.Op.value]

private theorem lsb_one_of_pos (B : ℕ) (hB : 0 < B) :
    booleanWordLSBValue B (fun i : Fin B => decide (i.val = 0)) = 1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
  rw [boolean_word_lsb_value, Fin.sum_univ_succ]
  simp

/-- For any positive bit width `0 < B`, `unitPairBlock m B` decodes to the
numerator/denominator pair `(1, 1)` on every input `x`. -/
theorem unitPairBlock_decodePair (m B : ℕ) (hB : 0 < B) (x : Reg m) :
    GrandDAGCounts.decodePair ((unitPairBlock m B).value x) = (1, 1) := by
  have hlo : ((unitPairBlock m B).value x ∘ GrandDAGCounts.lo B) =
      (fun i : Fin B => decide (i.val = 0)) := by
    funext i
    simp only [Function.comp_apply, unitPairBlock_value, GrandDAGCounts.lo,
      decide_eq_decide]
    have hi := i.isLt
    omega
  have hhi : ((unitPairBlock m B).value x ∘ GrandDAGCounts.hi B) =
      (fun i : Fin B => decide (i.val = 0)) := by
    funext i
    simp only [Function.comp_apply, unitPairBlock_value, GrandDAGCounts.hi,
      decide_eq_decide]
    omega
  simp only [GrandDAGCounts.decodePair, hlo, hhi, lsb_one_of_pos B hB]

/-- The finite-data gate word emitted by `unitPairTable m B` has length at most `60 + 2 * B`. -/
theorem unitPairTable_code_length_le {m B L : ℕ}
    (emb : Fin (m + (unitPairTable m B).nodes + 2 * B) ↪ Fin L) :
    ((unitPairTable m B).toData emb).code.length ≤ 60 + 2 * B := by
  have h := (unitPairTable m B).toData_code_length_le emb
  have hn : (unitPairTable m B).nodes = 2 := rfl
  omega

/-! ## 3. Identity Image Table (`identityImageTable` / `identityImageBlock`) -/

/-- Identity image semantic `GrandDAGBlock`: projects the first `m` state wires
out of `m + R` state-plus-seed wires using `0` internal nodes. -/
def identityImageBlock (m R : ℕ) : GrandDAGBlock (m + R) (Fin m) :=
  (GrandDAGBlock.input (m + R)).select (fun i : Fin m => Fin.castAdd R i)

/-- Finite `TableBlock` counterpart of `identityImageBlock`, constructed purely
from `TableBlock.input` and `TableBlock.select` with `0` internal nodes. -/
def identityImageTable (m R : ℕ) : TableBlock (m + R) m :=
  (TableBlock.input (m + R)).select (fun i : Fin m => Fin.castAdd R i)

@[simp] theorem identityImageBlock_nodes (m R : ℕ) :
    (identityImageBlock m R).nodes = 0 := rfl

@[simp] theorem identityImageTable_nodes (m R : ℕ) :
    (identityImageTable m R).nodes = 0 := rfl

/-- `identityImageTable m R` matches `identityImageBlock m R` under `WireEnum.fin m`. -/
theorem matches_identityImageTable (m R : ℕ) :
    General.Matches (WireEnum.fin m) (identityImageTable m R) (identityImageBlock m R) :=
  TableBlock.matches_select (WireEnum.fin (m + R)) (WireEnum.fin m)
    (TableBlock.input (m + R)) (GrandDAGBlock.input (m + R))
    (fun i : Fin m => Fin.castAdd R i) (TableBlock.matches_input (m + R))

@[simp] theorem identityImageBlock_value (m R : ℕ) (x : Reg (m + R)) (i : Fin m) :
    (identityImageBlock m R).value x i = x (Fin.castAdd R i) := rfl

@[simp] theorem identityImageBlock_value_addCases (m R : ℕ)
    (a : Reg m) (r : Reg R) (i : Fin m) :
    (identityImageBlock m R).value (Fin.addCases a r) i = a i := by
  simp [identityImageBlock]

/-- The finite-data gate word emitted by `identityImageTable m R` has length at most `m`. -/
theorem identityImageTable_code_length_le {m R L : ℕ}
    (emb : Fin ((m + R) + (identityImageTable m R).nodes + m) ↪ Fin L) :
    ((identityImageTable m R).toData emb).code.length ≤ m := by
  have h := (identityImageTable m R).toData_code_length_le emb
  have hn : (identityImageTable m R).nodes = 0 := rfl
  omega

/-! ## 4. Identity Preimage Table (`identityPreimageTable` / `identityPreimageBlock`) -/

/-- Wire selector for `identityPreimageBlock`: output `0` is the validity flag
`.inr ()` (`true`), and output `i.succ` is state input wire `i`. -/
def identityPreimageSelector (m R J : ℕ) (k : Fin (m + 1)) :
    Fin (m + R + J) ⊕ Unit :=
  Fin.cases (.inr ()) (fun i : Fin m => .inl (Fin.castAdd J (Fin.castAdd R i))) k

/-- Identity preimage semantic `GrandDAGBlock` (`GrandDAGScan.Preimage m R J`)
with `1` internal constant-`true` node. -/
def identityPreimageBlock (m R J : ℕ) : GrandDAGScan.Preimage m R J :=
  ((GrandDAGBlock.input (m + R + J)).push (.constant true)).select
    (identityPreimageSelector m R J)

/-- Finite `TableBlock` counterpart of `identityPreimageBlock`, constructed without
`TableBlock.ofBlock`. -/
def identityPreimageTable (m R J : ℕ) : TableBlock (m + R + J) (m + 1) :=
  let e0 := (WireEnum.fin (m + R + J)).sum WireEnum.unit
  ((TableBlock.input (m + R + J)).push (.constant true)).select
    (fun k : Fin (m + 1) => e0.toFin (identityPreimageSelector m R J k))

@[simp] theorem identityPreimageBlock_nodes (m R J : ℕ) :
    (identityPreimageBlock m R J).nodes = 1 := rfl

@[simp] theorem identityPreimageTable_nodes (m R J : ℕ) :
    (identityPreimageTable m R J).nodes = 1 := rfl

/-- `identityPreimageTable m R J` matches `identityPreimageBlock m R J`
under `WireEnum.fin (m + 1)`. -/
theorem matches_identityPreimageTable (m R J : ℕ) :
    General.Matches (WireEnum.fin (m + 1))
      (identityPreimageTable m R J) (identityPreimageBlock m R J) := by
  have hp := TableBlock.matches_push (WireEnum.fin (m + R + J))
    (TableBlock.input (m + R + J)) (GrandDAGBlock.input (m + R + J))
    (.constant true) (TableBlock.matches_input (m + R + J))
  exact TableBlock.matches_select ((WireEnum.fin (m + R + J)).sum WireEnum.unit)
    (WireEnum.fin (m + 1)) _ _ (identityPreimageSelector m R J) hp

@[simp] theorem identityPreimageBlock_value_zero (m R J : ℕ) (x : Reg (m + R + J)) :
    (identityPreimageBlock m R J).value x 0 = true := by
  simp [identityPreimageBlock, identityPreimageSelector, GrandDAGBlock.Op.value]

@[simp] theorem identityPreimageBlock_value_succ (m R J : ℕ)
    (x : Reg (m + R + J)) (i : Fin m) :
    (identityPreimageBlock m R J).value x i.succ =
      x (Fin.castAdd J (Fin.castAdd R i)) := by
  simp [identityPreimageBlock, identityPreimageSelector]

@[simp] theorem identityPreimageBlock_rawPreimage {n κ m R J : ℕ}
    (a : Fin n) (r : Fin κ) (j : Fin (2 ^ J)) (i : Fin m) :
    (identityPreimageBlock m R J).value
      (GrandDAGScan.sourcePreInput (b := m) (R := R) (J := J) a r j) i.succ =
      GrandDAGScan.bits m a.val i := by
  simp [GrandDAGScan.sourcePreInput, GrandDAGScan.stateSeed]

/-- The finite-data gate word emitted by `identityPreimageTable m R J` has length
at most `31 + m`. -/
theorem identityPreimageTable_code_length_le {m R J L : ℕ}
    (emb : Fin ((m + R + J) + (identityPreimageTable m R J).nodes + (m + 1)) ↪ Fin L) :
    ((identityPreimageTable m R J).toData emb).code.length ≤ 31 + m := by
  have h := (identityPreimageTable m R J).toData_code_length_le emb
  have hn : (identityPreimageTable m R J).nodes = 1 := rfl
  omega

/-- Any identity grand representation (`G.image r x = x`) and identity slot lookup
(`lookup a r j = some a`) satisfy `GrandDAGScan.MatchesLookup` with respect to
`identityImageBlock m R` and `identityPreimageBlock m R J`. -/
theorem matchesLookup_identity {n κ m R J : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
    (hN : n ≤ 2 ^ m) (hR : κ ≤ 2 ^ R)
    (himg : ∀ r x, G.image r x = x)
    (hlookup : ∀ a r j, lookup a r j = some a) :
    GrandDAGScan.MatchesLookup G lookup
      (identityImageBlock m R) (identityPreimageBlock m R J) where
  state_capacity := hN
  seed_capacity := hR
  image_value := fun r x i => by
    rw [himg r x]
    simp [GrandDAGScan.stateSeed]
  pre_flag := fun a r j => by
    rw [hlookup a r j]
    simp
  pre_raw := fun a r j x hx i => by
    rw [hlookup a r j, Option.some.injEq] at hx
    subst hx
    exact identityPreimageBlock_rawPreimage a r j i

/-! ## 5. End-to-End Concrete Instantiations (`H = 0` Singleton & Positive-Height Pipelines) -/

/-- Exact node count of the `H = 0` (`R = 0, J = 0`) cleanup scanner table
instantiated on `identityImageTable m 0` and `identityPreimageTable m 0 0`:
`(GrandDAGScan.blockTable (J := 0) (identityImageTable m 0) (identityPreimageTable m 0 0)).nodes = 3 * m + 6`. -/
theorem identity_singleton_scanner_nodes (m : ℕ) :
    (GrandDAGScan.blockTable (J := 0)
      (identityImageTable m 0) (identityPreimageTable m 0 0)).nodes = 3 * m + 6 := by
  rw [GrandSingletonTableEndpoint.blockTable_zero_nodes]
  simp only [identityImageTable_nodes, identityPreimageTable_nodes]
  omega

/-- Unconditional legality and gate-count bounds (`5 * m ≤ W.length ≤ 95 * m + 210`)
for the pure-table `H = 0` singleton word instantiated on `identityImageTable m 0`
and `identityPreimageTable m 0 0`. -/
theorem identity_singleton_pureWordFromTables_bounds {m L : ℕ}
    (eT : GrandDAGWord.Wires m 0 0 (identityPreimageTable m 0 0).nodes
      (GrandDAGScan.blockTable (J := 0)
        (identityImageTable m 0) (identityPreimageTable m 0 0)).nodes ↪ Fin L) :
    let W := GrandSingletonTableEndpoint.pureWordFromTables
      (identityImageTable m 0) (identityPreimageTable m 0 0) eT
    finiteWordLegal L W = true ∧
      QueryCount (finiteCodeCircuit L W) = 0 ∧
      GateCount (finiteCodeCircuit L W) = W.length ∧
      5 * m ≤ W.length ∧
      W.length ≤ 95 * m + 210 := by
  dsimp only
  have hr := GrandSingletonTableEndpoint.pureWordFromTables_resources
    (identityImageTable m 0) (identityPreimageTable m 0 0) eT
  have hi : (identityImageTable m 0).nodes = 0 := rfl
  have hp : (identityPreimageTable m 0 0).nodes = 1 := rfl
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_⟩
  have hle := hr.2.2.2.2
  omega

/-- Concrete `H = 0` multi-step density convergence endpoint instantiated on
`identityImageTable m 0` and `identityPreimageTable m 0 0`, with explicit gate count
at most `t * (95 * m + 210)`. -/
theorem identity_singleton_convergence_fromTables {n m L : ℕ} {S : CouplingSource (Fin n)}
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
    let chan := GrandSingletonTableEndpoint.repeatedChannelFromTables
      imageT image preT pre e himage hpre t
    let prog := GrandSingletonTableEndpoint.repeatedProgramFromTables
      imageT image preT pre e himage hpre t
    let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * u) ∧
      observedWellFormed prog ∧
      ∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates = t * (GrandSingletonTableEndpoint.wordFromTables
          imageT image preT pre e himage hpre).length ∧
        tr.gates ≤ t * (95 * m + 210) ∧
        tr.measurements = 0 := by
  dsimp only
  have hconv := GrandSingletonTableEndpoint.singleton_density_convergence_fromTables
    (identityImageTable m 0) (identityImageBlock m 0)
    (identityPreimageTable m 0 0) (identityPreimageBlock m 0 0)
    e (matches_identityImageTable m 0) (matches_identityPreimageTable m 0 0)
    G P hMatch π bg t ρ hρ c u hc hmass hsurv
  dsimp only at hconv
  refine ⟨hconv.1, hconv.2.1, hconv.2.2.1, ?_⟩
  intro ψ tr htr
  obtain ⟨hq, hg_eq, hg_le, hm⟩ := hconv.2.2.2 ψ tr htr
  have hi : (identityImageTable m 0).nodes = 0 := rfl
  have hp : (identityPreimageTable m 0 0).nodes = 1 := rfl
  refine ⟨hq, hg_eq, ?_, hm⟩
  exact hg_le.trans (Nat.mul_le_mul_left t (by omega))

/-- Concrete closed-form node bound for `GrandDAGCounts.slotTable` instantiated on
`(identityPreimageTable m R J, unitPairTable R B, unitPairTable (2 * m) B)`. -/
theorem concrete_slotTable_nodes_le {m B R J : ℕ} (κ k : ℕ) (hB : 0 < B)
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (GrandDAGCounts.slotTable κ (identityPreimageTable m R J)
      (unitPairTable R B) (unitPairTable (2 * m) B) k hB r j).nodes ≤
      22 * B ^ 2 + 63 * B + 20 * (k + 2 * B) ^ 2 + 6 * (k + 2 * B) + 3 * m + 20 := by
  have h := RegisteredScanPrimitiveTableBudget.slotTable_nodes_le κ
    (identityPreimageTable m R J) (unitPairTable R B) (unitPairTable (2 * m) B)
    k hB r j
  dsimp only [RegisteredScanPrimitiveTableBudget.slotTableNodeBound,
    identityPreimageTable_nodes, unitPairTable_nodes] at h
  omega

/-- Concrete closed-form node bound for `GrandDAGScan.blockTable` instantiated on
`(identityImageTable m R, identityPreimageTable m R J)`. -/
theorem concrete_blockTable_nodes_le (m R J : ℕ) :
    (GrandDAGScan.blockTable (J := J)
      (identityImageTable m R) (identityPreimageTable m R J)).nodes ≤
      1 + 2 ^ J * (3 * m + 3 * J + 5) := by
  have h := RegisteredScanPrimitiveTableBudget.blockTable_nodes_le (J := J)
    (identityImageTable m R) (identityPreimageTable m R J)
  dsimp only [RegisteredScanPrimitiveTableBudget.scannerTableNodeBound,
    identityImageTable_nodes, identityPreimageTable_nodes] at h
  have h_eq : 1 + 3 * m + 4 + 3 * J = 3 * m + 3 * J + 5 := by omega
  rw [h_eq] at h
  omega

/-- Exact node count of `GrandDAGScan.copyTable (identityPreimageTable m R J)`. -/
@[simp] theorem concrete_copyTable_nodes (m R J : ℕ) :
    (GrandDAGScan.copyTable (identityPreimageTable m R J)).nodes = 1 := by
  rw [GrandDAGScan.copyTable_nodes, identityPreimageTable_nodes]

/-- Unconditional positive-height concrete primitive budget bounds on the physical layout
width `L`, the table-lowered partial-cleanup word `W'`, the driver-loop bit budget
`budgetBits W' ws V j`, and the initial-emitter bit budget
`RegisteredScanInitialEmit.budget W' ws V j`, instantiated on
`(identityImageTable m R, identityPreimageTable m R J, unitPairTable R B, unitPairTable (2 * m) B)`
with zero external `General.Matches` premises. -/
theorem concrete_partialCleanupWordFromTables_bounds {m B R J p : ℕ} (κ k : ℕ)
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
    let W' := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables
      κ imageT image preT pre probT prob ratioT ratio
      k hB hcap b hb himage hpre hprob hratio
    let ws := GrandObserved.seedWires e
    let V := GrandReturned.swapWord e
    W' = RegisteredScanPartialCleanup.word g image pre b hb hcap ∧
      finiteWordLegal L W' = true ∧
      QueryCount (finiteCodeCircuit L W') = 0 ∧
      GateCount (finiteCodeCircuit L W') = W'.length ∧
      L ≤ RegisteredScanPrimitiveTableBudget.primitiveCleanupWidthBound
        imageT preT probT ratioT p k b ∧
      W'.length ≤ RegisteredScanPrimitiveTableBudget.primitiveWordGateBound
        imageT preT probT ratioT p k b ∧
      RegisteredScanDriverLoopStorage.budgetBits W' ws V j ≤
        RegisteredScanPrimitiveTableBudget.primitiveDriverBudgetBitsBound
          imageT preT probT ratioT p k b j ∧
      RegisteredScanInitialEmit.budget W' ws V j ≤
        RegisteredScanPrimitiveTableBudget.primitiveInitialEmitBudgetBound
          imageT preT probT ratioT p k b j := by
  dsimp only
  have heq := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables_eq
    κ (identityImageTable m R) (identityImageBlock m R)
    (identityPreimageTable m R J) (identityPreimageBlock m R J)
    (unitPairTable R B) (unitPairBlock R B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB hcap b hb
    (matches_identityImageTable m R) (matches_identityPreimageTable m R J)
    (matches_unitPairTable R B) (matches_unitPairTable (2 * m) B)
  have hres := RegisteredScanFiniteSourcePlan.partialCleanupWordFromTables_resources
    κ (identityImageTable m R) (identityImageBlock m R)
    (identityPreimageTable m R J) (identityPreimageBlock m R J)
    (unitPairTable R B) (unitPairBlock R B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB hcap b hb
    (matches_identityImageTable m R) (matches_identityPreimageTable m R J)
    (matches_unitPairTable R B) (matches_unitPairTable (2 * m) B)
  have hbud := RegisteredScanPrimitiveTableBudget.partialCleanupFromTables_primitive_budgets
    κ (identityImageTable m R) (identityImageBlock m R)
    (identityPreimageTable m R J) (identityPreimageBlock m R J)
    (unitPairTable R B) (unitPairBlock R B)
    (unitPairTable (2 * m) B) (unitPairBlock (2 * m) B)
    k hB hcap b hb
    (matches_identityImageTable m R) (matches_identityPreimageTable m R J)
    (matches_unitPairTable R B) (matches_unitPairTable (2 * m) B) j
  exact ⟨heq, hres.1, hres.2.1, hres.2.2.1,
    hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export GrandDAGConcreteTableInstances
  (constBlock constTable zeroBlock zeroTable
   constBlock_nodes constTable_nodes zeroBlock_nodes zeroTable_nodes
   matches_constTable matches_zeroTable constBlock_value zeroBlock_value
   constTable_code_length_le zeroTable_code_length_le
   unitPairSelector unitPairBlock unitPairTable
   unitPairBlock_nodes unitPairTable_nodes matches_unitPairTable
   unitPairBlock_value unitPairBlock_decodePair unitPairTable_code_length_le
   identityImageBlock identityImageTable
   identityImageBlock_nodes identityImageTable_nodes matches_identityImageTable
   identityImageBlock_value identityImageBlock_value_addCases
   identityImageTable_code_length_le
   identityPreimageSelector identityPreimageBlock identityPreimageTable
   identityPreimageBlock_nodes identityPreimageTable_nodes
   matches_identityPreimageTable identityPreimageBlock_value_zero
   identityPreimageBlock_value_succ identityPreimageBlock_rawPreimage
   identityPreimageTable_code_length_le matchesLookup_identity
   identity_singleton_scanner_nodes identity_singleton_pureWordFromTables_bounds
   identity_singleton_convergence_fromTables
   concrete_slotTable_nodes_le concrete_blockTable_nodes_le
   concrete_copyTable_nodes concrete_partialCleanupWordFromTables_bounds)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances
  (constBlock constTable zeroBlock zeroTable
   constBlock_nodes constTable_nodes zeroBlock_nodes zeroTable_nodes
   matches_constTable matches_zeroTable constBlock_value zeroBlock_value
   constTable_code_length_le zeroTable_code_length_le
   unitPairSelector unitPairBlock unitPairTable
   unitPairBlock_nodes unitPairTable_nodes matches_unitPairTable
   unitPairBlock_value unitPairBlock_decodePair unitPairTable_code_length_le
   identityImageBlock identityImageTable
   identityImageBlock_nodes identityImageTable_nodes matches_identityImageTable
   identityImageBlock_value identityImageBlock_value_addCases
   identityImageTable_code_length_le
   identityPreimageSelector identityPreimageBlock identityPreimageTable
   identityPreimageBlock_nodes identityPreimageTable_nodes
   matches_identityPreimageTable identityPreimageBlock_value_zero
   identityPreimageBlock_value_succ identityPreimageBlock_rawPreimage
   identityPreimageTable_code_length_le matchesLookup_identity
   identity_singleton_scanner_nodes identity_singleton_pureWordFromTables_bounds
   identity_singleton_convergence_fromTables
   concrete_slotTable_nodes_le concrete_blockTable_nodes_le
   concrete_copyTable_nodes concrete_partialCleanupWordFromTables_bounds)
end QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGConcreteTableInstances

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGConcreteTableInstances
  (constBlock constTable zeroBlock zeroTable
   constBlock_nodes constTable_nodes zeroBlock_nodes zeroTable_nodes
   matches_constTable matches_zeroTable constBlock_value zeroBlock_value
   constTable_code_length_le zeroTable_code_length_le
   unitPairSelector unitPairBlock unitPairTable
   unitPairBlock_nodes unitPairTable_nodes matches_unitPairTable
   unitPairBlock_value unitPairBlock_decodePair unitPairTable_code_length_le
   identityImageBlock identityImageTable
   identityImageBlock_nodes identityImageTable_nodes matches_identityImageTable
   identityImageBlock_value identityImageBlock_value_addCases
   identityImageTable_code_length_le
   identityPreimageSelector identityPreimageBlock identityPreimageTable
   identityPreimageBlock_nodes identityPreimageTable_nodes
   matches_identityPreimageTable identityPreimageBlock_value_zero
   identityPreimageBlock_value_succ identityPreimageBlock_rawPreimage
   identityPreimageTable_code_length_le matchesLookup_identity
   identity_singleton_scanner_nodes identity_singleton_pureWordFromTables_bounds
   identity_singleton_convergence_fromTables
   concrete_slotTable_nodes_le concrete_blockTable_nodes_le
   concrete_copyTable_nodes concrete_partialCleanupWordFromTables_bounds)
end QuantumAlgorithmResearch.CouplingCPCharacterization
