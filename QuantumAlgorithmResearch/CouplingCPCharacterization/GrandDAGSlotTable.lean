import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTableCombinators
import QuantumAlgorithmResearch.CouplingCPCharacterization.CountArrayOutputAddresses
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDividerData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! # Finite-Table Constructions for Source Count Slots, Count Arrays, and Cleanup Scanners

Constructs `TableBlock` representations of:
- `GrandDAGCounts.slot` (`slotTable`),
- `GrandDAGCounts.array` (`arrayTable`),
- `RegisteredScanSourceBank.leafArray` (`leafArrayTable`),
- `GrandDAGScan.block` (`blockTable`), and `pre.select Fin.succ` (`copyTable`),
directly from primitive `TableBlock` combinators (`input`, `select`, `push`,
`splice`, `store`, `tableStep`, `tableRun`, `count`, `equal`, `orAt`) without
`TableBlock.ofBlock`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem ofFn_finCast {α : Type} {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₂ → α) :
    List.ofFn (fun j : Fin n₁ => f (Fin.cast h j)) = List.ofFn f := by
  subst h
  rfl

namespace GrandDAGCounts
open GrandDAGBlock GrandDAGScan
variable {b B R J k : ℕ}

/-- Nested disjoint-sum type isomorphic to `Signal b B`. -/
abbrev SignalSum (b B : ℕ) :=
  ((((((((((Fin b ⊕ Bool) ⊕ Fin (2 * B)) ⊕ Fin (b + 1)) ⊕ Fin B) ⊕ Unit) ⊕ Unit)
    ⊕ Fin b) ⊕ Fin (2 * B)) ⊕ Fin (2 * B)) ⊕ Fin (2 * B))

/-- Total wire count of `Signal b B`. -/
def signalWidth (b B : ℕ) : ℕ :=
  b + 2 + 2 * B + (b + 1) + B + 1 + 1 + b + 2 * B + 2 * B + 2 * B

/-- Canonical equivalence between `Signal b B` and `SignalSum b B`. -/
def signalEquiv (b B : ℕ) : Signal b B ≃ SignalSum b B where
  toFun
    | .old i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i)))))))))
    | .constant v => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))
    | .probability i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))
    | .preimage i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))
    | .clipped i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))
    | .nonzero => .inl (.inl (.inl (.inl (.inl (.inr ())))))
    | .active => .inl (.inl (.inl (.inl (.inr ()))))
    | .safe i => .inl (.inl (.inl (.inr i)))
    | .ratio i => .inl (.inl (.inr i))
    | .numerator i => .inl (.inr i)
    | .denominator i => .inr i
  invFun
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i))))))))) => .old i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))) => .constant v
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))) => .probability i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))) => .preimage i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))) => .clipped i
    | .inl (.inl (.inl (.inl (.inl (.inr _))))) => .nonzero
    | .inl (.inl (.inl (.inl (.inr _)))) => .active
    | .inl (.inl (.inl (.inr i))) => .safe i
    | .inl (.inl (.inr i)) => .ratio i
    | .inl (.inr i) => .numerator i
    | .inr i => .denominator i
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ((((((((((i | v) | i) | i) | i) | ⟨⟩) | ⟨⟩) | i) | i) | i) | i) <;> rfl

/-- Finite wire enumeration of `Signal b B`. -/
def signalEnum (b B : ℕ) : WireEnum (Signal b B) (signalWidth b B) :=
  WireEnum.equiv (signalEquiv b B)
    (((((((((((WireEnum.fin b).sum WireEnum.bool).sum (WireEnum.fin (2 * B))).sum
      (WireEnum.fin (b + 1))).sum (WireEnum.fin B)).sum WireEnum.unit).sum WireEnum.unit).sum
      (WireEnum.fin b)).sum (WireEnum.fin (2 * B))).sum (WireEnum.fin (2 * B))).sum
      (WireEnum.fin (2 * B)))

def slotInitSel (b B : ℕ) (s : Signal b B) : (Fin b ⊕ Unit) ⊕ Unit :=
  match s with
  | .old i => .inl (.inl i)
  | .constant false => .inl (.inr ())
  | .constant true => .inr ()
  | _ => .inl (.inr ())

/-- Finite-table counterpart of `GrandDAGCounts.initial`. -/
def slotInitialTable (b B : ℕ) : TableBlock b (signalWidth b B) :=
  let e0 := ((WireEnum.fin b).sum WireEnum.unit).sum WireEnum.unit
  let g := ((TableBlock.input b).push (.constant false)).push (.constant true)
  g.select (fun j => e0.toFin (slotInitSel b B ((signalEnum b B).ofFin j)))

@[simp] theorem slotInitialTable_nodes (b B : ℕ) :
    (slotInitialTable b B).nodes = 2 := rfl

theorem matches_slotInitialTable (b B : ℕ) :
    General.Matches (signalEnum b B) (slotInitialTable b B) (initial b B) := by
  have h1 := matches_push (WireEnum.fin b) (TableBlock.input b)
    (GrandDAGBlock.input b) (.constant false) (matches_input b)
  have h2 := matches_push ((WireEnum.fin b).sum WireEnum.unit) _ _ (.constant true) h1
  exact matches_select (((WireEnum.fin b).sum WireEnum.unit).sum WireEnum.unit)
    (signalEnum b B) _ _ (slotInitSel b B) h2

/-- Finite-table step program for `GrandDAGCounts.program`. -/
def slotProgramTable (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) : List (TableStep (Signal b B)) :=
  [.call probT (seedArgs r) putProbability,
   .call preT (preArgs r j) putPreimage,
   .clip (Signal.probability ∘ lo B) (Signal.probability ∘ hi B) putClipped,
   .nonzero Signal.clipped putNonzero,
   .conj (.preimage 0) .nonzero putActive,
   .mux (fun i => .preimage i.succ) Signal.old .active putSafe,
   .call ratioT (pair b Signal.safe Signal.old) putRatio,
   .mul Signal.clipped (Signal.ratio ∘ lo B) putNumerator,
   .mul (Signal.probability ∘ hi B) (Signal.ratio ∘ hi B) putDenominator,
   .mux Signal.numerator (fun _ => .constant false) .active putNumerator,
   .mux Signal.denominator (fun i => .constant (decide (i.val = 0))) .active putDenominator]

theorem matches_slotProgramTable
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    List.Forall₂ TableStep.Matches
      (slotProgramTable preT probT ratioT r j)
      (program pre prob ratio r j) :=
  .cons (.call _ _ _ _ hprob)
    (.cons (.call _ _ _ _ hpre)
    (.cons (.clip _ _ _)
    (.cons (.nonzero _ _)
    (.cons (.conj _ _ _)
    (.cons (.mux _ _ _ _)
    (.cons (.call _ _ _ _ hratio)
    (.cons (.mul _ _ _)
    (.cons (.mul _ _ _)
    (.cons (.mux _ _ _ _)
    (.cons (.mux _ _ _ _) .nil))))))))))

/-- Finite-table counterpart of `GrandDAGCounts.beforeCount`. -/
def beforeCountTable (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) : TableBlock b (signalWidth b B) :=
  (slotInitialTable b B).tableRun (signalEnum b B) (slotProgramTable preT probT ratioT r j)

theorem beforeCountTable_nodes
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (beforeCountTable preT probT ratioT r j).nodes =
      probT.nodes + preT.nodes + ratioT.nodes +
        2 * (booleanWordMulProgram B).nodes + 35 * B + 3 * b + 9 := by
  simp only [beforeCountTable, TableBlock.tableRun_nodes, slotInitialTable_nodes,
    slotProgramTable, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    TableStep.nodeCost]
  ring

theorem matches_beforeCountTable
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    General.Matches (signalEnum b B)
      (beforeCountTable preT probT ratioT r j)
      (beforeCount pre prob ratio r j) :=
  matches_tableRun (signalEnum b B) (slotInitialTable b B) (initial b B)
    (slotProgramTable preT probT ratioT r j) (program pre prob ratio r j)
    (matches_slotInitialTable b B)
    (matches_slotProgramTable preT pre probT prob ratioT ratio r j hpre hprob hratio)

/-- Finite-table counterpart of `GrandDAGCounts.slot`. -/
def slotTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    TableBlock b (k + 1) :=
  let e := signalEnum b B
  if r.val < κ then
    ((beforeCountTable preT probT ratioT r j).count k (show 0 < 2 * B by omega)
      (e.toFin ∘ Signal.numerator) (e.toFin ∘ Signal.denominator)).select
      (fun i => (e.sum (WireEnum.fin (k + 1))).toFin (.inr ((WireEnum.fin (k + 1)).ofFin i)))
  else
    (slotInitialTable b B).select
      (fun i => e.toFin ((fun _ : Fin (k + 1) => Signal.constant false)
        ((WireEnum.fin (k + 1)).ofFin i)))

theorem matches_slotTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    General.Matches (WireEnum.fin (k + 1))
      (slotTable κ preT probT ratioT k hB r j)
      (slot κ pre prob ratio k hB r j) := by
  unfold slotTable slot
  split_ifs with hr
  · exact matches_select ((signalEnum b B).sum (WireEnum.fin (k + 1))) (WireEnum.fin (k + 1))
      _ _ Sum.inr
      (matches_count (signalEnum b B) _ _ k (show 0 < 2 * B by omega)
        Signal.numerator Signal.denominator
        (matches_beforeCountTable preT pre probT prob ratioT ratio r j hpre hprob hratio))
  · exact matches_select (signalEnum b B) (WireEnum.fin (k + 1)) _ _
      (fun _ => .constant false) (matches_slotInitialTable b B)

theorem slotTable_nodes (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (slotTable κ preT probT ratioT k hB r j).nodes =
      if r.val < κ then
        probT.nodes + preT.nodes + ratioT.nodes +
          2 * (booleanWordMulProgram B).nodes +
          (booleanWordDivProgram (k + 2 * B)).nodes +
          (k + 2 * B) + 61 * B + 3 * b + 12
      else 2 := by
  by_cases hr : r.val < κ
  · simp [slotTable, hr, beforeCountTable_nodes]
    omega
  · simp [slotTable, hr]

theorem slotTable_nodes_eq (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J))
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (slotTable κ preT probT ratioT k hB r j).nodes =
      (slot κ pre prob ratio k hB r j).nodes :=
  (matches_slotTable κ preT pre probT prob ratioT ratio k hB r j
    hpre hprob hratio).nodes_eq

@[simp] theorem slotTable_outs_length (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) (r : Fin (2 ^ R)) (j : Fin (2 ^ J)) :
    (slotTable κ preT probT ratioT k hB r j).outs.length = k + 1 :=
  TableBlock.outs_length _

/-- Canonical equivalence between `ArrayWire b R J k` and `Fin b ⊕ Fin (OutputWidth R J k)`. -/
def arrayWireEquiv (b R J k : ℕ) :
    ArrayWire b R J k ≃ Fin b ⊕ Fin (OutputWidth R J k) where
  toFun
    | .old i => .inl i
    | .count p i => .inr (index p i)
  invFun
    | .inl i => .old i
    | .inr j => .count (address j).1 (address j).2
  left_inv w := by
    cases w with
    | old i => rfl
    | count p i => simp
  right_inv x := by
    cases x with
    | inl i => rfl
    | inr j => simp

/-- Finite wire enumeration of `ArrayWire b R J k`. -/
def arrayWireEnum (b R J k : ℕ) :
    WireEnum (ArrayWire b R J k) (b + OutputWidth R J k) :=
  WireEnum.equiv (arrayWireEquiv b R J k)
    ((WireEnum.fin b).sum (WireEnum.fin (OutputWidth R J k)))

def arrayInitSel (b R J k : ℕ) (s : ArrayWire b R J k) : Fin b ⊕ Unit :=
  match s with
  | .old i => .inl i
  | .count _ _ => .inr ()

/-- Finite-table counterpart of `GrandDAGCounts.arrayInitial`. -/
def arrayInitialTable (b R J k : ℕ) : TableBlock b (b + OutputWidth R J k) :=
  let e0 := (WireEnum.fin b).sum WireEnum.unit
  let e := arrayWireEnum b R J k
  ((TableBlock.input b).push (.constant false)).select
    (fun j => e0.toFin (arrayInitSel b R J k (e.ofFin j)))

@[simp] theorem arrayInitialTable_nodes (b R J k : ℕ) :
    (arrayInitialTable b R J k).nodes = 1 := rfl

theorem matches_arrayInitialTable (b R J k : ℕ) :
    General.Matches (arrayWireEnum b R J k)
      (arrayInitialTable b R J k) (arrayInitial b R J k) :=
  matches_select ((WireEnum.fin b).sum WireEnum.unit) (arrayWireEnum b R J k)
    _ _ (arrayInitSel b R J k)
    (matches_push (WireEnum.fin b) (TableBlock.input b) (GrandDAGBlock.input b)
      (.constant false) (matches_input b))

def addSlotSel (b R J k : ℕ) (p : Position R J) (s : ArrayWire b R J k) :
    ArrayWire b R J k ⊕ Fin (k + 1) :=
  match s with
  | .old i => .inl (.old i)
  | .count q i => if q = p then .inr i else .inl (.count q i)

/-- Finite-table counterpart of `GrandDAGCounts.addSlot`. -/
def addSlotTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k)) (p : Position R J) :
    TableBlock b (b + OutputWidth R J k) :=
  let e := arrayWireEnum b R J k
  let h := t.splice (slotTable κ preT probT ratioT k hB p.1 p.2)
    (fun i => e.toFin (.old i))
  h.select (fun j => (e.sum (WireEnum.fin (k + 1))).toFin
    (addSlotSel b R J k p (e.ofFin j)))

@[simp] theorem addSlotTable_nodes (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k)) (p : Position R J) :
    (addSlotTable κ preT probT ratioT k hB t p).nodes =
      t.nodes + (slotTable κ preT probT ratioT k hB p.1 p.2).nodes := rfl

theorem matches_addSlotTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k))
    (g : GrandDAGBlock b (ArrayWire b R J k))
    (p : Position R J)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ht : General.Matches (arrayWireEnum b R J k) t g) :
    General.Matches (arrayWireEnum b R J k)
      (addSlotTable κ preT probT ratioT k hB t p)
      (addSlot κ pre prob ratio k hB g p) :=
  matches_select ((arrayWireEnum b R J k).sum (WireEnum.fin (k + 1)))
    (arrayWireEnum b R J k) _ _ (addSlotSel b R J k p)
    (matches_splice (arrayWireEnum b R J k) (WireEnum.fin (k + 1))
      t g (slotTable κ preT probT ratioT k hB p.1 p.2)
      (slot κ pre prob ratio k hB p.1 p.2) ArrayWire.old ht
      (matches_slotTable κ preT pre probT prob ratioT ratio k hB p.1 p.2
        hpre hprob hratio))

/-- Finite-table counterpart of `GrandDAGCounts.arrayLoop`. -/
def arrayLoopTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k)) :
    List (Position R J) → TableBlock b (b + OutputWidth R J k)
  | [] => t
  | p :: ps => arrayLoopTable κ preT probT ratioT k hB
      (addSlotTable κ preT probT ratioT k hB t p) ps

@[simp] theorem arrayLoopTable_nodes (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k)) (ps : List (Position R J)) :
    (arrayLoopTable κ preT probT ratioT k hB t ps).nodes =
      t.nodes + (ps.map (fun p => (slotTable κ preT probT ratioT k hB p.1 p.2).nodes)).sum := by
  induction ps generalizing t with
  | nil => simp [arrayLoopTable]
  | cons p ps ih =>
      simp only [arrayLoopTable, ih, addSlotTable_nodes, List.map_cons, List.sum_cons]
      omega

theorem matches_arrayLoopTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B)
    (t : TableBlock b (b + OutputWidth R J k))
    (g : GrandDAGBlock b (ArrayWire b R J k))
    (ps : List (Position R J))
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio)
    (ht : General.Matches (arrayWireEnum b R J k) t g) :
    General.Matches (arrayWireEnum b R J k)
      (arrayLoopTable κ preT probT ratioT k hB t ps)
      (arrayLoop κ pre prob ratio k hB g ps) := by
  induction ps generalizing t g with
  | nil => exact ht
  | cons p ps ih =>
      exact ih _ _ (matches_addSlotTable κ preT pre probT prob ratioT ratio k hB
        t g p hpre hprob hratio ht)

/-- Finite-table counterpart of `GrandDAGCounts.array`. -/
def arrayTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) : TableBlock b (OutputWidth R J k) :=
  let e := arrayWireEnum b R J k
  let eOut := WireEnum.fin (OutputWidth R J k)
  (arrayLoopTable κ preT probT ratioT k hB (arrayInitialTable b R J k) (positions R J)).select
    (fun j => e.toFin ((fun i => ArrayWire.count (address i).1 (address i).2) (eOut.ofFin j)))

theorem arrayTable_nodes (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) :
    (arrayTable κ preT probT ratioT k hB).nodes =
      1 + ((positions R J).map (fun p =>
        (slotTable κ preT probT ratioT k hB p.1 p.2).nodes)).sum := by
  simp [arrayTable]

theorem matches_arrayTable (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    General.Matches (WireEnum.fin (OutputWidth R J k))
      (arrayTable κ preT probT ratioT k hB)
      (array κ pre prob ratio k hB) :=
  matches_select (arrayWireEnum b R J k) (WireEnum.fin (OutputWidth R J k))
    _ _ (fun i => .count (address i).1 (address i).2)
    (matches_arrayLoopTable κ preT pre probT prob ratioT ratio k hB
      (arrayInitialTable b R J k) (arrayInitial b R J k) (positions R J)
      hpre hprob hratio (matches_arrayInitialTable b R J k))

theorem arrayTable_nodes_eq (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (arrayTable κ preT probT ratioT k hB).nodes =
      (array κ pre prob ratio k hB).nodes :=
  (matches_arrayTable κ preT pre probT prob ratioT ratio k hB
    hpre hprob hratio).nodes_eq

@[simp] theorem arrayTable_outs_length (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * b) (2 * B))
    (k : ℕ) (hB : 0 < B) :
    (arrayTable κ preT probT ratioT k hB).outs.length = OutputWidth R J k :=
  TableBlock.outs_length _

theorem arrayTable_outs_eq_outputAddresses (κ : ℕ)
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * b) (2 * B)) (ratio : GrandDAGBlock (2 * b) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (arrayTable κ preT probT ratioT k hB).outs =
      outputAddresses κ pre prob ratio k hB := by
  rw [TableBlock.outs_eq_of_matches_fin
    (matches_arrayTable κ preT pre probT prob ratioT ratio k hB hpre hprob hratio),
    outputAddresses_eq]

end GrandDAGCounts

namespace RegisteredScanSourceBank
open RegisteredScanMass

/-- Finite-table counterpart of `RegisteredScanSourceBank.leafArray`. -/
def leafArrayTable {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    TableBlock m (slots p * (k + 1)) :=
  (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).select
    (Fin.cast (output_width hcap).symm)

@[simp] theorem leafArrayTable_nodes {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    (leafArrayTable κ preT probT ratioT k hB hcap).nodes =
      (GrandDAGCounts.arrayTable κ preT probT ratioT k hB).nodes := rfl

theorem matches_leafArrayTable {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    General.Matches (WireEnum.fin (slots p * (k + 1)))
      (leafArrayTable κ preT probT ratioT k hB hcap)
      (leafArray κ pre prob ratio k hB hcap) :=
  matches_select (WireEnum.fin (GrandDAGCounts.OutputWidth R J k))
    (WireEnum.fin (slots p * (k + 1))) _ _
    (Fin.cast (output_width hcap).symm)
    (GrandDAGCounts.matches_arrayTable κ preT pre probT prob ratioT ratio k hB
      hpre hprob hratio)

theorem leafArrayTable_nodes_eq {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (leafArrayTable κ preT probT ratioT k hB hcap).nodes =
      (leafArray κ pre prob ratio k hB hcap).nodes :=
  (matches_leafArrayTable κ preT pre probT prob ratioT ratio k hB hcap
    hpre hprob hratio).nodes_eq

@[simp] theorem leafArrayTable_outs_length {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1))
    (probT : TableBlock R (2 * B))
    (ratioT : TableBlock (2 * m) (2 * B))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) :
    (leafArrayTable κ preT probT ratioT k hB hcap).outs.length =
      slots p * (k + 1) :=
  TableBlock.outs_length _

theorem leafArrayTable_outs_eq_outputAddresses {m B R J p : ℕ} (κ : ℕ)
    (preT : TableBlock (m + R + J) (m + 1)) (pre : GrandDAGScan.Preimage m R J)
    (probT : TableBlock R (2 * B)) (prob : GrandDAGBlock R (Fin (2 * B)))
    (ratioT : TableBlock (2 * m) (2 * B)) (ratio : GrandDAGBlock (2 * m) (Fin (2 * B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
    (hpre : General.Matches (WireEnum.fin (m + 1)) preT pre)
    (hprob : General.Matches (WireEnum.fin (2 * B)) probT prob)
    (hratio : General.Matches (WireEnum.fin (2 * B)) ratioT ratio) :
    (leafArrayTable κ preT probT ratioT k hB hcap).outs =
      GrandDAGCounts.outputAddresses κ pre prob ratio k hB := by
  have hm := matches_leafArrayTable κ preT pre probT prob ratioT ratio k hB hcap
    hpre hprob hratio
  rw [TableBlock.outs_eq_of_matches_fin hm, GrandDAGCounts.outputAddresses_eq]
  dsimp only [leafArray, GrandDAGBlock.select, Function.comp_def]
  exact ofFn_finCast (output_width hcap).symm
    (fun i => ((GrandDAGCounts.array κ pre prob ratio k hB).out i).val)

end RegisteredScanSourceBank

namespace GrandDAGScan
open GrandDAGBlock
variable {m b R J : ℕ}

/-- Canonical equivalence between `GrandScanWire b R J` and `(Fin (b + R) ⊕ Fin b) ⊕ Fin J`. -/
def scanWireEquiv (b R J : ℕ) :
    GrandScanWire b R J ≃ (Fin (b + R) ⊕ Fin b) ⊕ Fin J where
  toFun
    | .input i => .inl (.inl i)
    | .image i => .inl (.inr i)
    | .rank i => .inr i
  invFun
    | .inl (.inl i) => .input i
    | .inl (.inr i) => .image i
    | .inr i => .rank i
  left_inv w := by cases w <;> rfl
  right_inv x := by rcases x with ((i | i) | i) <;> rfl

/-- Total wire count of `GrandScanWire b R J`. -/
def scanWireWidth (b R J : ℕ) : ℕ := (b + R) + b + J

/-- Finite wire enumeration of `GrandScanWire b R J`. -/
def scanWireEnum (b R J : ℕ) :
    WireEnum (GrandScanWire b R J) (scanWireWidth b R J) :=
  WireEnum.equiv (scanWireEquiv b R J)
    (((WireEnum.fin (b + R)).sum (WireEnum.fin b)).sum (WireEnum.fin J))

def scanInitSel (b R J : ℕ) (w : GrandScanWire b R J) :
    (Fin (b + R) ⊕ Fin b) ⊕ Unit :=
  match w with
  | .input i => .inl (.inl i)
  | .image i => .inl (.inr i)
  | .rank _ => .inr ()

/-- Finite-table counterpart of `GrandDAGScan.initial`. -/
def initialTable (imageT : TableBlock (b + R) b) :
    TableBlock (b + R) (scanWireWidth b R J) :=
  let e0 := ((WireEnum.fin (b + R)).sum (WireEnum.fin b)).sum WireEnum.unit
  let e := scanWireEnum b R J
  let g := ((TableBlock.input (b + R)).splice imageT id).push (.constant false)
  g.select (fun j => e0.toFin (scanInitSel b R J (e.ofFin j)))

@[simp] theorem initialTable_nodes (imageT : TableBlock (b + R) b) :
    (initialTable (J := J) imageT).nodes = imageT.nodes + 1 := by
  simp [initialTable]

theorem matches_initialTable
    (imageT : TableBlock (b + R) b) (image : GrandDAGBlock (b + R) (Fin b))
    (himage : General.Matches (WireEnum.fin b) imageT image) :
    General.Matches (scanWireEnum b R J)
      (initialTable (J := J) imageT) (initial (J := J) image) :=
  matches_select (((WireEnum.fin (b + R)).sum (WireEnum.fin b)).sum WireEnum.unit)
    (scanWireEnum b R J) _ _ (scanInitSel b R J)
    (matches_push ((WireEnum.fin (b + R)).sum (WireEnum.fin b)) _ _ (.constant false)
      (matches_splice (WireEnum.fin (b + R)) (WireEnum.fin b)
        (TableBlock.input (b + R)) (GrandDAGBlock.input (b + R))
        imageT image id (matches_input (b + R)) himage))

def hitEqualPairs (b R J : ℕ) :
    List ((((GrandScanWire b R J ⊕ Unit) ⊕ Unit) ⊕ Fin (b + 1)) ×
      (((GrandScanWire b R J ⊕ Unit) ⊕ Unit) ⊕ Fin (b + 1))) :=
  (List.finRange b).map fun bit =>
    (.inl (.inl (.inl (.input (Fin.castAdd R bit)))), .inr bit.succ)

@[simp] theorem hitEqualPairs_length (b R J : ℕ) :
    (hitEqualPairs b R J).length = b := by
  simp [hitEqualPairs]

/-- Finite-table counterpart of `GrandDAGScan.hitBlock`. -/
def hitBlockTable (t : TableBlock m (scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (j : Fin (2 ^ J)) :
    TableBlock m (scanWireWidth b R J + 1) :=
  let ew := scanWireEnum b R J
  let ew1 := ew.sum WireEnum.unit
  let ew2 := ew1.sum WireEnum.unit
  let eq := ew2.sum (WireEnum.fin (b + 1))
  let ee := eq.sum WireEnum.unit
  let eh := ee.sum WireEnum.unit
  let q := ((t.push (.constant false)).push (.constant true)).splice preT
    (fun i => ew2.toFin (arguments j i))
  let e := q.equal ((hitEqualPairs b R J).map (fun p => (eq.toFin p.1, eq.toFin p.2)))
  let h := e.push (TableBlock.mapOp ee.toFin (.conj (.inl (.inr 0)) (.inr ())))
  h.select (fun k =>
    eh.toFin ((Sum.elim (fun i => .inl (.inl (.inl (.inl (.inl i))))) (fun _ => .inr ()))
      (ew1.ofFin k)))

@[simp] theorem hitBlockTable_nodes
    (t : TableBlock m (scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (j : Fin (2 ^ J)) :
    (hitBlockTable t preT j).nodes = t.nodes + preT.nodes + 3 * b + 4 := by
  simp [hitBlockTable]
  omega

theorem matches_hitBlockTable
    (t : TableBlock m (scanWireWidth b R J)) (g : GrandDAGBlock m (GrandScanWire b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (j : Fin (2 ^ J))
    (ht : General.Matches (scanWireEnum b R J) t g)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    General.Matches ((scanWireEnum b R J).sum WireEnum.unit)
      (hitBlockTable t preT j) (hitBlock g pre j) := by
  let ew := scanWireEnum b R J
  let ew1 := ew.sum WireEnum.unit
  let ew2 := ew1.sum WireEnum.unit
  let eq := ew2.sum (WireEnum.fin (b + 1))
  let ee := eq.sum WireEnum.unit
  let eh := ee.sum WireEnum.unit
  have h1 := matches_push ew t g (.constant false) ht
  have h2 := matches_push ew1 _ _ (.constant true) h1
  have hq := matches_splice ew2 (WireEnum.fin (b + 1)) _ _ preT pre (arguments j) h2 hpre
  have he := matches_equal eq _ _ (hitEqualPairs b R J) hq
  have hh := matches_push ee _ _ (.conj (.inl (.inr 0)) (.inr ())) he
  exact matches_select eh ew1 _ _
    (Sum.elim (fun i => .inl (.inl (.inl (.inl (.inl i))))) (fun _ => .inr ())) hh

/-- Finite-table counterpart of `GrandDAGScan.rankLoop`. -/
def rankLoopTable (t : TableBlock m (scanWireWidth b R J + 1)) (j : Fin (2 ^ J)) :
    List (Fin J) → TableBlock m (scanWireWidth b R J + 1)
  | [] => t
  | bit :: bits =>
      let e := (scanWireEnum b R J).sum WireEnum.unit
      rankLoopTable
        (if j.val.testBit bit.val then
          t.orAt (e.toFin (.inl (.rank bit))) (e.toFin (.inr ()))
        else t)
        j bits

theorem rankLoopTable_nodes_le
    (t : TableBlock m (scanWireWidth b R J + 1)) (j : Fin (2 ^ J))
    (bits : List (Fin J)) :
    (rankLoopTable t j bits).nodes ≤ t.nodes + 3 * bits.length := by
  induction bits generalizing t with
  | nil => simp [rankLoopTable]
  | cons bit bits ih =>
      dsimp only [rankLoopTable, List.length_cons]
      split_ifs with hbit
      · have h := ih (t.orAt (((scanWireEnum b R J).sum WireEnum.unit).toFin (.inl (.rank bit)))
          (((scanWireEnum b R J).sum WireEnum.unit).toFin (.inr ())))
        rw [TableBlock.orAt_nodes] at h
        omega
      · have h := ih t
        omega

theorem matches_rankLoopTable
    (t : TableBlock m (scanWireWidth b R J + 1))
    (g : GrandDAGBlock m (GrandScanWire b R J ⊕ Unit))
    (j : Fin (2 ^ J)) (bits : List (Fin J))
    (ht : General.Matches ((scanWireEnum b R J).sum WireEnum.unit) t g) :
    General.Matches ((scanWireEnum b R J).sum WireEnum.unit)
      (rankLoopTable t j bits) (rankLoop g j bits) := by
  induction bits generalizing t g with
  | nil => exact ht
  | cons bit bits ih =>
      dsimp only [rankLoopTable, rankLoop]
      split_ifs with hbit
      · exact ih _ _ (matches_orAt ((scanWireEnum b R J).sum WireEnum.unit)
          t g (.inl (.rank bit)) (.inr ()) ht)
      · exact ih t g ht

/-- Finite-table counterpart of `GrandDAGScan.step`. -/
def stepTable (t : TableBlock m (scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (j : Fin (2 ^ J)) :
    TableBlock m (scanWireWidth b R J) :=
  let ew := scanWireEnum b R J
  let ew1 := ew.sum WireEnum.unit
  (rankLoopTable (hitBlockTable t preT j) j (List.finRange J)).select
    (fun k => ew1.toFin (Sum.inl (ew.ofFin k)))

theorem matches_stepTable
    (t : TableBlock m (scanWireWidth b R J)) (g : GrandDAGBlock m (GrandScanWire b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (j : Fin (2 ^ J))
    (ht : General.Matches (scanWireEnum b R J) t g)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    General.Matches (scanWireEnum b R J)
      (stepTable t preT j) (step g pre j) :=
  matches_select ((scanWireEnum b R J).sum WireEnum.unit) (scanWireEnum b R J)
    _ _ Sum.inl
    (matches_rankLoopTable (hitBlockTable t preT j) (hitBlock g pre j) j (List.finRange J)
      (matches_hitBlockTable t g preT pre j ht hpre))

/-- Finite-table counterpart of `GrandDAGScan.loop`. -/
def loopTable (t : TableBlock m (scanWireWidth b R J))
    (preT : TableBlock (b + R + J) (b + 1)) :
    List (Fin (2 ^ J)) → TableBlock m (scanWireWidth b R J)
  | [] => t
  | j :: js => loopTable (stepTable t preT j) preT js

theorem matches_loopTable
    (t : TableBlock m (scanWireWidth b R J)) (g : GrandDAGBlock m (GrandScanWire b R J))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (js : List (Fin (2 ^ J)))
    (ht : General.Matches (scanWireEnum b R J) t g)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    General.Matches (scanWireEnum b R J)
      (loopTable t preT js) (loop g pre js) := by
  induction js generalizing t g with
  | nil => exact ht
  | cons j js ih =>
      exact ih _ _ (matches_stepTable t g preT pre j ht hpre)

/-- Finite-table counterpart of `GrandDAGScan.block`. -/
def blockTable (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) : TableBlock (b + R) (b + J) :=
  let ew := scanWireEnum b R J
  let eOut := WireEnum.fin (b + J)
  (loopTable (initialTable (J := J) imageT) preT (List.finRange (2 ^ J))).select
    (fun k => ew.toFin (Fin.addCases GrandScanWire.image GrandScanWire.rank (eOut.ofFin k)))

theorem matches_blockTable
    (imageT : TableBlock (b + R) b) (image : GrandDAGBlock (b + R) (Fin b))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (himage : General.Matches (WireEnum.fin b) imageT image)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    General.Matches (WireEnum.fin (b + J))
      (blockTable imageT preT) (block image pre) :=
  matches_select (scanWireEnum b R J) (WireEnum.fin (b + J))
    _ _ (Fin.addCases GrandScanWire.image GrandScanWire.rank)
    (matches_loopTable (initialTable (J := J) imageT) (initial (J := J) image)
      preT pre (List.finRange (2 ^ J))
      (matches_initialTable imageT image himage) hpre)

theorem blockTable_outs_eq
    (imageT : TableBlock (b + R) b) (image : GrandDAGBlock (b + R) (Fin b))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (himage : General.Matches (WireEnum.fin b) imageT image)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    (blockTable imageT preT).outs =
      List.ofFn (fun j : Fin (b + J) => ((block image pre).out j).val) :=
  TableBlock.outs_eq_of_matches_fin (matches_blockTable imageT image preT pre himage hpre)

theorem blockTable_nodes_eq
    (imageT : TableBlock (b + R) b) (image : GrandDAGBlock (b + R) (Fin b))
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (himage : General.Matches (WireEnum.fin b) imageT image)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    (blockTable imageT preT).nodes = (block image pre).nodes :=
  (matches_blockTable imageT image preT pre himage hpre).nodes_eq

@[simp] theorem blockTable_outs_length
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + J) (b + 1)) :
    (blockTable imageT preT).outs.length = b + J :=
  TableBlock.outs_length _

/-- Finite-table counterpart of `pre.select Fin.succ` (used in `GrandDAGWord.copyCode`). -/
def copyTable (preT : TableBlock (b + R + J) (b + 1)) :
    TableBlock (b + R + J) b :=
  preT.select Fin.succ

@[simp] theorem copyTable_nodes
    (preT : TableBlock (b + R + J) (b + 1)) :
    (copyTable preT).nodes = preT.nodes := rfl

theorem matches_copyTable
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    General.Matches (WireEnum.fin b)
      (copyTable preT) (pre.select Fin.succ) :=
  matches_select (WireEnum.fin (b + 1)) (WireEnum.fin b) preT pre Fin.succ hpre

theorem copyTable_nodes_eq
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    (copyTable preT).nodes = (pre.select Fin.succ).nodes :=
  (matches_copyTable preT pre hpre).nodes_eq

@[simp] theorem copyTable_outs_length
    (preT : TableBlock (b + R + J) (b + 1)) :
    (copyTable preT).outs.length = b :=
  TableBlock.outs_length _

theorem copyTable_outs_eq
    (preT : TableBlock (b + R + J) (b + 1)) (pre : Preimage b R J)
    (hpre : General.Matches (WireEnum.fin (b + 1)) preT pre) :
    (copyTable preT).outs =
      List.ofFn (fun j : Fin b => (pre.out j.succ).val) :=
  TableBlock.outs_eq_of_matches_fin (matches_copyTable preT pre hpre)

end GrandDAGScan
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
