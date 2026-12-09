import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGSlotTable
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCompare
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanChooser
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredArithmeticWord
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! # Finite-Table Constructions for Comparator, Stage Chooser, Root, and Arithmetic Blocks

Constructs `TableBlock` representations of:
- `RegisteredCompare.program` (`compareTable`),
- `RegisteredScanChooser.choose` (`chooseTable`),
- `RegisteredRoot.quarter` (`quarterTable`), and
- `RegisteredArithmetic.arithmetic` (`arithmeticTable`),
directly from primitive `TableBlock` combinators (`mkOfFn` on pinned Frozen
gadget DAGs, `input`, `select`, `push`, `splice`, `equalLoop`, `tableStep`,
`tableRun`) without `TableBlock.ofBlock`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace RegisteredCompare

/-- Finite-table counterpart of `RegisteredCompare.program`. -/
def compareTable {m w : ℕ} (left right : Fin w → Fin m) : TableBlock m 1 :=
  let e1 := (WireEnum.fin m).sum WireEnum.unit
  let e2 := e1.sum WireEnum.unit
  let g := (TableBlock.input m).ge left right
  (g.push (TableBlock.mapOp e1.toFin (.neg (.inr ())))).select
    (fun j => e2.toFin ((fun _ : Fin 1 => Sum.inr ()) ((WireEnum.fin 1).ofFin j)))

theorem matches_compareTable {m w : ℕ} (left right : Fin w → Fin m) :
    General.Matches (WireEnum.fin 1) (compareTable left right) (program left right) := by
  have hg := matches_ge (WireEnum.fin m) (TableBlock.input m)
    (GrandDAGBlock.input m) left right (matches_input m)
  have hp := matches_push ((WireEnum.fin m).sum WireEnum.unit) _ _ (.neg (.inr ())) hg
  exact matches_select (((WireEnum.fin m).sum WireEnum.unit).sum WireEnum.unit)
    (WireEnum.fin 1) _ _ (fun _ => .inr ()) hp

theorem compareTable_nodes {m w : ℕ} (left right : Fin w → Fin m) :
    (compareTable left right).nodes = nodes w :=
  (matches_compareTable left right).nodes_eq

theorem compareTable_outs_eq {m w : ℕ} (left right : Fin w → Fin m) :
    (compareTable left right).outs =
      List.ofFn (fun j : Fin 1 => ((program left right).out j).val) :=
  TableBlock.outs_eq_of_matches_fin (matches_compareTable left right)

@[simp] theorem compareTable_outs_length {m w : ℕ} (left right : Fin w → Fin m) :
    (compareTable left right).outs.length = 1 :=
  TableBlock.outs_length _

theorem compareTable_code_length_le {m w L : ℕ} (left right : Fin w → Fin m)
    (emb : Fin (m + (compareTable left right).nodes + 1) ↪ Fin L) :
    ((compareTable left right).code emb).length ≤ 300 * w + 91 := by
  have h := (compareTable left right).code_length_le emb
  rw [compareTable_nodes] at h
  dsimp [nodes] at h
  omega

end RegisteredCompare

namespace RegisteredScanChooser
open GrandDAGBlock GrandDAGCounts RegisteredScanMass

/-- Nested disjoint-sum type isomorphic to `RegisteredScanChooser.Signal c h`. -/
abbrev SignalSum (c h : ℕ) :=
  (((((Fin (bankWidth c h) ⊕ Bool) ⊕ Fin (4 * massWidth c h)) ⊕ Unit) ⊕ Unit) ⊕ Unit)

/-- Total wire count of `RegisteredScanChooser.Signal c h`. -/
def signalWidth (c h : ℕ) : ℕ :=
  bankWidth c h + 2 + 4 * massWidth c h + 1 + 1 + 1

/-- Canonical equivalence between `Signal c h` and `SignalSum c h`. -/
def signalEquiv (c h : ℕ) : Signal c h ≃ SignalSum c h where
  toFun
    | .raw i => .inl (.inl (.inl (.inl (.inl i))))
    | .constant v => .inl (.inl (.inl (.inl (.inr v))))
    | .reg r j => .inl (.inl (.inl (.inr (finProdFinEquiv (r, j)))))
    | .matched => .inl (.inl (.inr ()))
    | .rightHit => .inl (.inr ())
    | .nz => .inr ()
  invFun
    | .inl (.inl (.inl (.inl (.inl i)))) => .raw i
    | .inl (.inl (.inl (.inl (.inr v)))) => .constant v
    | .inl (.inl (.inl (.inr k))) =>
        let p := finProdFinEquiv.symm k
        .reg p.1 p.2
    | .inl (.inl (.inr _)) => .matched
    | .inl (.inr _) => .rightHit
    | .inr _ => .nz
  left_inv s := by
    cases s with
    | reg r j => simp
    | _ => rfl
  right_inv x := by
    rcases x with (((((i | v) | k) | ⟨⟩) | ⟨⟩) | ⟨⟩)
    · rfl
    · rfl
    · exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) (finProdFinEquiv.apply_symm_apply k)
    · rfl
    · rfl
    · rfl

/-- Finite wire enumeration of `RegisteredScanChooser.Signal c h`. -/
def signalEnum (c h : ℕ) : WireEnum (Signal c h) (signalWidth c h) :=
  WireEnum.equiv (signalEquiv c h)
    ((((((WireEnum.fin (bankWidth c h)).sum WireEnum.bool).sum
      (WireEnum.fin (4 * massWidth c h))).sum WireEnum.unit).sum WireEnum.unit).sum
      WireEnum.unit)

def initSel (c h : ℕ) (s : Signal c h) : (Fin (bankWidth c h) ⊕ Unit) ⊕ Unit :=
  match s with
  | .raw i => .inl (.inl i)
  | .constant false => .inl (.inr ())
  | .constant true => .inr ()
  | _ => .inl (.inr ())

/-- Finite-table counterpart of `RegisteredScanChooser.initial`. -/
def initialTable (c h : ℕ) : TableBlock (bankWidth c h) (signalWidth c h) :=
  let e0 := ((WireEnum.fin (bankWidth c h)).sum WireEnum.unit).sum WireEnum.unit
  let e := signalEnum c h
  let g := ((TableBlock.input (bankWidth c h)).push (.constant false)).push (.constant true)
  g.select (fun j => e0.toFin (initSel c h (e.ofFin j)))

@[simp] theorem initialTable_nodes (c h : ℕ) :
    (initialTable c h).nodes = 2 := rfl

theorem matches_initialTable (c h : ℕ) :
    General.Matches (signalEnum c h) (initialTable c h) (initial c h) := by
  have h1 := matches_push (WireEnum.fin (bankWidth c h))
    (TableBlock.input (bankWidth c h)) (GrandDAGBlock.input (bankWidth c h))
    (.constant false) (matches_input (bankWidth c h))
  have h2 := matches_push ((WireEnum.fin (bankWidth c h)).sum WireEnum.unit)
    _ _ (.constant true) h1
  exact matches_select
    (((WireEnum.fin (bankWidth c h)).sum WireEnum.unit).sum WireEnum.unit)
    (signalEnum c h) _ _ (initSel c h) h2

/-- Finite-table counterpart of `RegisteredScanChooser.addLow`. -/
def addLowTable (c h : ℕ) : TableBlock (2 * massWidth c h) (massWidth c h) :=
  TableBlock.mkOfFn (5 * massWidth c h + 1) (booleanWordAdderDAG (massWidth c h))
    (fun j => booleanWordAdderSelect (massWidth c h) j.castSucc)

@[simp] theorem addLowTable_nodes (c h : ℕ) :
    (addLowTable c h).nodes = 5 * massWidth c h + 1 := rfl

theorem matches_addLowTable (c h : ℕ) :
    General.Matches (WireEnum.fin (massWidth c h)) (addLowTable c h) (addLow c h) :=
  TableBlock.matches_mkOfFn (WireEnum.fin (massWidth c h))
    (5 * massWidth c h + 1) (booleanWordAdderDAG (massWidth c h))
    (fun j => booleanWordAdderSelect (massWidth c h) j.castSucc)
    (addLow c h) rfl rfl (fun _ => rfl)

/-- Finite-table counterpart of `RegisteredScanChooser.prefixKernel`. -/
def prefixKernelTable (h : ℕ) : TableBlock (2 * h + 1) 1 :=
  let e0 := WireEnum.fin (2 * h + 1)
  let e1 := (WireEnum.fin (2 * h)).sum WireEnum.unit
  let g := (TableBlock.input (2 * h + 1)).select
    (fun j => e0.toFin ((Sum.elim Fin.castSucc (fun _ : Unit => Fin.last (2 * h))) (e1.ofFin j)))
  (g.equalLoop ((prefixPairs h).map (fun p =>
      ((WireEnum.fin (2 * h)).toFin p.1, (WireEnum.fin (2 * h)).toFin p.2)))).select
    (fun j => e1.toFin ((fun _ : Fin 1 => Sum.inr ()) ((WireEnum.fin 1).ofFin j)))

@[simp] theorem prefixKernelTable_nodes (h : ℕ) :
    (prefixKernelTable h).nodes = 3 * h := by
  simp [prefixKernelTable, prefixPairs]

theorem matches_prefixKernelTable (h : ℕ) :
    General.Matches (WireEnum.fin 1) (prefixKernelTable h) (prefixKernel h) := by
  have hg := matches_select (WireEnum.fin (2 * h + 1))
    ((WireEnum.fin (2 * h)).sum WireEnum.unit)
    (TableBlock.input (2 * h + 1)) (GrandDAGBlock.input (2 * h + 1))
    (Sum.elim Fin.castSucc (fun _ : Unit => Fin.last (2 * h)))
    (matches_input (2 * h + 1))
  have hl := matches_equalLoop (WireEnum.fin (2 * h)) _ _ (prefixPairs h) hg
  exact matches_select ((WireEnum.fin (2 * h)).sum WireEnum.unit)
    (WireEnum.fin 1) _ _ (fun _ => .inr ()) hl

/-- Finite-table step list for `RegisteredScanChooser.slotSteps`. -/
def slotStepsTable (c h : ℕ) (stage : Fin (h + 1)) (r : Fin (slots h)) :
    List (TableStep (Signal c h)) := [
  .call (TableBlock.input 1) (fun _ => .constant true) (putMatch c h),
  .call (prefixKernelTable h) (prefixArgs c h stage r) (putMatch c h),
  .conj .matched (.constant (slotBit h r stage.val)) (putRight c h),
  .mux (leafWire c h r) (fun _ => .constant false) .matched (putReg c h 2),
  .mux (leafWire c h r) (fun _ => .constant false) .rightHit (putReg c h 3),
  .call (addLowTable c h) (pair (massWidth c h) (.reg 0) (.reg 2)) (putReg c h 0),
  .call (addLowTable c h) (pair (massWidth c h) (.reg 1) (.reg 3)) (putReg c h 1)]

theorem matches_slotStepsTable (c h : ℕ) (stage : Fin (h + 1)) (r : Fin (slots h)) :
    List.Forall₂ TableStep.Matches
      (slotStepsTable c h stage r) (slotSteps c h stage r) :=
  .cons (.call _ _ _ _ (matches_input 1))
    (.cons (.call _ _ _ _ (matches_prefixKernelTable h))
    (.cons (.conj _ _ _)
    (.cons (.mux _ _ _ _)
    (.cons (.mux _ _ _ _)
    (.cons (.call _ _ _ _ (matches_addLowTable c h))
    (.cons (.call _ _ _ _ (matches_addLowTable c h)) .nil))))))

/-- Finite-table step list for `RegisteredScanChooser.finishSteps`. -/
def finishStepsTable (c h : ℕ) : List (TableStep (Signal c h)) := [
  .nonzero (.reg 0) (putNz c h),
  .mux (.reg 1) (fun _ => .constant false) .nz (putReg c h 2),
  .mux (.reg 0) (oneWire c h) .nz (putReg c h 3)]

theorem matches_finishStepsTable (c h : ℕ) :
    List.Forall₂ TableStep.Matches (finishStepsTable c h) (finishSteps c h) :=
  .cons (.nonzero _ _)
    (.cons (.mux _ _ _ _)
    (.cons (.mux _ _ _ _) .nil))

/-- Finite-table counterpart of `RegisteredScanChooser.scan`. -/
def scanTable (c h : ℕ) (stage : Fin (h + 1)) :
    ℕ → TableBlock (bankWidth c h) (signalWidth c h)
  | 0 => initialTable c h
  | n + 1 =>
      if hn : n < slots h then
        (scanTable c h stage n).tableRun (signalEnum c h)
          (slotStepsTable c h stage ⟨n, hn⟩)
      else scanTable c h stage n

theorem matches_scanTable (c h : ℕ) (stage : Fin (h + 1)) (n : ℕ) :
    General.Matches (signalEnum c h) (scanTable c h stage n) (scan c h stage n) := by
  induction n with
  | zero => exact matches_initialTable c h
  | succ n ih =>
      dsimp only [scanTable, scan]
      split_ifs with hn
      · exact matches_tableRun (signalEnum c h) _ _
          (slotStepsTable c h stage ⟨n, hn⟩) (slotSteps c h stage ⟨n, hn⟩)
          ih (matches_slotStepsTable c h stage ⟨n, hn⟩)
      · exact ih

/-- Finite-table counterpart of `RegisteredScanChooser.choose`. -/
def chooseTable (c h : ℕ) (stage : Fin (h + 1)) :
    TableBlock (bankWidth c h) (2 * massWidth c h) :=
  let e := signalEnum c h
  let eOut := WireEnum.fin (2 * massWidth c h)
  ((scanTable c h stage (slots h)).tableRun e (finishStepsTable c h)).select
    (fun j => e.toFin (pair (massWidth c h) (.reg 2) (.reg 3) (eOut.ofFin j)))

theorem matches_chooseTable (c h : ℕ) (stage : Fin (h + 1)) :
    General.Matches (WireEnum.fin (2 * massWidth c h))
      (chooseTable c h stage) (choose c h stage) :=
  matches_select (signalEnum c h) (WireEnum.fin (2 * massWidth c h))
    _ _ (pair (massWidth c h) (.reg 2) (.reg 3))
    (matches_tableRun (signalEnum c h) _ _
      (finishStepsTable c h) (finishSteps c h)
      (matches_scanTable c h stage (slots h))
      (matches_finishStepsTable c h))

theorem chooseTable_nodes (c h : ℕ) (stage : Fin (h + 1)) :
    (chooseTable c h stage).nodes = nodeCount c h :=
  (matches_chooseTable c h stage).nodes_eq.trans (choose_nodes c h stage)

theorem chooseTable_nodes_le (c h : ℕ) (stage : Fin (h + 1)) :
    (chooseTable c h stage).nodes ≤ 30 * slots h * massWidth c h := by
  rw [(matches_chooseTable c h stage).nodes_eq]
  exact choose_nodes_le c h stage

theorem chooseTable_outs_eq (c h : ℕ) (stage : Fin (h + 1)) :
    (chooseTable c h stage).outs =
      List.ofFn (fun j : Fin (2 * massWidth c h) => ((choose c h stage).out j).val) :=
  TableBlock.outs_eq_of_matches_fin (matches_chooseTable c h stage)

@[simp] theorem chooseTable_outs_length (c h : ℕ) (stage : Fin (h + 1)) :
    (chooseTable c h stage).outs.length = 2 * massWidth c h :=
  TableBlock.outs_length _

theorem chooseTable_code_length_le (c h : ℕ) (stage : Fin (h + 1)) {L : ℕ}
    (emb : Fin (bankWidth c h + (chooseTable c h stage).nodes + 2 * massWidth c h) ↪ Fin L) :
    ((chooseTable c h stage).code emb).length ≤ 30 * nodeCount c h + 2 * massWidth c h := by
  have hlen := (chooseTable c h stage).code_length_le emb
  rw [chooseTable_nodes] at hlen
  exact hlen

end RegisteredScanChooser

namespace RegisteredRoot
open GrandDAGBlock GrandDAGCounts

/-- Finite-table counterpart of `RegisteredRoot.rootBlock`. -/
def rootTableBlock (w b : ℕ) : TableBlock (2 * w) b :=
  let p := booleanRootProgram w b
  TableBlock.mkOfFn p.nodes p.graph p.output

def rootTableBlockImpl (w b : ℕ) : TableBlock (2 * w) b :=
  let p := RegisteredRootConstruction.program w b
  TableBlock.mkOfFn p.nodes p.graph p.output

@[csimp] theorem rootTableBlock_compiler_eq : @rootTableBlock = @rootTableBlockImpl := by
  funext w b
  exact (congrArg (fun p : BooleanDAGWord (2 * w) b =>
    TableBlock.mkOfFn p.nodes p.graph p.output)
    (RegisteredRootConstruction.program_eq w b)).symm

theorem matches_rootTableBlock (w b : ℕ) :
    General.Matches (WireEnum.fin b) (rootTableBlock w b) (rootBlock w b) :=
  TableBlock.matches_mkOfFn (WireEnum.fin b)
    (booleanRootProgram w b).nodes (booleanRootProgram w b).graph
    (booleanRootProgram w b).output (rootBlock w b) rfl rfl (fun _ => rfl)

@[simp] theorem rootTableBlock_nodes (w b : ℕ) :
    (rootTableBlock w b).nodes = (booleanRootProgram w b).nodes := rfl

/-- Finite-table counterpart of `RegisteredRoot.quarter`. -/
def quarterTable {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (u v : Fin w → ι) (b : ℕ) :
    TableBlock m (o + b) :=
  let ez := e.sum WireEnum.unit
  let es := ez.sum (WireEnum.fin b)
  let eo := e.sum (WireEnum.fin b)
  let z := t.push (.constant false)
  let a : Fin (2 + w) → ι ⊕ Unit := pad w (2 + w) (Sum.inl ∘ u) (.inr ())
  let d : Fin (2 + w) → ι ⊕ Unit := shift w 2 (Sum.inl ∘ v) (.inr ())
  (z.splice (rootTableBlock (2 + w) b) (fun i => ez.toFin (pair (2 + w) a d i))).select
    (fun k => es.toFin ((Sum.elim (fun i => .inl (.inl i)) Sum.inr) (eo.ofFin k)))

@[simp] theorem quarterTable_nodes {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (u v : Fin w → ι) (b : ℕ) :
    (quarterTable e t u v b).nodes = t.nodes + 1 + (booleanRootProgram (2 + w) b).nodes := rfl

theorem quarterTable_nodes_le {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (u v : Fin w → ι) (b : ℕ) :
    (quarterTable e t u v b).nodes ≤ t.nodes + 3 + 128 * b * (w + b + 3) ^ 2 := by
  have h := (boolean_root_resources (2 + w) b).1
  rw [quarterTable_nodes]
  have he : 2 + w + b + 1 = w + b + 3 := by omega
  rw [he] at h
  omega

theorem matches_quarterTable {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (u v : Fin w → ι) (b : ℕ) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin b))
      (quarterTable e t u v b) (quarter g u v b) := by
  have hz := matches_push e t g (.constant false) ht
  let a : Fin (2 + w) → ι ⊕ Unit := pad w (2 + w) (Sum.inl ∘ u) (.inr ())
  let d : Fin (2 + w) → ι ⊕ Unit := shift w 2 (Sum.inl ∘ v) (.inr ())
  have hs := matches_splice (e.sum WireEnum.unit) (WireEnum.fin b)
    _ _ (rootTableBlock (2 + w) b) (rootBlock (2 + w) b) (pair (2 + w) a d) hz
    (matches_rootTableBlock (2 + w) b)
  exact matches_select ((e.sum WireEnum.unit).sum (WireEnum.fin b))
    (e.sum (WireEnum.fin b)) _ _
    (Sum.elim (fun i => .inl (.inl i)) Sum.inr) hs

end RegisteredRoot

namespace RegisteredArithmetic
open GrandDAGBlock GrandDAGCounts

/-- Finite-table counterpart of `RegisteredArithmetic.subBlock`. -/
def subTableBlock (w : ℕ) : TableBlock (2 * w) w :=
  TableBlock.mkOfFn (7 * w + 1 + 3 * w + 1) (booleanWordCondSubDAG w)
    (fun j => booleanWordCondSubSelect w j.castSucc)

@[simp] theorem subTableBlock_nodes (w : ℕ) :
    (subTableBlock w).nodes = 7 * w + 1 + 3 * w + 1 := rfl

theorem matches_subTableBlock (w : ℕ) :
    General.Matches (WireEnum.fin w) (subTableBlock w) (subBlock w) :=
  TableBlock.matches_mkOfFn (WireEnum.fin w)
    (7 * w + 1 + 3 * w + 1) (booleanWordCondSubDAG w)
    (fun j => booleanWordCondSubSelect w j.castSucc)
    (subBlock w) rfl rfl (fun _ => rfl)

/-- Finite-table counterpart of `RegisteredArithmetic.addBlock`. -/
def addTableBlock (w : ℕ) : TableBlock (2 * w) w :=
  TableBlock.mkOfFn (5 * w + 1) (booleanWordAdderDAG w)
    (fun j => booleanWordAdderSelect w j.castSucc)

@[simp] theorem addTableBlock_nodes (w : ℕ) :
    (addTableBlock w).nodes = 5 * w + 1 := rfl

theorem matches_addTableBlock (w : ℕ) :
    General.Matches (WireEnum.fin w) (addTableBlock w) (addBlock w) :=
  TableBlock.matches_mkOfFn (WireEnum.fin w)
    (5 * w + 1) (booleanWordAdderDAG w)
    (fun j => booleanWordAdderSelect w j.castSucc)
    (addBlock w) rfl rfl (fun _ => rfl)

/-- Finite-table counterpart of `RegisteredArithmetic.halfBlock`. -/
def halfTableBlock (b : ℕ) : TableBlock (b + 1) (b + 1) :=
  let e1 := (WireEnum.fin (b + 1)).sum WireEnum.unit
  let eOut := WireEnum.fin (b + 1)
  let g := (TableBlock.input (b + 1)).push (.constant false)
  g.select (fun k => e1.toFin (Fin.lastCases (.inr ()) (fun j => .inl j.succ) (eOut.ofFin k)))

@[simp] theorem halfTableBlock_nodes (b : ℕ) :
    (halfTableBlock b).nodes = 1 := rfl

theorem matches_halfTableBlock (b : ℕ) :
    General.Matches (WireEnum.fin (b + 1)) (halfTableBlock b) (halfBlock b) :=
  matches_select ((WireEnum.fin (b + 1)).sum WireEnum.unit) (WireEnum.fin (b + 1))
    _ _ (Fin.lastCases (.inr ()) (fun j => .inl j.succ))
    (matches_push (WireEnum.fin (b + 1)) (TableBlock.input (b + 1))
      (GrandDAGBlock.input (b + 1)) (.constant false) (matches_input (b + 1)))

/-- Finite-table counterpart of `RegisteredArithmetic.rootBlock`. -/
def rootTable (w b : ℕ) : TableBlock (2 * w) b :=
  let e0 := WireEnum.fin (2 * w)
  let e1 := e0.sum (WireEnum.fin b)
  let eOut := WireEnum.fin b
  (RegisteredRoot.quarterTable e0 (TableBlock.input (2 * w)) (lo w) (hi w) b).select
    (fun j => e1.toFin (Sum.inr (eOut.ofFin j)))

@[simp] theorem rootTable_nodes (w b : ℕ) :
    (rootTable w b).nodes = 1 + (booleanRootProgram (2 + w) b).nodes := rfl

theorem matches_rootTable (w b : ℕ) :
    General.Matches (WireEnum.fin b) (rootTable w b) (rootBlock w b) :=
  matches_select ((WireEnum.fin (2 * w)).sum (WireEnum.fin b)) (WireEnum.fin b)
    _ _ Sum.inr
    (RegisteredRoot.matches_quarterTable (WireEnum.fin (2 * w))
      (TableBlock.input (2 * w)) (GrandDAGBlock.input (2 * w)) (lo w) (hi w) b
      (matches_input (2 * w)))

/-- Finite-table counterpart of `RegisteredArithmetic.xorBlock`. -/
def xorTableBlock : TableBlock 2 1 :=
  let e1 := (WireEnum.fin 2).sum WireEnum.unit
  ((TableBlock.input 2).push (.xor 0 1)).select
    (fun j => e1.toFin ((fun _ : Fin 1 => Sum.inr ()) ((WireEnum.fin 1).ofFin j)))

@[simp] theorem xorTableBlock_nodes :
    xorTableBlock.nodes = 1 := rfl

theorem matches_xorTableBlock :
    General.Matches (WireEnum.fin 1) xorTableBlock xorBlock :=
  matches_select ((WireEnum.fin 2).sum WireEnum.unit) (WireEnum.fin 1)
    _ _ (fun _ => .inr ())
    (matches_push (WireEnum.fin 2) (TableBlock.input 2) (GrandDAGBlock.input 2)
      (.xor 0 1) (matches_input 2))

/-- Finite-table counterpart of `RegisteredArithmetic.andNotBlock`. -/
def andNotTableBlock : TableBlock 2 1 :=
  let e1 := (WireEnum.fin 2).sum WireEnum.unit
  let e2 := e1.sum WireEnum.unit
  let a := (TableBlock.input 2).push (.neg 1)
  (a.push (TableBlock.mapOp e1.toFin (.conj (.inl 0) (.inr ())))).select
    (fun j => e2.toFin ((fun _ : Fin 1 => Sum.inr ()) ((WireEnum.fin 1).ofFin j)))

@[simp] theorem andNotTableBlock_nodes :
    andNotTableBlock.nodes = 2 := rfl

theorem matches_andNotTableBlock :
    General.Matches (WireEnum.fin 1) andNotTableBlock andNotBlock := by
  have ha := matches_push (WireEnum.fin 2) (TableBlock.input 2) (GrandDAGBlock.input 2)
    (.neg 1) (matches_input 2)
  have hb := matches_push ((WireEnum.fin 2).sum WireEnum.unit) _ _
    (.conj (.inl 0) (.inr ())) ha
  exact matches_select (((WireEnum.fin 2).sum WireEnum.unit).sum WireEnum.unit)
    (WireEnum.fin 1) _ _ (fun _ => .inr ()) hb

/-- Nested disjoint-sum type isomorphic to `RegisteredArithmetic.Signal w b`. -/
abbrev SignalSum (w b : ℕ) :=
  ((((((((((((((Fin (2 * w) ⊕ Bool) ⊕ Fin w) ⊕ Fin b) ⊕ Fin b) ⊕ Unit) ⊕ Unit)
    ⊕ Unit) ⊕ Unit) ⊕ Fin b) ⊕ Fin b) ⊕ Fin (b + 1)) ⊕ Fin (b + 1))
    ⊕ Fin (b + 1)) ⊕ Fin (b + 1))

/-- Total wire count of `RegisteredArithmetic.Signal w b`. -/
def signalWidth (w b : ℕ) : ℕ :=
  2 * w + 2 + w + b + b + 1 + 1 + 1 + 1 + b + b + (b + 1) + (b + 1) + (b + 1) + (b + 1)

/-- Canonical equivalence between `Signal w b` and `SignalSum w b`. -/
def signalEquiv (w b : ℕ) : Signal w b ≃ SignalSum w b where
  toFun
    | .old i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i)))))))))))))
    | .constant v => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))
    | .complement i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))))))
    | .rawCos i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))))))
    | .rawSin i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))))
    | .odd => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))))
    | .nonzero => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))
    | .decrementC => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))
    | .decrementS => .inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))
    | .cosine i => .inl (.inl (.inl (.inl (.inl (.inr i)))))
    | .sine i => .inl (.inl (.inl (.inl (.inr i))))
    | .slack i => .inl (.inl (.inl (.inr i)))
    | .half i => .inl (.inl (.inr i))
    | .boundary0 i => .inl (.inr i)
    | .boundary1 i => .inr i
  invFun
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i))))))))))))) => .old i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))))))) => .constant v
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))))))) => .complement i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))))) => .rawCos i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))))) => .rawSin i
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr _))))))))) => .odd
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr _)))))))) => .nonzero
    | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr _))))))) => .decrementC
    | .inl (.inl (.inl (.inl (.inl (.inl (.inr _)))))) => .decrementS
    | .inl (.inl (.inl (.inl (.inl (.inr i))))) => .cosine i
    | .inl (.inl (.inl (.inl (.inr i)))) => .sine i
    | .inl (.inl (.inl (.inr i))) => .slack i
    | .inl (.inl (.inr i)) => .half i
    | .inl (.inr i) => .boundary0 i
    | .inr i => .boundary1 i
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ((((((((((((((i | v) | i) | i) | i) | ⟨⟩) | ⟨⟩) | ⟨⟩) | ⟨⟩) | i) | i) | i) | i) | i) | i) <;> rfl

/-- Finite wire enumeration of `RegisteredArithmetic.Signal w b`. -/
def signalEnum (w b : ℕ) : WireEnum (Signal w b) (signalWidth w b) :=
  WireEnum.equiv (signalEquiv w b)
    (((((((((((((((WireEnum.fin (2 * w)).sum WireEnum.bool).sum (WireEnum.fin w)).sum
      (WireEnum.fin b)).sum (WireEnum.fin b)).sum WireEnum.unit).sum WireEnum.unit).sum
      WireEnum.unit).sum WireEnum.unit).sum (WireEnum.fin b)).sum (WireEnum.fin b)).sum
      (WireEnum.fin (b + 1))).sum (WireEnum.fin (b + 1))).sum (WireEnum.fin (b + 1))).sum
      (WireEnum.fin (b + 1)))

def initSel (w b : ℕ) (s : Signal w b) : (Fin (2 * w) ⊕ Unit) ⊕ Unit :=
  match s with
  | .old i => .inl (.inl i)
  | .constant false => .inl (.inr ())
  | .constant true => .inr ()
  | _ => .inl (.inr ())

/-- Finite-table counterpart of `RegisteredArithmetic.initial`. -/
def initialTable (w b : ℕ) : TableBlock (2 * w) (signalWidth w b) :=
  let e0 := ((WireEnum.fin (2 * w)).sum WireEnum.unit).sum WireEnum.unit
  let e := signalEnum w b
  let g := ((TableBlock.input (2 * w)).push (.constant false)).push (.constant true)
  g.select (fun j => e0.toFin (initSel w b (e.ofFin j)))

theorem matches_initialTable (w b : ℕ) :
    General.Matches (signalEnum w b) (initialTable w b) (initial w b) := by
  have h1 := matches_push (WireEnum.fin (2 * w))
    (TableBlock.input (2 * w)) (GrandDAGBlock.input (2 * w))
    (.constant false) (matches_input (2 * w))
  have h2 := matches_push ((WireEnum.fin (2 * w)).sum WireEnum.unit)
    _ _ (.constant true) h1
  exact matches_select
    (((WireEnum.fin (2 * w)).sum WireEnum.unit).sum WireEnum.unit)
    (signalEnum w b) _ _ (initSel w b) h2

/-- Finite-table step program for `RegisteredArithmetic.program`. -/
def programTable (w b : ℕ) (hb : 0 < b) : List (TableStep (Signal w b)) :=
  [.call (subTableBlock w) (pair w (Signal.old ∘ hi w) (Signal.old ∘ lo w)) putComplement,
   .call (rootTable w b) (pair w (Signal.old ∘ lo w) (Signal.old ∘ hi w)) putRawSin,
   .call (rootTable w b) (pair w Signal.complement (Signal.old ∘ hi w)) putRawCos,
   .call xorTableBlock ![.rawCos ⟨0, hb⟩, .rawSin ⟨0, hb⟩] putOdd,
   .nonzero Signal.rawCos putNonzero,
   .conj .odd .nonzero putDecrementC,
   .call andNotTableBlock ![.odd, .nonzero] putDecrementS,
   .call (subTableBlock b) (pair b Signal.rawCos (single .decrementC)) putCosine,
   .call (subTableBlock b) (pair b Signal.rawSin (single .decrementS)) putSine,
   .call (subTableBlock (b + 1)) (pair (b + 1) scale (wide Signal.cosine)) putSlack,
   .call (subTableBlock (b + 1)) (pair (b + 1) Signal.slack (wide Signal.sine)) putSlack,
   .call (halfTableBlock b) Signal.slack putHalf,
   .call (addTableBlock (b + 1)) (pair (b + 1) (wide Signal.cosine) Signal.half) putBoundary0,
   .call (subTableBlock (b + 1)) (pair (b + 1) scale (wide Signal.sine)) putBoundary1]

theorem matches_programTable (w b : ℕ) (hb : 0 < b) :
    List.Forall₂ TableStep.Matches (programTable w b hb) (program w b hb) :=
  .cons (.call _ _ _ _ (matches_subTableBlock w))
    (.cons (.call _ _ _ _ (matches_rootTable w b))
    (.cons (.call _ _ _ _ (matches_rootTable w b))
    (.cons (.call _ _ _ _ matches_xorTableBlock)
    (.cons (.nonzero _ _)
    (.cons (.conj _ _ _)
    (.cons (.call _ _ _ _ matches_andNotTableBlock)
    (.cons (.call _ _ _ _ (matches_subTableBlock b))
    (.cons (.call _ _ _ _ (matches_subTableBlock b))
    (.cons (.call _ _ _ _ (matches_subTableBlock (b + 1)))
    (.cons (.call _ _ _ _ (matches_subTableBlock (b + 1)))
    (.cons (.call _ _ _ _ (matches_halfTableBlock b))
    (.cons (.call _ _ _ _ (matches_addTableBlock (b + 1)))
    (.cons (.call _ _ _ _ (matches_subTableBlock (b + 1))) .nil)))))))))))))

def fieldSel (w b : ℕ) (f : Field b) : Signal w b :=
  match f with
  | .cosine j => .cosine j
  | .sine j => .sine j
  | .boundary0 j => .boundary0 j
  | .boundary1 j => .boundary1 j
  | .scale j => scale j

/-- Finite-table counterpart of `(RegisteredArithmetic.arithmetic w b hb).select (address b)`. -/
def arithmeticTable (w b : ℕ) (hb : 0 < b) : TableBlock (2 * w) (outputWidth b) :=
  let e := signalEnum w b
  let eOut := WireEnum.fin (outputWidth b)
  ((initialTable w b).tableRun e (programTable w b hb)).select
    (fun j => e.toFin (fieldSel w b (address b (eOut.ofFin j))))

theorem matches_arithmeticTable (w b : ℕ) (hb : 0 < b) :
    General.Matches (WireEnum.fin (outputWidth b))
      (arithmeticTable w b hb) ((arithmetic w b hb).select (address b)) :=
  matches_select (signalEnum w b) (WireEnum.fin (outputWidth b))
    _ _ (fieldSel w b ∘ address b)
    (matches_tableRun (signalEnum w b) (initialTable w b) (initial w b)
      (programTable w b hb) (program w b hb)
      (matches_initialTable w b) (matches_programTable w b hb))

theorem arithmeticTable_nodes (w b : ℕ) (hb : 0 < b) :
    (arithmeticTable w b hb).nodes = (arithmetic w b hb).nodes :=
  (matches_arithmeticTable w b hb).nodes_eq

theorem arithmeticTable_nodes_exact (w b : ℕ) (hb : 0 < b) :
    (arithmeticTable w b hb).nodes =
      2 * (booleanRootProgram (2 + w) b).nodes + 10 * w + 65 * b + 61 :=
  (arithmeticTable_nodes w b hb).trans (nodes_arithmetic w b hb)

theorem arithmeticTable_nodes_le (w b : ℕ) (hb : 0 < b) :
    (arithmeticTable w b hb).nodes ≤ 256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65 := by
  rw [arithmeticTable_nodes]
  exact nodes_arithmetic_le w b hb

theorem arithmeticTable_outs_eq (w b : ℕ) (hb : 0 < b) :
    (arithmeticTable w b hb).outs =
      List.ofFn (fun j : Fin (outputWidth b) =>
        ((arithmetic w b hb).out (address b j)).val) :=
  TableBlock.outs_eq_of_matches_fin (matches_arithmeticTable w b hb)

@[simp] theorem arithmeticTable_outs_length (w b : ℕ) (hb : 0 < b) :
    (arithmeticTable w b hb).outs.length = outputWidth b :=
  TableBlock.outs_length _

theorem arithmeticTable_code_length_le (w b : ℕ) (hb : 0 < b) {L : ℕ}
    (emb : Fin (2 * w + (arithmeticTable w b hb).nodes + outputWidth b) ↪ Fin L) :
    ((arithmeticTable w b hb).code emb).length ≤
      30 * (256 * b * (w + b + 3) ^ 2 + 10 * w + 65 * b + 65) + 5 * b + 3 := by
  have h := (arithmeticTable w b hb).code_length_le emb
  have hn := arithmeticTable_nodes_le w b hb
  have ho : outputWidth b = 5 * b + 3 := by dsimp [outputWidth]; omega
  omega

end RegisteredArithmetic
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
