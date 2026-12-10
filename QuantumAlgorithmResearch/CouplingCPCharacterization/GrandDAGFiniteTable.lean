import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanResources
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Finite-table representation of `GrandDAGBlock`

Selector closures `ι → Fin (m + nodes)` in `GrandDAGBlock` are replaced by
concrete finite wire-address tables `List (Fin (m + nodes))` of fixed length `o`
in `TableBlock m o`. Each constructor (`input`, `select`, `push`, `splice`,
`store`, `step`, `run`) materializes its new wire-address table without
retaining historical selector closures, while preserving the literal graph and
every wire address of the corresponding `GrandDAGBlock`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Non-dependent split of `Fin (o₁ + o₂)` into `Fin o₁` and `Fin o₂`. -/
def splitFin {α : Type} {o₁ o₂ : ℕ} (left : Fin o₁ → α) (right : Fin o₂ → α)
    (j : Fin (o₁ + o₂)) : α :=
  if h : j.val < o₁ then left ⟨j.val, h⟩
  else right ⟨j.val - o₁, by have := j.isLt; omega⟩

@[simp] theorem splitFin_castAdd {α : Type} {o₁ o₂ : ℕ}
    (left : Fin o₁ → α) (right : Fin o₂ → α) (j : Fin o₁) :
    splitFin left right (Fin.castAdd o₂ j) = left j := by
  dsimp only [splitFin, Fin.castAdd, Fin.castLE]
  rw [dif_pos j.isLt]

@[simp] theorem splitFin_natAdd {α : Type} {o₁ o₂ : ℕ}
    (left : Fin o₁ → α) (right : Fin o₂ → α) (j : Fin o₂) :
    splitFin left right (Fin.natAdd o₁ j) = right j := by
  have hlt : ¬ o₁ + j.val < o₁ := by omega
  dsimp only [splitFin, Fin.natAdd]
  rw [dif_neg hlt]
  congr 1
  apply Fin.ext
  dsimp only
  omega

@[elab_as_elim]
theorem fin_add_cases {o₁ o₂ : ℕ} {motive : Fin (o₁ + o₂) → Prop}
    (hleft : ∀ j₁ : Fin o₁, motive (Fin.castAdd o₂ j₁))
    (hright : ∀ j₂ : Fin o₂, motive (Fin.natAdd o₁ j₂))
    (j : Fin (o₁ + o₂)) : motive j := by
  by_cases h : j.val < o₁
  · have hj : j = Fin.castAdd o₂ ⟨j.val, h⟩ := Fin.ext rfl
    rw [hj]
    exact hleft ⟨j.val, h⟩
  · have hj : j = Fin.natAdd o₁ ⟨j.val - o₁, by have := j.isLt; omega⟩ := by
      apply Fin.ext
      dsimp only [Fin.natAdd]
      omega
    rw [hj]
    exact hright ⟨j.val - o₁, by have := j.isLt; omega⟩

/-- Explicit finite wire enumeration establishing a bijection `ι ≃ Fin o`. -/
structure WireEnum (ι : Type) (o : ℕ) where
  toFin : ι → Fin o
  ofFin : Fin o → ι
  left_inv : ∀ i : ι, ofFin (toFin i) = i
  right_inv : ∀ j : Fin o, toFin (ofFin j) = j

namespace WireEnum
variable {ι τ : Type} {o₁ o₂ : ℕ}

@[simp] theorem ofFin_toFin (e : WireEnum ι o₁) (i : ι) :
    e.ofFin (e.toFin i) = i :=
  e.left_inv i

@[simp] theorem toFin_ofFin (e : WireEnum ι o₁) (j : Fin o₁) :
    e.toFin (e.ofFin j) = j :=
  e.right_inv j

/-- Canonical enumeration of `Fin n`. -/
def fin (n : ℕ) : WireEnum (Fin n) n where
  toFin := id
  ofFin := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[simp] theorem fin_toFin (n : ℕ) (i : Fin n) : (fin n).toFin i = i := rfl
@[simp] theorem fin_ofFin (n : ℕ) (i : Fin n) : (fin n).ofFin i = i := rfl

/-- Canonical enumeration of `Unit`. -/
def unit : WireEnum Unit 1 where
  toFin := fun _ => 0
  ofFin := fun _ => ()
  left_inv := fun u => by cases u; rfl
  right_inv := fun j => by
    apply Fin.ext
    have := j.isLt
    change 0 = j.val
    omega

@[simp] theorem unit_toFin (u : Unit) : unit.toFin u = 0 := rfl
@[simp] theorem unit_ofFin (j : Fin 1) : unit.ofFin j = () := rfl

/-- Canonical disjoint-union enumeration of `ι ⊕ τ` into `Fin (o₁ + o₂)`. -/
def sum (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂) :
    WireEnum (ι ⊕ τ) (o₁ + o₂) where
  toFin := Sum.elim (fun i => Fin.castAdd o₂ (e₁.toFin i))
    (fun j => Fin.natAdd o₁ (e₂.toFin j))
  ofFin := splitFin (fun j₁ => .inl (e₁.ofFin j₁)) (fun j₂ => .inr (e₂.ofFin j₂))
  left_inv := fun x => by
    cases x with
    | inl i => simp
    | inr j => simp
  right_inv := fun k => by
    refine fin_add_cases (fun j₁ => ?_) (fun j₂ => ?_) k
    · simp
    · simp

@[simp] theorem sum_toFin_inl (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂) (i : ι) :
    (e₁.sum e₂).toFin (.inl i) = Fin.castAdd o₂ (e₁.toFin i) := rfl

@[simp] theorem sum_toFin_inr (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂) (j : τ) :
    (e₁.sum e₂).toFin (.inr j) = Fin.natAdd o₁ (e₂.toFin j) := rfl

@[simp] theorem sum_ofFin_castAdd (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂) (j : Fin o₁) :
    (e₁.sum e₂).ofFin (Fin.castAdd o₂ j) = .inl (e₁.ofFin j) := by
  simp [sum]

@[simp] theorem sum_ofFin_natAdd (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂) (j : Fin o₂) :
    (e₁.sum e₂).ofFin (Fin.natAdd o₁ j) = .inr (e₂.ofFin j) := by
  simp [sum]

end WireEnum

/-- Concrete finite-table DAG block with `m` inputs, `nodes` internal nodes, and
an explicit `o`-entry output wire-address list. -/
structure TableBlock (m o : ℕ) where
  nodes : ℕ
  graph : BooleanDAG m nodes
  table : List (Fin (m + nodes))
  table_length : table.length = o

namespace TableBlock

/-- Total address lookup in the finite wire table. -/
def lookup {m o : ℕ} (t : TableBlock m o) (j : Fin o) : Fin (m + t.nodes) :=
  t.table.get ⟨j.val, by rw [t.table_length]; exact j.isLt⟩

@[simp] theorem table_map_val_length {m o : ℕ} (t : TableBlock m o) :
    (t.table.map Fin.val).length = o := by
  rw [List.length_map, t.table_length]

theorem lookup_val_lt {m o : ℕ} (t : TableBlock m o) (j : Fin o) :
    (t.lookup j).val < m + t.nodes :=
  (t.lookup j).isLt

theorem mem_table_val_lt {m o : ℕ} (t : TableBlock m o) {w : ℕ}
    (hw : w ∈ t.table.map Fin.val) : w < m + t.nodes := by
  rcases List.mem_map.mp hw with ⟨x, _, rfl⟩
  exact x.isLt

/-- Classical Boolean evaluation of a `TableBlock` at input `x` and output index `j`. -/
def value {m o : ℕ} (t : TableBlock m o) (x : Reg m) (j : Fin o) : Bool :=
  booleanDAGValue t.graph x (t.lookup j)

/-- Convert a `TableBlock` back to a `GrandDAGBlock m (Fin o)`. -/
def toBlock {m o : ℕ} (t : TableBlock m o) : GrandDAGBlock m (Fin o) where
  nodes := t.nodes
  graph := t.graph
  out := t.lookup

/-- Construct a `TableBlock` by tabulating an address function `f : Fin o → Fin (m + nodes)`. -/
def mkOfFn {m o : ℕ} (nodes : ℕ) (graph : BooleanDAG m nodes)
    (f : Fin o → Fin (m + nodes)) : TableBlock m o where
  nodes := nodes
  graph := graph
  table := List.ofFn f
  table_length := by simp

@[simp] theorem nodes_mkOfFn {m o : ℕ} (nodes : ℕ) (graph : BooleanDAG m nodes)
    (f : Fin o → Fin (m + nodes)) :
    (mkOfFn nodes graph f).nodes = nodes := rfl

@[simp] theorem graph_mkOfFn {m o : ℕ} (nodes : ℕ) (graph : BooleanDAG m nodes)
    (f : Fin o → Fin (m + nodes)) :
    (mkOfFn nodes graph f).graph = graph := rfl

@[simp] theorem table_mkOfFn {m o : ℕ} (nodes : ℕ) (graph : BooleanDAG m nodes)
    (f : Fin o → Fin (m + nodes)) :
    (mkOfFn nodes graph f).table = List.ofFn f := rfl

@[simp] theorem lookup_mkOfFn {m o : ℕ} (nodes : ℕ) (graph : BooleanDAG m nodes)
    (f : Fin o → Fin (m + nodes)) (j : Fin o) :
    (mkOfFn nodes graph f).lookup j = f j := by
  dsimp only [mkOfFn, lookup]
  rw [List.get_ofFn]
  exact congrArg f (Fin.ext (by simp))

private theorem map_ofFn_eq {α β : Type} {o : ℕ} (f : Fin o → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn (fun j => g (f j)) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  rfl

end TableBlock

/-- Literal structural invariant relating a concrete `TableBlock m o` to a
`GrandDAGBlock m ι` under wire enumeration `e : WireEnum ι o`. -/
structure Matches {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι) : Prop where
  nodes_eq : t.nodes = g.nodes
  graph_eq : nodes_eq ▸ t.graph = g.graph
  lookup_val : ∀ i : ι, (t.lookup (e.toFin i)).val = (g.out i).val
  table_val : t.table.map Fin.val = List.ofFn (fun j : Fin o => (g.out (e.ofFin j)).val)

namespace Matches

theorem sigma_graph_eq {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g) :
    (⟨t.nodes, t.graph⟩ : Σ n, BooleanDAG m n) = ⟨g.nodes, g.graph⟩ := by
  rcases t with ⟨tn, tgraph, _, _⟩
  rcases g with ⟨gn, ggraph, _⟩
  rcases h with ⟨hnodes, hgraph, _, _⟩
  dsimp only at hnodes hgraph
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  rfl

theorem graph_heq {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g) :
    HEq t.graph g.graph := by
  rcases t with ⟨tn, tgraph, _, _⟩
  rcases g with ⟨gn, ggraph, _⟩
  rcases h with ⟨hnodes, hgraph, _, _⟩
  dsimp only at hnodes hgraph
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  exact HEq.rfl

theorem lookup_ofFin_val {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g) (j : Fin o) :
    (t.lookup j).val = (g.out (e.ofFin j)).val := by
  simpa only [e.toFin_ofFin] using h.lookup_val (e.ofFin j)

theorem lookup_val_lt {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g) (i : ι) :
    (t.lookup (e.toFin i)).val < m + g.nodes := by
  rw [h.lookup_val i]
  exact (g.out i).isLt

theorem mem_table_val_lt {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g) {w : ℕ}
    (hw : w ∈ t.table.map Fin.val) : w < m + g.nodes := by
  rw [← h.nodes_eq]
  exact t.mem_table_val_lt hw

theorem value_toFin {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g)
    (x : Reg m) (i : ι) :
    t.value x (e.toFin i) = g.value x i := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  rcases h with ⟨hnodes, hgraph, hlookup, _⟩
  dsimp only at hnodes hgraph hlookup
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  have hout : TableBlock.lookup ⟨tn, tgraph, ttable, tlen⟩ (e.toFin i) = gout i :=
    Fin.ext (hlookup i)
  simp only [TableBlock.value, GrandDAGBlock.value, hout]

theorem value_ofFin {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : Matches e t g)
    (x : Reg m) (j : Fin o) :
    t.value x j = g.value x (e.ofFin j) := by
  simpa only [e.toFin_ofFin] using h.value_toFin x (e.ofFin j)

end Matches

namespace TableBlock

abbrev Matches {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι) : Prop :=
  General.Matches e t g

theorem table_map_val_mkOfFn {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (nodes : ℕ) (graph : BooleanDAG m nodes) (f : Fin o → Fin (m + nodes))
    (g : GrandDAGBlock m ι) (hlookup : ∀ i : ι, (f (e.toFin i)).val = (g.out i).val) :
    (mkOfFn nodes graph f).table.map Fin.val =
      List.ofFn (fun j : Fin o => (g.out (e.ofFin j)).val) := by
  dsimp only [mkOfFn]
  rw [map_ofFn_eq]
  apply congrArg List.ofFn
  funext j
  simpa only [e.toFin_ofFin] using hlookup (e.ofFin j)

theorem matches_mkOfFn {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (nodes : ℕ) (graph : BooleanDAG m nodes) (f : Fin o → Fin (m + nodes))
    (g : GrandDAGBlock m ι)
    (hnodes : nodes = g.nodes)
    (hgraph : hnodes ▸ graph = g.graph)
    (hlookup : ∀ i : ι, (f (e.toFin i)).val = (g.out i).val) :
    General.Matches e (mkOfFn nodes graph f) g where
  nodes_eq := hnodes
  graph_eq := hgraph
  lookup_val := fun i => by
    rw [lookup_mkOfFn]
    exact hlookup i
  table_val := table_map_val_mkOfFn e nodes graph f g hlookup

/-- Tabulate any `GrandDAGBlock` into a `TableBlock` using `e : WireEnum ι o`. -/
def ofBlock {m o : ℕ} {ι : Type} (e : WireEnum ι o) (g : GrandDAGBlock m ι) :
    TableBlock m o :=
  mkOfFn g.nodes g.graph (fun j => g.out (e.ofFin j))

@[simp] theorem ofBlock_nodes {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (g : GrandDAGBlock m ι) :
    (ofBlock e g).nodes = g.nodes := rfl

theorem matches_ofBlock {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (g : GrandDAGBlock m ι) :
    General.Matches e (ofBlock e g) g :=
  matches_mkOfFn e g.nodes g.graph (fun j => g.out (e.ofFin j)) g rfl rfl
    (fun i => by simp)

/-- Initial `m`-input table block with `0` internal nodes. -/
def input (m : ℕ) : TableBlock m m :=
  mkOfFn 0 .nil id

@[simp] theorem input_nodes (m : ℕ) :
    (input m).nodes = 0 := rfl

theorem matches_input (m : ℕ) :
    General.Matches (WireEnum.fin m) (input m) (GrandDAGBlock.input m) :=
  matches_mkOfFn (WireEnum.fin m) 0 .nil id (GrandDAGBlock.input m) rfl rfl
    (fun _ => rfl)

/-- Reindex a `TableBlock` by materializing the new wire table along `sel : Fin o₂ → Fin o₁`. -/
def select {m o₁ o₂ : ℕ} (t : TableBlock m o₁) (sel : Fin o₂ → Fin o₁) :
    TableBlock m o₂ :=
  mkOfFn t.nodes t.graph (fun j => t.lookup (sel j))

@[simp] theorem select_nodes {m o₁ o₂ : ℕ} (t : TableBlock m o₁)
    (sel : Fin o₂ → Fin o₁) :
    (t.select sel).nodes = t.nodes := rfl

theorem matches_select_of {m o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m o₁) (g : GrandDAGBlock m ι)
    (sel : Fin o₂ → Fin o₁) (f : τ → ι)
    (h : General.Matches e₁ t g)
    (hsel : ∀ i : τ, sel (e₂.toFin i) = e₁.toFin (f i)) :
    General.Matches e₂ (t.select sel) (g.select f) := by
  refine matches_mkOfFn e₂ t.nodes t.graph (fun j => t.lookup (sel j))
    (g.select f) h.nodes_eq h.graph_eq (fun i => ?_)
  rw [hsel i]
  exact h.lookup_val (f i)

theorem matches_select {m o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m o₁) (g : GrandDAGBlock m ι) (f : τ → ι)
    (h : General.Matches e₁ t g) :
    General.Matches e₂ (t.select (fun j => e₁.toFin (f (e₂.ofFin j)))) (g.select f) :=
  matches_select_of e₁ e₂ t g _ f h (fun i => by simp)

/-- Functorial action on `GrandDAGBlock.Op` wire labels. -/
def mapOp {ι τ : Type} (f : ι → τ) : GrandDAGBlock.Op ι → GrandDAGBlock.Op τ
  | .constant b => .constant b
  | .neg a => .neg (f a)
  | .xor a b => .xor (f a) (f b)
  | .conj a b => .conj (f a) (f b)

@[simp] theorem mapOp_id {ι : Type} (op : GrandDAGBlock.Op ι) :
    mapOp id op = op := by
  cases op <;> rfl

@[simp] theorem mapOp_node {ι τ : Type} {k : ℕ} (f : ι → τ) (g : τ → Fin k)
    (op : GrandDAGBlock.Op ι) :
    (mapOp f op).node g = op.node (g ∘ f) := by
  cases op <;> rfl

/-- Append one Boolean node to `t` and extend the wire table by the new node address. -/
def push {m o : ℕ} (t : TableBlock m o) (op : GrandDAGBlock.Op (Fin o)) :
    TableBlock m (o + 1) :=
  mkOfFn (t.nodes + 1) (t.graph.snoc (op.node t.lookup))
    (splitFin (fun j => Fin.castSucc (t.lookup j)) (fun _ => Fin.last (m + t.nodes)))

@[simp] theorem push_nodes {m o : ℕ} (t : TableBlock m o)
    (op : GrandDAGBlock.Op (Fin o)) :
    (t.push op).nodes = t.nodes + 1 := rfl

theorem matches_push {m o : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (op : GrandDAGBlock.Op ι) (ht : General.Matches e t g) :
    General.Matches (e.sum WireEnum.unit) (t.push (mapOp e.toFin op)) (g.push op) := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  rcases ht with ⟨htnodes, htgraph, htlookup, _⟩
  dsimp only at htnodes htgraph htlookup
  subst htnodes
  dsimp only at htgraph
  subst htgraph
  let t0 : TableBlock m o := ⟨tn, tgraph, ttable, tlen⟩
  have hout : t0.lookup ∘ e.toFin = gout := by
    funext i
    exact Fin.ext (htlookup i)
  refine matches_mkOfFn (e.sum WireEnum.unit) (tn + 1)
    (tgraph.snoc ((mapOp e.toFin op).node t0.lookup))
    (splitFin (fun j => Fin.castSucc (t0.lookup j)) (fun _ => Fin.last (m + tn)))
    (GrandDAGBlock.push ⟨tn, tgraph, gout⟩ op)
    rfl ?_ (fun x => ?_)
  · dsimp only [GrandDAGBlock.push]
    rw [mapOp_node, hout]
  · cases x with
    | inl i =>
        dsimp only [WireEnum.sum, Sum.elim_inl, GrandDAGBlock.push]
        rw [splitFin_castAdd]
        simp only [Fin.val_castSucc]
        exact htlookup i
    | inr _ =>
        dsimp only [WireEnum.sum, Sum.elim_inr, GrandDAGBlock.push]
        rw [splitFin_natAdd]

theorem matches_push_fin {m o : ℕ} (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (op : GrandDAGBlock.Op (Fin o)) (ht : General.Matches (WireEnum.fin o) t g) :
    General.Matches ((WireEnum.fin o).sum WireEnum.unit) (t.push op) (g.push op) := by
  simpa only [WireEnum.fin, mapOp_id] using matches_push (WireEnum.fin o) t g op ht

/-- Materialize an argument wire-address table before splicing a sub-DAG. -/
def freezeArgs {m k o₁ : ℕ} (t : TableBlock m o₁) (args : Fin k → Fin o₁) :
    Fin k → Fin (m + t.nodes) :=
  let argTable : List (Fin (m + t.nodes)) := List.ofFn (fun i : Fin k => t.lookup (args i))
  fun i => argTable.get ⟨i.val, by simp [argTable]⟩

@[simp] theorem freezeArgs_apply {m k o₁ : ℕ} (t : TableBlock m o₁)
    (args : Fin k → Fin o₁) (i : Fin k) :
    freezeArgs t args i = t.lookup (args i) := by
  dsimp only [freezeArgs]
  rw [List.get_ofFn]
  exact congrArg (fun j : Fin k => t.lookup (args j)) (Fin.ext (by simp))

/-- Splice table block `u` into `t` using frozen argument table `args`. -/
def splice {m k o₁ o₂ : ℕ} (t : TableBlock m o₁) (u : TableBlock k o₂)
    (args : Fin k → Fin o₁) : TableBlock m (o₁ + o₂) :=
  mkOfFn (t.nodes + u.nodes)
    (booleanDAGSplice t.graph (freezeArgs t args) u.graph)
    (splitFin
      (fun j₁ => Fin.castLE (by omega) (t.lookup j₁))
      (fun j₂ => booleanSpliceSource (freezeArgs t args) (u.lookup j₂)))

@[simp] theorem splice_nodes {m k o₁ o₂ : ℕ} (t : TableBlock m o₁)
    (u : TableBlock k o₂) (args : Fin k → Fin o₁) :
    (t.splice u args).nodes = t.nodes + u.nodes := rfl

theorem matches_splice {m k o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m o₁) (g : GrandDAGBlock m ι)
    (u : TableBlock k o₂) (h : GrandDAGBlock k τ)
    (args : Fin k → ι)
    (ht : General.Matches e₁ t g) (hu : General.Matches e₂ u h) :
    General.Matches (e₁.sum e₂) (t.splice u (fun i => e₁.toFin (args i))) (g.splice h args) := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  rcases u with ⟨un, ugraph, utable, ulen⟩
  rcases h with ⟨hn, hgraph, hout⟩
  rcases ht with ⟨htnodes, htgraph, htlookup, _⟩
  rcases hu with ⟨hunodes, hugraph, hulookup, _⟩
  dsimp only at htnodes htgraph htlookup hunodes hugraph hulookup
  subst htnodes
  subst hunodes
  dsimp only at htgraph hugraph
  subst htgraph
  subst hugraph
  let t0 : TableBlock m o₁ := ⟨tn, tgraph, ttable, tlen⟩
  let u0 : TableBlock k o₂ := ⟨un, ugraph, utable, ulen⟩
  have harg : freezeArgs t0 (fun i => e₁.toFin (args i)) = gout ∘ args := by
    funext i
    rw [freezeArgs_apply]
    exact Fin.ext (htlookup (args i))
  refine matches_mkOfFn (e₁.sum e₂) (tn + un)
    (booleanDAGSplice tgraph (freezeArgs t0 (fun i => e₁.toFin (args i))) ugraph)
    (splitFin
      (fun j₁ => Fin.castLE (by change m + tn ≤ m + (tn + un); omega) (t0.lookup j₁))
      (fun j₂ => booleanSpliceSource (freezeArgs t0 (fun i => e₁.toFin (args i))) (u0.lookup j₂)))
    (GrandDAGBlock.splice ⟨tn, tgraph, gout⟩ ⟨un, ugraph, hout⟩ args)
    rfl ?_ (fun x => ?_)
  · dsimp only [GrandDAGBlock.splice]
    rw [harg]
  · cases x with
    | inl i =>
        dsimp only [WireEnum.sum, Sum.elim_inl, GrandDAGBlock.splice]
        rw [splitFin_castAdd]
        simp only [Fin.val_castLE]
        exact htlookup i
    | inr j =>
        dsimp only [WireEnum.sum, Sum.elim_inr, GrandDAGBlock.splice]
        rw [splitFin_natAdd, harg]
        have huj : u0.lookup (e₂.toFin j) = hout j := Fin.ext (hulookup j)
        rw [huj]

theorem matches_splice_fin {m k o₁ o₂ : ℕ}
    (t : TableBlock m o₁) (g : GrandDAGBlock m (Fin o₁))
    (u : TableBlock k o₂) (h : GrandDAGBlock k (Fin o₂))
    (args : Fin k → Fin o₁)
    (ht : General.Matches (WireEnum.fin o₁) t g)
    (hu : General.Matches (WireEnum.fin o₂) u h) :
    General.Matches ((WireEnum.fin o₁).sum (WireEnum.fin o₂)) (t.splice u args) (g.splice h args) :=
  matches_splice (WireEnum.fin o₁) (WireEnum.fin o₂) t g u h args ht hu

/-- Store selected right-hand outputs into a finite table of width `o₁`. -/
def store {m o₁ o₂ : ℕ} (t : TableBlock m (o₁ + o₂))
    (dst : Fin o₁ → Option (Fin o₂)) : TableBlock m o₁ :=
  t.select (fun j₁ => (dst j₁).elim (Fin.castAdd o₂ j₁) (Fin.natAdd o₁))

@[simp] theorem store_nodes {m o₁ o₂ : ℕ} (t : TableBlock m (o₁ + o₂))
    (dst : Fin o₁ → Option (Fin o₂)) :
    (t.store dst).nodes = t.nodes := rfl

theorem matches_store {m o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m (o₁ + o₂)) (g : GrandDAGBlock m (ι ⊕ τ))
    (dst : ι → Option τ) (h : General.Matches (e₁.sum e₂) t g) :
    General.Matches e₁ (t.store (fun j₁ => (dst (e₁.ofFin j₁)).map e₂.toFin))
      (GrandDAGCounts.store g dst) := by
  apply matches_select_of (e₁.sum e₂) e₁ t g
    (fun j₁ => ((dst (e₁.ofFin j₁)).map e₂.toFin).elim (Fin.castAdd o₂ j₁) (Fin.natAdd o₁))
    (fun i => (dst i).elim (.inl i) Sum.inr) h
  intro i
  rw [e₁.ofFin_toFin]
  cases dst i <;> rfl

/-- Finite-table mux gadget block of width `w`. -/
def muxTableBlock (w : ℕ) : TableBlock (2 * w + 1) w :=
  mkOfFn (3 * w) (booleanWordMuxDAG w) (booleanWordMuxSelect w)

@[simp] theorem muxTableBlock_nodes (w : ℕ) :
    (muxTableBlock w).nodes = 3 * w := rfl

/-- Finite-table unsigned mux operation. -/
def mux {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) (c : Fin o) :
    TableBlock m (o + w) :=
  t.splice (muxTableBlock w) (booleanMuxSources w a b c)

@[simp] theorem mux_nodes {m o w : ℕ} (t : TableBlock m o)
    (a b : Fin w → Fin o) (c : Fin o) :
    (t.mux a b c).nodes = t.nodes + 3 * w := rfl

private theorem booleanMuxSources_comp {ι τ : Type} (w : ℕ)
    (a b : Fin w → ι) (c : ι) (f : ι → τ) :
    booleanMuxSources w (f ∘ a) (f ∘ b) (f c) = f ∘ booleanMuxSources w a b c := by
  funext j
  by_cases hj : j.val < w
  · simp [booleanMuxSources, hj]
  · by_cases hk : j.val < 2 * w <;> simp [booleanMuxSources, hj, hk]

private theorem pair_comp {ι τ : Type} (w : ℕ)
    (a b : Fin w → ι) (f : ι → τ) :
    GrandDAGCounts.pair w (f ∘ a) (f ∘ b) = f ∘ GrandDAGCounts.pair w a b := by
  funext j
  by_cases hj : j.val < w <;> simp [GrandDAGCounts.pair, hj]

private theorem mux_eq_splice {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (c : ι) :
    GrandDAGCounts.mux g a b c =
      g.splice ⟨3 * w, booleanWordMuxDAG w, booleanWordMuxSelect w⟩
        (booleanMuxSources w a b c) := rfl

theorem matches_mux {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (c : ι) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin w))
      (t.mux (e.toFin ∘ a) (e.toFin ∘ b) (e.toFin c))
      (GrandDAGCounts.mux g a b c) := by
  unfold mux
  rw [booleanMuxSources_comp, mux_eq_splice]
  exact matches_splice e (WireEnum.fin w) t g (muxTableBlock w)
    ⟨3 * w, booleanWordMuxDAG w, booleanWordMuxSelect w⟩
    (booleanMuxSources w a b c) ht
    (matches_mkOfFn (WireEnum.fin w) (3 * w) (booleanWordMuxDAG w)
      (booleanWordMuxSelect w)
      ⟨3 * w, booleanWordMuxDAG w, booleanWordMuxSelect w⟩
      rfl rfl (fun _ => rfl))

/-- Finite-table conditional subtraction / comparison gadget block of width `w`. -/
def geTableBlock (w : ℕ) : TableBlock (2 * w) 1 :=
  mkOfFn (7 * w + 1 + 3 * w + 1) (booleanWordCondSubDAG w)
    (fun _ => booleanWordCondSubSelect w (Fin.last w))

@[simp] theorem geTableBlock_nodes (w : ℕ) :
    (geTableBlock w).nodes = 7 * w + 1 + 3 * w + 1 := rfl

/-- Finite-table unsigned `ge` comparison operation. -/
def ge {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    TableBlock m (o + 1) :=
  t.splice (geTableBlock w) (GrandDAGCounts.pair w a b)

@[simp] theorem ge_nodes {m o w : ℕ} (t : TableBlock m o)
    (a b : Fin w → Fin o) :
    (t.ge a b).nodes = t.nodes + (7 * w + 1 + 3 * w + 1) := rfl

private theorem ge_eq_splice {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) :
    GrandDAGCounts.ge g a b =
      g.splice ⟨7 * w + 1 + 3 * w + 1, booleanWordCondSubDAG w,
        fun _ => booleanWordCondSubSelect w (Fin.last w)⟩
        (GrandDAGCounts.pair w a b) := rfl

theorem matches_ge {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum WireEnum.unit)
      (t.ge (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.ge g a b) := by
  unfold ge
  rw [pair_comp, ge_eq_splice]
  exact matches_splice e WireEnum.unit t g (geTableBlock w)
    ⟨7 * w + 1 + 3 * w + 1, booleanWordCondSubDAG w,
      fun _ => booleanWordCondSubSelect w (Fin.last w)⟩
    (GrandDAGCounts.pair w a b) ht
    (matches_mkOfFn WireEnum.unit (7 * w + 1 + 3 * w + 1) (booleanWordCondSubDAG w)
      (fun _ => booleanWordCondSubSelect w (Fin.last w))
      ⟨7 * w + 1 + 3 * w + 1, booleanWordCondSubDAG w,
        fun _ => booleanWordCondSubSelect w (Fin.last w)⟩
      rfl rfl (fun _ => rfl))

/-- Finite-table unsigned `clip` (minimum) operation. -/
def clip {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    TableBlock m (o + w) :=
  let h := t.ge a b
  let v := h.mux (fun j => Fin.castAdd 1 (b j)) (fun j => Fin.castAdd 1 (a j))
    (Fin.natAdd o 0)
  v.select (splitFin (fun i => Fin.castAdd w (Fin.castAdd 1 i))
    (fun j => Fin.natAdd (o + 1) j))

@[simp] theorem clip_nodes {m o w : ℕ} (t : TableBlock m o)
    (a b : Fin w → Fin o) :
    (t.clip a b).nodes = t.nodes + (13 * w + 2) := by
  simp only [clip, select_nodes, mux_nodes, ge_nodes]
  omega

theorem matches_clip {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin w))
      (t.clip (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.clip g a b) := by
  have hh := matches_ge e t g a b ht
  have hv := matches_mux (e.sum WireEnum.unit) (t.ge (e.toFin ∘ a) (e.toFin ∘ b))
    (GrandDAGCounts.ge g a b) (Sum.inl ∘ b) (Sum.inl ∘ a) (.inr ()) hh
  apply matches_select_of ((e.sum WireEnum.unit).sum (WireEnum.fin w))
    (e.sum (WireEnum.fin w)) _ _
    (splitFin (fun i => Fin.castAdd w (Fin.castAdd 1 i)) (fun j => Fin.natAdd (o + 1) j))
    (Sum.elim (fun i => .inl (.inl i)) Sum.inr) hv
  intro x
  cases x with
  | inl i => simp [WireEnum.fin]
  | inr j => simp [WireEnum.fin]

/-- Finite-table unsigned `nonzero` test operation. -/
def nonzero {m o w : ℕ} (t : TableBlock m o) (a : Fin w → Fin o) :
    TableBlock m (o + 1) :=
  let z := t.push (.constant false)
  let h := z.ge (fun _ => Fin.natAdd o 0) (fun j => Fin.castAdd 1 (a j))
  let v := h.push (.neg (Fin.natAdd (o + 1) 0))
  v.select (splitFin
    (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
    (fun _ => Fin.natAdd ((o + 1) + 1) 0))

@[simp] theorem nonzero_nodes {m o w : ℕ} (t : TableBlock m o)
    (a : Fin w → Fin o) :
    (t.nonzero a).nodes = t.nodes + (10 * w + 4) := by
  simp only [nonzero, select_nodes, push_nodes, ge_nodes]
  omega

theorem matches_nonzero {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum WireEnum.unit)
      (t.nonzero (e.toFin ∘ a))
      (GrandDAGCounts.nonzero g a) := by
  have hz := matches_push e t g (.constant false) ht
  have hh := matches_ge (e.sum WireEnum.unit) (t.push (.constant false))
    (g.push (.constant false)) (fun _ => .inr ()) (Sum.inl ∘ a) hz
  have hv := matches_push ((e.sum WireEnum.unit).sum WireEnum.unit) _ _
    (.neg (.inr ())) hh
  apply matches_select_of (((e.sum WireEnum.unit).sum WireEnum.unit).sum WireEnum.unit)
    (e.sum WireEnum.unit) _ _
    (splitFin
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
      (fun _ => Fin.natAdd ((o + 1) + 1) 0))
    (Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => .inr ())) hv
  intro x
  cases x with
  | inl i => simp
  | inr _ => simp

/-- Finite-table schoolbook multiplier block of width `w`. -/
def mulTableBlock (w : ℕ) : TableBlock (2 * w) (2 * w) :=
  mkOfFn (booleanWordMulProgram w).nodes (booleanWordMulProgram w).graph
    (booleanWordMulSelect w)

@[simp] theorem mulTableBlock_nodes (w : ℕ) :
    (mulTableBlock w).nodes = (booleanWordMulProgram w).nodes := rfl

/-- Finite-table unsigned multiplication operation. -/
def mul {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    TableBlock m (o + 2 * w) :=
  t.splice (mulTableBlock w) (GrandDAGCounts.pair w a b)

@[simp] theorem mul_nodes {m o w : ℕ} (t : TableBlock m o)
    (a b : Fin w → Fin o) :
    (t.mul a b).nodes = t.nodes + (booleanWordMulProgram w).nodes := rfl

private theorem mul_eq_splice {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) :
    GrandDAGCounts.mul g a b =
      g.splice ⟨(booleanWordMulProgram w).nodes, (booleanWordMulProgram w).graph,
        booleanWordMulSelect w⟩
        (GrandDAGCounts.pair w a b) := rfl

theorem matches_mul {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin (2 * w)))
      (t.mul (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.mul g a b) := by
  unfold mul
  rw [pair_comp, mul_eq_splice]
  exact matches_splice e (WireEnum.fin (2 * w)) t g (mulTableBlock w)
    ⟨(booleanWordMulProgram w).nodes, (booleanWordMulProgram w).graph,
      booleanWordMulSelect w⟩
    (GrandDAGCounts.pair w a b) ht
    (matches_mkOfFn (WireEnum.fin (2 * w)) (booleanWordMulProgram w).nodes
      (booleanWordMulProgram w).graph (booleanWordMulSelect w)
      ⟨(booleanWordMulProgram w).nodes, (booleanWordMulProgram w).graph,
        booleanWordMulSelect w⟩
      rfl rfl (fun _ => rfl))

/-- Finite-table long-division block of width `w`. -/
def divTableBlock (w : ℕ) : TableBlock (2 * w) w :=
  mkOfFn ((booleanWordDivProgram w).nodes + w) (booleanWordDivDAG w)
    (fun j => booleanWordDivSelect w ⟨j.val, by have := j.isLt; omega⟩)

@[simp] theorem divTableBlock_nodes (w : ℕ) :
    (divTableBlock w).nodes = (booleanWordDivProgram w).nodes + w := rfl

/-- Finite-table unsigned division operation. -/
def divide {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    TableBlock m (o + w) :=
  t.splice (divTableBlock w) (GrandDAGCounts.pair w a b)

@[simp] theorem divide_nodes {m o w : ℕ} (t : TableBlock m o)
    (a b : Fin w → Fin o) :
    (t.divide a b).nodes = t.nodes + ((booleanWordDivProgram w).nodes + w) := rfl

private theorem divide_eq_splice {m w : ℕ} {ι : Type} (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) :
    GrandDAGCounts.divide g a b =
      g.splice ⟨(booleanWordDivProgram w).nodes + w, booleanWordDivDAG w,
        fun j => booleanWordDivSelect w ⟨j.val, by have := j.isLt; omega⟩⟩
        (GrandDAGCounts.pair w a b) := rfl

theorem matches_divide {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin w))
      (t.divide (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.divide g a b) := by
  unfold divide
  rw [pair_comp, divide_eq_splice]
  exact matches_splice e (WireEnum.fin w) t g (divTableBlock w)
    ⟨(booleanWordDivProgram w).nodes + w, booleanWordDivDAG w,
      fun j => booleanWordDivSelect w ⟨j.val, by have := j.isLt; omega⟩⟩
    (GrandDAGCounts.pair w a b) ht
    (matches_mkOfFn (WireEnum.fin w) ((booleanWordDivProgram w).nodes + w)
      (booleanWordDivDAG w)
      (fun j => booleanWordDivSelect w ⟨j.val, by have := j.isLt; omega⟩)
      ⟨(booleanWordDivProgram w).nodes + w, booleanWordDivDAG w,
        fun j => booleanWordDivSelect w ⟨j.val, by have := j.isLt; omega⟩⟩
      rfl rfl (fun _ => rfl))

private theorem shift_comp {α β : Type} (w k : ℕ) (a : Fin w → α) (z : α) (f : α → β) :
    splitFin (fun _ : Fin k => f z) (f ∘ a) = f ∘ GrandDAGCounts.shift w k a z := by
  funext j
  refine fin_add_cases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp [GrandDAGCounts.shift]
  · simp [GrandDAGCounts.shift]

private theorem pad_comp {α β : Type} (w v : ℕ) (a : Fin w → α) (z : α) (f : α → β) :
    GrandDAGCounts.pad w v (f ∘ a) (f z) = f ∘ GrandDAGCounts.pad w v a z := by
  funext j
  by_cases hj : j.val < w <;> simp [GrandDAGCounts.pad, hj]

/-- Finite-table `(k + 1)`-bit count constructor. -/
def count {m o w : ℕ} (t : TableBlock m o) (k : ℕ) (hw : 0 < w) (a b : Fin w → Fin o) :
    TableBlock m (o + (k + 1)) :=
  let p := t.clip a b
  let z := p.push (.constant false)
  let num : Fin (k + w) → Fin ((o + w) + 1) :=
    splitFin (fun _ => Fin.natAdd (o + w) 0) (fun j => Fin.castAdd 1 (Fin.natAdd o j))
  let den : Fin (k + w) → Fin ((o + w) + 1) :=
    GrandDAGCounts.pad w (k + w) (fun j => Fin.castAdd 1 (Fin.castAdd w (b j)))
      (Fin.natAdd (o + w) 0)
  let q := z.divide num den
  q.select (splitFin
    (fun i => Fin.castAdd (k + w) (Fin.castAdd 1 (Fin.castAdd w i)))
    (fun j => Fin.natAdd ((o + w) + 1) ⟨j.val, by have := j.isLt; omega⟩))

@[simp] theorem count_nodes {m o w : ℕ} (t : TableBlock m o)
    (k : ℕ) (hw : 0 < w) (a b : Fin w → Fin o) :
    (t.count k hw a b).nodes =
      t.nodes + (13 * w + 3 + (booleanWordDivProgram (k + w)).nodes + (k + w)) := by
  simp only [count, select_nodes, divide_nodes, push_nodes, clip_nodes]
  omega

theorem matches_count {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (k : ℕ) (hw : 0 < w) (a b : Fin w → ι) (ht : General.Matches e t g) :
    General.Matches (e.sum (WireEnum.fin (k + 1)))
      (t.count k hw (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.count g k hw a b) := by
  have hp := matches_clip e t g a b ht
  have hz := matches_push (e.sum (WireEnum.fin w)) _ _ (.constant false) hp
  let ez := (e.sum (WireEnum.fin w)).sum WireEnum.unit
  have hnum : splitFin (fun _ : Fin k => Fin.natAdd (o + w) 0)
      (fun j : Fin w => Fin.castAdd 1 (Fin.natAdd o j)) =
      ez.toFin ∘ GrandDAGCounts.shift w k (fun j : Fin w => (.inl (.inr j) : (ι ⊕ Fin w) ⊕ Unit))
        (.inr ()) :=
    shift_comp w k (fun j : Fin w => (.inl (.inr j) : (ι ⊕ Fin w) ⊕ Unit)) (.inr ()) ez.toFin
  have hden : GrandDAGCounts.pad w (k + w)
      (fun j : Fin w => Fin.castAdd 1 (Fin.castAdd w (e.toFin (b j)))) (Fin.natAdd (o + w) 0) =
      ez.toFin ∘ GrandDAGCounts.pad w (k + w)
        (fun j : Fin w => (.inl (.inl (b j)) : (ι ⊕ Fin w) ⊕ Unit)) (.inr ()) :=
    pad_comp w (k + w) (fun j : Fin w => (.inl (.inl (b j)) : (ι ⊕ Fin w) ⊕ Unit))
      (.inr ()) ez.toFin
  have hq : General.Matches (ez.sum (WireEnum.fin (k + w)))
      (divide ((t.clip (e.toFin ∘ a) (e.toFin ∘ b)).push (.constant false))
        (splitFin (fun _ : Fin k => Fin.natAdd (o + w) 0)
          (fun j : Fin w => Fin.castAdd 1 (Fin.natAdd o j)))
        (GrandDAGCounts.pad w (k + w) (fun j => Fin.castAdd 1 (Fin.castAdd w (e.toFin (b j))))
          (Fin.natAdd (o + w) 0)))
      (GrandDAGCounts.divide ((GrandDAGCounts.clip g a b).push (.constant false))
        (GrandDAGCounts.shift w k (fun j => .inl (.inr j)) (.inr ()))
        (GrandDAGCounts.pad w (k + w) (fun j => .inl (.inl (b j))) (.inr ()))) := by
    rw [hnum, hden]
    exact matches_divide ez _ _ _ _ hz
  apply matches_select_of (ez.sum (WireEnum.fin (k + w))) (e.sum (WireEnum.fin (k + 1))) _ _
    (splitFin
      (fun i => Fin.castAdd (k + w) (Fin.castAdd 1 (Fin.castAdd w i)))
      (fun j => Fin.natAdd ((o + w) + 1) ⟨j.val, by have := j.isLt; omega⟩))
    (Sum.elim (fun i => .inl (.inl (.inl i)))
      (fun j => .inr ⟨j.val, by have := j.isLt; omega⟩)) hq
  intro x
  cases x with
  | inl i => simp [ez, WireEnum.fin]
  | inr j => simp [ez, WireEnum.fin]

/-- Execute one register program `Step` on a finite-table block. -/
def step {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o)
    (s : GrandDAGCounts.Step ι) : TableBlock m o :=
  match s with
  | .call (w := w) h args dst =>
      let u := ofBlock (WireEnum.fin w) h
      (t.splice u (fun i => e.toFin (args i))).store
        (fun j₁ => (dst (e.ofFin j₁)).map (WireEnum.fin w).toFin)
  | .mux (w := w) a b c dst =>
      (t.mux (e.toFin ∘ a) (e.toFin ∘ b) (e.toFin c)).store
        (fun j₁ => (dst (e.ofFin j₁)).map (WireEnum.fin w).toFin)
  | .clip (w := w) a b dst =>
      (t.clip (e.toFin ∘ a) (e.toFin ∘ b)).store
        (fun j₁ => (dst (e.ofFin j₁)).map (WireEnum.fin w).toFin)
  | .nonzero a dst =>
      (t.nonzero (e.toFin ∘ a)).store
        (fun j₁ => (dst (e.ofFin j₁)).map WireEnum.unit.toFin)
  | .conj a b dst =>
      (t.push (.conj (e.toFin a) (e.toFin b))).store
        (fun j₁ => (dst (e.ofFin j₁)).map WireEnum.unit.toFin)
  | .mul (w := w) a b dst =>
      (t.mul (e.toFin ∘ a) (e.toFin ∘ b)).store
        (fun j₁ => (dst (e.ofFin j₁)).map (WireEnum.fin (2 * w)).toFin)

@[simp] theorem step_nodes {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (s : GrandDAGCounts.Step ι) :
    (t.step e s).nodes = t.nodes + s.nodeCost := by
  cases s <;> simp [step, GrandDAGCounts.Step.nodeCost]

theorem matches_step {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι) (s : GrandDAGCounts.Step ι)
    (ht : General.Matches e t g) :
    General.Matches e (t.step e s) (s.emit g) := by
  cases s with
  | call h args dst =>
      exact matches_store e (WireEnum.fin _) _ _ dst
        (matches_splice e (WireEnum.fin _) t g _ h args ht
          (matches_ofBlock (WireEnum.fin _) h))
  | mux a b c dst =>
      exact matches_store e (WireEnum.fin _) _ _ dst (matches_mux e t g a b c ht)
  | clip a b dst =>
      exact matches_store e (WireEnum.fin _) _ _ dst (matches_clip e t g a b ht)
  | nonzero a dst =>
      exact matches_store e WireEnum.unit _ _ dst (matches_nonzero e t g a ht)
  | conj a b dst =>
      exact matches_store e WireEnum.unit _ _ dst (matches_push e t g (.conj a b) ht)
  | mul a b dst =>
      exact matches_store e (WireEnum.fin _) _ _ dst (matches_mul e t g a b ht)

/-- Execute a list of register program `Step`s on a finite-table block. -/
def run {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o) :
    List (GrandDAGCounts.Step ι) → TableBlock m o
  | [] => t
  | s :: ss => run e (t.step e s) ss

@[simp] theorem run_nodes {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (ss : List (GrandDAGCounts.Step ι)) :
    (t.run e ss).nodes = t.nodes + (ss.map GrandDAGCounts.Step.nodeCost).sum := by
  induction ss generalizing t with
  | nil => simp [run]
  | cons s ss ih => simp [run, ih, Nat.add_assoc]

theorem matches_run {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (ss : List (GrandDAGCounts.Step ι)) (ht : General.Matches e t g) :
    General.Matches e (t.run e ss) (GrandDAGCounts.run g ss) := by
  induction ss generalizing t g with
  | nil => exact ht
  | cons s ss ih =>
      exact ih (t.step e s) (s.emit g) (matches_step e t g s ht)

/-- Cast a physical wire embedding along a node-count equality `n₁ = n₂`. -/
def castEmbedding {m n₁ n₂ o L : ℕ} (hn : n₁ = n₂)
    (emb : Fin (m + n₂ + o) ↪ Fin L) : Fin (m + n₁ + o) ↪ Fin L :=
  hn ▸ emb

/-- Emit the lowered finite gate word of a `TableBlock`. -/
def code {m o L : ℕ} (t : TableBlock m o) (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    List FiniteGateCode :=
  grandBooleanCode t.graph t.lookup emb

/-- Bound on the lowered finite gate-word length of a `TableBlock`. -/
theorem code_length_le {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.code emb).length ≤ 30 * t.nodes + o :=
  (grandBooleanCode_resources t.graph t.lookup emb).2.2.2

/-- Lowering a `TableBlock` that matches `g : GrandDAGBlock m (Fin o)` under
`WireEnum.fin o` yields the exact same `grandBooleanCode` as `g`. -/
theorem tableBlock_grandBooleanCode_eq {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : General.Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    grandBooleanCode t.graph t.lookup (castEmbedding h.nodes_eq emb) =
      grandBooleanCode g.graph g.out emb := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  rcases h with ⟨hnodes, hgraph, hlookup, _⟩
  dsimp only at hnodes hgraph hlookup
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  have hout : lookup ⟨tn, tgraph, ttable, tlen⟩ = gout := by
    funext i
    exact Fin.ext (hlookup i)
  rw [hout]
  rfl

/-- Lowering bridge with explicit embedding correspondence on wire indices. -/
theorem tableBlock_grandBooleanCode_eq_of {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : General.Matches (WireEnum.fin o) t g)
    (embT : Fin (m + t.nodes + o) ↪ Fin L)
    (embG : Fin (m + g.nodes + o) ↪ Fin L)
    (hemb : ∀ (i : Fin (m + t.nodes + o)) (j : Fin (m + g.nodes + o)),
      i.val = j.val → embT i = embG j) :
    grandBooleanCode t.graph t.lookup embT =
      grandBooleanCode g.graph g.out embG := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  rcases h with ⟨hnodes, hgraph, hlookup, _⟩
  dsimp only at hnodes hgraph hlookup
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  have hout : lookup ⟨tn, tgraph, ttable, tlen⟩ = gout := by
    funext i
    exact Fin.ext (hlookup i)
  have he : embT = embG := Function.Embedding.ext (fun i => hemb i i rfl)
  rw [hout, he]

end TableBlock

namespace Matches

theorem code_eq {m o L : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    t.code (TableBlock.castEmbedding h.nodes_eq emb) =
      grandBooleanCode g.graph (fun j : Fin o => g.out (e.ofFin j)) emb := by
  rcases t with ⟨tn, tgraph, ttable, tlen⟩
  rcases g with ⟨gn, ggraph, gout⟩
  have hout : ∀ j : Fin o,
      (TableBlock.lookup ⟨tn, tgraph, ttable, tlen⟩ j).val = (gout (e.ofFin j)).val :=
    h.lookup_ofFin_val
  rcases h with ⟨hnodes, hgraph, _, _⟩
  dsimp only at hnodes hgraph
  subst hnodes
  dsimp only at hgraph
  subst hgraph
  have hfun : TableBlock.lookup ⟨tn, tgraph, ttable, tlen⟩ =
      fun j : Fin o => gout (e.ofFin j) := by
    funext j
    exact Fin.ext (hout j)
  unfold TableBlock.code
  rw [hfun]
  rfl

theorem code_length_eq {m o L : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.code (TableBlock.castEmbedding h.nodes_eq emb)).length =
      (grandBooleanCode g.graph (fun j : Fin o => g.out (e.ofFin j)) emb).length := by
  rw [h.code_eq emb]

end Matches

namespace TableBlock

theorem code_length_eq {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : General.Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.code (castEmbedding h.nodes_eq emb)).length =
      (grandBooleanCode g.graph g.out emb).length :=
  h.code_length_eq emb

end TableBlock

export TableBlock (table_map_val_length lookup_val_lt mem_table_val_lt
  ofBlock_nodes input_nodes select_nodes push_nodes splice_nodes store_nodes
  muxTableBlock_nodes mux_nodes geTableBlock_nodes ge_nodes
  clip_nodes nonzero_nodes mulTableBlock_nodes mul_nodes
  divTableBlock_nodes divide_nodes count_nodes step_nodes run_nodes
  code_length_le code_length_eq
  matches_ofBlock matches_input matches_select matches_select_of
  matches_push matches_push_fin matches_splice matches_splice_fin
  matches_store matches_mux matches_ge matches_clip matches_nonzero
  matches_mul matches_divide matches_count matches_step matches_run
  tableBlock_grandBooleanCode_eq tableBlock_grandBooleanCode_eq_of)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
