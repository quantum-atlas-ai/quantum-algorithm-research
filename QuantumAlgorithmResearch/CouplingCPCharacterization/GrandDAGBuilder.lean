import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-! Append-only source blocks for the grand cleanup compiler. These blocks
retain actual shared DAGs and wire selectors, rather than truth tables or
function oracles. They are a new backend; Python's hash-consed emission is
not asserted to be the same syntax. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000

structure GrandDAGBlock (m : ℕ) (ι : Type) where
  nodes : ℕ
  graph : BooleanDAG m nodes
  out : ι → Fin (m+nodes)

namespace GrandDAGBlock
variable {m k : ℕ} {ι τ σ : Type}

def value (g : GrandDAGBlock m ι) (x : Reg m) : ι → Bool :=
  fun i => booleanDAGValue g.graph x (g.out i)

def input (m : ℕ) : GrandDAGBlock m (Fin m) := ⟨0, .nil, id⟩

def select (g : GrandDAGBlock m ι) (f : τ → ι) : GrandDAGBlock m τ :=
  ⟨g.nodes, g.graph, g.out ∘ f⟩

@[simp] theorem value_input (x : Reg m) : (input m).value x = x := rfl
@[simp] theorem value_select (g : GrandDAGBlock m ι) (f : τ → ι) (x : Reg m) :
    (g.select f).value x = g.value x ∘ f := rfl
@[simp] theorem nodes_select (g : GrandDAGBlock m ι) (f : τ → ι) :
    (g.select f).nodes = g.nodes := rfl

inductive Op (ι : Type) where
  | constant (b : Bool)
  | neg (a : ι)
  | xor (a b : ι)
  | conj (a b : ι)

def Op.node (f : ι → Fin k) : Op ι → BooleanNode k
  | .constant b => .constant b
  | .neg a => .neg (f a)
  | .xor a b => .xor (f a) (f b)
  | .conj a b => .conj (f a) (f b)

def Op.value (x : ι → Bool) : Op ι → Bool
  | .constant b => b
  | .neg a => !(x a)
  | .xor a b => x a ^^ x b
  | .conj a b => x a && x b

def push (g : GrandDAGBlock m ι) (op : Op ι) : GrandDAGBlock m (ι ⊕ Unit) where
  nodes := g.nodes+1
  graph := g.graph.snoc (op.node g.out)
  out := Sum.elim (fun i => Fin.castSucc (g.out i)) (fun _ => Fin.last (m+g.nodes))

@[simp] theorem nodes_push (g : GrandDAGBlock m ι) (op : Op ι) :
    (g.push op).nodes = g.nodes+1 := rfl

@[simp] theorem value_push_left (g : GrandDAGBlock m ι) (op : Op ι)
    (x : Reg m) (i : ι) : (g.push op).value x (.inl i) = g.value x i := by
  exact Fin.lastCases_castSucc (n := m+g.nodes) (motive := fun _ => Bool)
    (last := booleanNodeValue (op.node g.out) (booleanDAGValue g.graph x))
    (cast := booleanDAGValue g.graph x) (g.out i)

@[simp] theorem value_push_right (g : GrandDAGBlock m ι) (op : Op ι)
    (x : Reg m) (u : Unit) : (g.push op).value x (.inr u) = op.value (g.value x) := by
  trans booleanNodeValue (op.node g.out) (booleanDAGValue g.graph x)
  · exact Fin.lastCases_last (n := m+g.nodes) (motive := fun _ => Bool)
      (last := booleanNodeValue (op.node g.out) (booleanDAGValue g.graph x))
      (cast := booleanDAGValue g.graph x)
  · cases op <;> rfl

def splice (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) : GrandDAGBlock m (ι ⊕ τ) where
  nodes := g.nodes+h.nodes
  graph := booleanDAGSplice g.graph (g.out ∘ args) h.graph
  out := Sum.elim (fun i => Fin.castLE (by omega) (g.out i))
    (fun j => booleanSpliceSource (g.out ∘ args) (h.out j))

/- The accumulator construction was first checked in the research diagnostic
`boolean_dag_splice_accumulator_candidate.lean`. Here it is private to the
block constructor: no Frozen splice constant or arithmetic implementation is
replaced. Both traversals have their recursive call in tail position. -/
private inductive SpliceTape (inputs stop : ℕ) : ℕ → Type where
  | nil : SpliceTape inputs stop stop
  | cons {start : ℕ} (node : BooleanNode (inputs+start))
      (tail : SpliceTape inputs stop (start+1)) : SpliceTape inputs stop start

private def spliceCollect {inputs : ℕ} :
    {n stop : ℕ} → BooleanDAG inputs n → SpliceTape inputs stop n →
      SpliceTape inputs stop 0
  | _, _, .nil, suffix => suffix
  | _, _, .snoc h node, suffix => spliceCollect h (.cons node suffix)

private def spliceFold {M K inputs : ℕ} (r : Fin inputs → Fin (M+K)) :
    {stop start : ℕ} → SpliceTape inputs stop start →
      BooleanDAG M (K+start) → BooleanDAG M (K+stop)
  | _, _, .nil, g => g
  | _, _, .cons node tail, g =>
      spliceFold r tail (g.snoc (booleanNodeRename (booleanSpliceSource r) node))

private theorem spliceFold_collect {M K inputs n : ℕ} (g : BooleanDAG M K)
    (r : Fin inputs → Fin (M+K)) (h : BooleanDAG inputs n) :
    ∀ {stop : ℕ} (suffix : SpliceTape inputs stop n),
      spliceFold r (spliceCollect h suffix) g =
        spliceFold r suffix (booleanDAGSplice g r h) := by
  induction h with
  | nil =>
      intro stop suffix
      rfl
  | @snoc n h node ih =>
      intro stop suffix
      simpa only [spliceCollect, spliceFold, booleanDAGSplice] using
        ih (.cons node suffix)

private def spliceGraphImpl {M K inputs n : ℕ} (g : BooleanDAG M K)
    (r : Fin inputs → Fin (M+K)) (h : BooleanDAG inputs n) : BooleanDAG M (K+n) :=
  spliceFold r (spliceCollect h (SpliceTape.nil : SpliceTape inputs n n)) g

private theorem spliceGraphImpl_eq {M K inputs n : ℕ} (g : BooleanDAG M K)
    (r : Fin inputs → Fin (M+K)) (h : BooleanDAG inputs n) :
    spliceGraphImpl g r h = booleanDAGSplice g r h := by
  simpa only [spliceGraphImpl, spliceFold] using
    spliceFold_collect g r h (SpliceTape.nil : SpliceTape inputs n n)

private def spliceImpl (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) : GrandDAGBlock m (ι ⊕ τ) where
  nodes := g.nodes+h.nodes
  graph := spliceGraphImpl g.graph (g.out ∘ args) h.graph
  out := Sum.elim (fun i => Fin.castLE (by omega) (g.out i))
    (fun j => booleanSpliceSource (g.out ∘ args) (h.out j))

/-- The compiler alternative preserves the entire block, including every
predecessor and output address, without a runtime correctness certificate. -/
theorem splice_compiler_eq (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) : g.splice h args = spliceImpl g h args := by
  dsimp only [splice, spliceImpl]
  rw [spliceGraphImpl_eq]

/- This replacement affects subsequently compiled callers. Already compiled
consumer code must be rebuilt; importing this theorem does not rewrite Frozen
IR or establish an asymptotic host-time or measured runtime bound. -/
@[csimp] private theorem splice_function_eq : @splice = @spliceImpl := by
  funext m k ι τ g h args
  exact splice_compiler_eq g h args

@[simp] theorem nodes_splice (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) : (g.splice h args).nodes = g.nodes+h.nodes := rfl

@[simp] theorem value_splice_left (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) (x : Reg m) (i : ι) :
    (g.splice h args).value x (.inl i) = g.value x i :=
  boolean_dag_splice_prefix g.graph _ h.graph x (g.out i)

@[simp] theorem value_splice_right (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) (x : Reg m) (j : τ) :
    (g.splice h args).value x (.inr j) = h.value (g.value x ∘ args) j :=
  boolean_dag_splice_value g.graph _ h.graph x (h.out j)

/-- One AND-of-XNOR update, retaining all original selected wires. -/
def equalStep (g : GrandDAGBlock m (ι ⊕ Unit)) (p : ι × ι) :
    GrandDAGBlock m (ι ⊕ Unit) :=
  let a := g.push (.xor (.inl p.1) (.inl p.2))
  let b := a.push (.neg (.inr ()))
  let c := b.push (.conj (.inl (.inl (.inr ()))) (.inr ()))
  c.select (Sum.elim (fun i => .inl (.inl (.inl (.inl i)))) (fun _ => .inr ()))

@[simp] theorem value_equalStep_left (g : GrandDAGBlock m (ι ⊕ Unit))
    (p : ι × ι) (x : Reg m) (i : ι) :
    (g.equalStep p).value x (.inl i) = g.value x (.inl i) := by
  simp [equalStep]

@[simp] theorem value_equalStep_right (g : GrandDAGBlock m (ι ⊕ Unit))
    (p : ι × ι) (x : Reg m) :
    (g.equalStep p).value x (.inr ()) =
      (g.value x (.inr ()) && !(g.value x (.inl p.1) ^^ g.value x (.inl p.2))) := by
  simp [equalStep, Op.value]

@[simp] theorem nodes_equalStep (g : GrandDAGBlock m (ι ⊕ Unit)) (p : ι × ι) :
    (g.equalStep p).nodes = g.nodes+3 := by simp [equalStep]

def equalLoop (g : GrandDAGBlock m (ι ⊕ Unit)) : List (ι × ι) →
    GrandDAGBlock m (ι ⊕ Unit)
  | [] => g
  | p :: ps => equalLoop (g.equalStep p) ps

@[simp] theorem value_equalLoop_left (g : GrandDAGBlock m (ι ⊕ Unit))
    (ps : List (ι × ι)) (x : Reg m) (i : ι) :
    (g.equalLoop ps).value x (.inl i) = g.value x (.inl i) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih => simpa [equalLoop] using ih (g.equalStep p)

theorem value_equalLoop_right (g : GrandDAGBlock m (ι ⊕ Unit))
    (ps : List (ι × ι)) (x : Reg m) :
    (g.equalLoop ps).value x (.inr ()) = (g.value x (.inr ()) &&
      ps.all (fun p => !(g.value x (.inl p.1) ^^ g.value x (.inl p.2)))) := by
  induction ps generalizing g with
  | nil => simp [equalLoop]
  | cons p ps ih => simp [equalLoop, ih, Bool.and_assoc]

@[simp] theorem nodes_equalLoop (g : GrandDAGBlock m (ι ⊕ Unit)) (ps : List (ι × ι)) :
    (g.equalLoop ps).nodes = g.nodes+3*ps.length := by
  induction ps generalizing g with
  | nil => simp [equalLoop]
  | cons p ps ih => simp [equalLoop, ih]; omega

def equal (g : GrandDAGBlock m ι) (ps : List (ι × ι)) : GrandDAGBlock m (ι ⊕ Unit) :=
  (g.push (.constant true)).equalLoop ps

@[simp] theorem value_equal_left (g : GrandDAGBlock m ι) (ps : List (ι × ι))
    (x : Reg m) (i : ι) : (g.equal ps).value x (.inl i) = g.value x i := by
  simp [equal]

@[simp] theorem value_equal_right (g : GrandDAGBlock m ι) (ps : List (ι × ι))
    (x : Reg m) : (g.equal ps).value x (.inr ()) =
      ps.all (fun p => !(g.value x p.1 ^^ g.value x p.2)) := by
  simp [equal, value_equalLoop_right, Op.value]

@[simp] theorem nodes_equal (g : GrandDAGBlock m ι) (ps : List (ι × ι)) :
    (g.equal ps).nodes = g.nodes+1+3*ps.length := by simp [equal]

/-- Three actual nodes for OR; only the chosen output selector changes. -/
def orAt [DecidableEq ι] (g : GrandDAGBlock m ι) (target hit : ι) : GrandDAGBlock m ι :=
  let a := g.push (.xor target hit)
  let b := a.push (.conj (.inl target) (.inl hit))
  let c := b.push (.xor (.inl (.inr ())) (.inr ()))
  c.select (fun i => if i = target then .inr () else .inl (.inl (.inl i)))

@[simp] theorem nodes_orAt [DecidableEq ι] (g : GrandDAGBlock m ι) (t h : ι) :
    (g.orAt t h).nodes = g.nodes+3 := by simp [orAt]

theorem value_orAt [DecidableEq ι] (g : GrandDAGBlock m ι) (t h : ι)
    (x : Reg m) (i : ι) : (g.orAt t h).value x i =
      if i=t then g.value x t || g.value x h else g.value x i := by
  by_cases hi : i=t
  · subst i
    simp only [orAt, value_select, Function.comp_apply, ite_true,
      value_push_right, value_push_left, Op.value]
    cases g.value x t <;> cases g.value x h <;> rfl
  · simp [orAt, hi]
end GrandDAGBlock
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
