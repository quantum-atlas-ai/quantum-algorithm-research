import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGFiniteTable
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-! Regression tests for the finite-table representation `TableBlock` of
`GrandDAGBlock` and its structural correspondence `Matches`. -/
namespace Tests.CouplingCPFiniteTable
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.GrandDAGBlock General.GrandDAGCounts

-- Full structural and semantic consequences of `Matches`.
example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι) (h : Matches e t g) :
    t.nodes = g.nodes ∧
    (⟨t.nodes, t.graph⟩ : Σ n, BooleanDAG m n) = ⟨g.nodes, g.graph⟩ ∧
    (∀ i : ι, (t.lookup (e.toFin i)).val = (g.out i).val) ∧
    t.table.map Fin.val = List.ofFn (fun j : Fin o => (g.out (e.ofFin j)).val) ∧
    (∀ (x : Reg m) (i : ι), t.value x (e.toFin i) = g.value x i) ∧
    (∀ (x : Reg m) (j : Fin o), t.value x j = g.value x (e.ofFin j)) :=
  ⟨h.nodes_eq, h.sigma_graph_eq, h.lookup_val, h.table_val, h.value_toFin, h.value_ofFin⟩

-- Constructor preservation theorems with full literal types.
example {m o : ℕ} {ι : Type} (e : WireEnum ι o) (g : GrandDAGBlock m ι) :
    Matches e (TableBlock.ofBlock e g) g :=
  matches_ofBlock e g

example (m : ℕ) :
    Matches (WireEnum.fin m) (TableBlock.input m) (GrandDAGBlock.input m) :=
  matches_input m

example {m o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m o₁) (g : GrandDAGBlock m ι) (f : τ → ι)
    (h : Matches e₁ t g) :
    Matches e₂ (t.select (fun j => e₁.toFin (f (e₂.ofFin j)))) (g.select f) :=
  matches_select e₁ e₂ t g f h

example {m o : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (op : GrandDAGBlock.Op ι) (ht : Matches e t g) :
    Matches (e.sum WireEnum.unit) (t.push (TableBlock.mapOp e.toFin op)) (g.push op) :=
  matches_push e t g op ht

example {m k o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m o₁) (g : GrandDAGBlock m ι)
    (u : TableBlock k o₂) (h : GrandDAGBlock k τ)
    (args : Fin k → ι)
    (ht : Matches e₁ t g) (hu : Matches e₂ u h) :
    Matches (e₁.sum e₂) (t.splice u (fun i => e₁.toFin (args i))) (g.splice h args) :=
  matches_splice e₁ e₂ t g u h args ht hu

example {m o₁ o₂ : ℕ} {ι τ : Type}
    (e₁ : WireEnum ι o₁) (e₂ : WireEnum τ o₂)
    (t : TableBlock m (o₁ + o₂)) (g : GrandDAGBlock m (ι ⊕ τ))
    (dst : ι → Option τ) (h : Matches (e₁.sum e₂) t g) :
    Matches e₁ (t.store (fun j₁ => (dst (e₁.ofFin j₁)).map e₂.toFin))
      (GrandDAGCounts.store g dst) :=
  matches_store e₁ e₂ t g dst h

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (c : ι) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin w))
      (t.mux (e.toFin ∘ a) (e.toFin ∘ b) (e.toFin c))
      (GrandDAGCounts.mux g a b c) :=
  matches_mux e t g a b c ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum WireEnum.unit)
      (t.ge (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.ge g a b) :=
  matches_ge e t g a b ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin w))
      (t.clip (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.clip g a b) :=
  matches_clip e t g a b ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum WireEnum.unit)
      (t.nonzero (e.toFin ∘ a))
      (GrandDAGCounts.nonzero g a) :=
  matches_nonzero e t g a ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin (2 * w)))
      (t.mul (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.mul g a b) :=
  matches_mul e t g a b ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (a b : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin w))
      (t.divide (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.divide g a b) :=
  matches_divide e t g a b ht

example {m o w : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (k : ℕ) (hw : 0 < w) (a b : Fin w → ι) (ht : Matches e t g) :
    Matches (e.sum (WireEnum.fin (k + 1)))
      (t.count k hw (e.toFin ∘ a) (e.toFin ∘ b))
      (GrandDAGCounts.count g k hw a b) :=
  matches_count e t g k hw a b ht

example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι) (s : GrandDAGCounts.Step ι)
    (ht : Matches e t g) :
    Matches e (t.step e s) (s.emit g) :=
  matches_step e t g s ht

example {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (ss : List (GrandDAGCounts.Step ι)) (ht : Matches e t g) :
    Matches e (t.run e ss) (GrandDAGCounts.run g ss) :=
  matches_run e t g ss ht

example {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    grandBooleanCode t.graph t.lookup (TableBlock.castEmbedding h.nodes_eq emb) =
      grandBooleanCode g.graph g.out emb :=
  tableBlock_grandBooleanCode_eq t g h emb

-- Quantitative table length, wire-address bounds, lowered-code bounds, and node-count recurrences.
example {m o : ℕ} (t : TableBlock m o) :
    (t.table.map Fin.val).length = o :=
  table_map_val_length t

example {m o : ℕ} (t : TableBlock m o) (j : Fin o) :
    (t.lookup j).val < m + t.nodes :=
  lookup_val_lt t j

example {m o : ℕ} (t : TableBlock m o) {w : ℕ} (hw : w ∈ t.table.map Fin.val) :
    w < m + t.nodes :=
  mem_table_val_lt t hw

example {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) (i : ι) :
    (t.lookup (e.toFin i)).val < m + g.nodes :=
  h.lookup_val_lt i

example {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) {w : ℕ} (hw : w ∈ t.table.map Fin.val) :
    w < m + g.nodes :=
  h.mem_table_val_lt hw

example {m o L : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : Matches e t g) (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.code (TableBlock.castEmbedding h.nodes_eq emb)).length =
      (grandBooleanCode g.graph (fun j : Fin o => g.out (e.ofFin j)) emb).length :=
  h.code_length_eq emb

example {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.code (TableBlock.castEmbedding h.nodes_eq emb)).length =
      (grandBooleanCode g.graph g.out emb).length :=
  code_length_eq t g h emb

example {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.code emb).length ≤ 30 * t.nodes + o :=
  code_length_le t emb

example (m : ℕ) : (TableBlock.input m).nodes = 0 :=
  input_nodes m

example {m o₁ o₂ : ℕ} (t : TableBlock m o₁) (sel : Fin o₂ → Fin o₁) :
    (t.select sel).nodes = t.nodes :=
  select_nodes t sel

example {m o₁ o₂ : ℕ} (t : TableBlock m (o₁ + o₂)) (dst : Fin o₁ → Option (Fin o₂)) :
    (t.store dst).nodes = t.nodes :=
  store_nodes t dst

example {m o : ℕ} (t : TableBlock m o) (op : GrandDAGBlock.Op (Fin o)) :
    (t.push op).nodes = t.nodes + 1 :=
  push_nodes t op

example {m k o₁ o₂ : ℕ} (t : TableBlock m o₁) (u : TableBlock k o₂) (args : Fin k → Fin o₁) :
    (t.splice u args).nodes = t.nodes + u.nodes :=
  splice_nodes t u args

example {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) (c : Fin o) :
    (t.mux a b c).nodes = t.nodes + 3 * w :=
  mux_nodes t a b c

example {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    (t.ge a b).nodes = t.nodes + (7 * w + 1 + 3 * w + 1) :=
  ge_nodes t a b

example {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    (t.clip a b).nodes = t.nodes + (13 * w + 2) :=
  clip_nodes t a b

example {m o w : ℕ} (t : TableBlock m o) (a : Fin w → Fin o) :
    (t.nonzero a).nodes = t.nodes + (10 * w + 4) :=
  nonzero_nodes t a

example {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    (t.mul a b).nodes = t.nodes + (booleanWordMulProgram w).nodes :=
  mul_nodes t a b

example {m o w : ℕ} (t : TableBlock m o) (a b : Fin w → Fin o) :
    (t.divide a b).nodes = t.nodes + ((booleanWordDivProgram w).nodes + w) :=
  divide_nodes t a b

example {m o w : ℕ} (t : TableBlock m o) (k : ℕ) (hw : 0 < w) (a b : Fin w → Fin o) :
    (t.count k hw a b).nodes =
      t.nodes + (13 * w + 3 + (booleanWordDivProgram (k + w)).nodes + (k + w)) :=
  count_nodes t k hw a b

example {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o) (s : GrandDAGCounts.Step ι) :
    (t.step e s).nodes = t.nodes + s.nodeCost :=
  step_nodes e t s

example {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o)
    (ss : List (GrandDAGCounts.Step ι)) :
    (t.run e ss).nodes = t.nodes + (ss.map GrandDAGCounts.Step.nodeCost).sum :=
  run_nodes e t ss

-- Concrete small-DAG table evaluations.
def tInput : TableBlock 2 2 := TableBlock.input 2

def tPush : TableBlock 2 3 := tInput.push (.xor 0 1)

def tSelect : TableBlock 2 2 :=
  tPush.select (fun i => if i.val = 0 then 2 else 0)

example : tInput.nodes = 0 := rfl
example : tInput.table.map Fin.val = [0, 1] := rfl
example : tPush.nodes = 1 := rfl
example : tPush.graph = (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 2 0).snoc (.xor 0 1) := rfl
example : tPush.table.map Fin.val = [0, 1, 2] := rfl
example : tSelect.nodes = 1 := rfl
example : tSelect.table.map Fin.val = [2, 0] := rfl

def baseBlock : GrandDAGBlock 2 (Fin 3) where
  nodes := 2
  graph := ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 2 0).snoc (.constant false)).snoc (.xor 0 1)
  out := fun i => if i.val = 0 then 0 else if i.val = 1 then 2 else 3

def gadgetBlock : GrandDAGBlock 2 (Fin 4) where
  nodes := 2
  graph := ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 2 0).snoc (.neg 0)).snoc (.conj 1 2)
  out := fun i => if i.val = 0 then 0 else if i.val = 2 then 3 else 2

def arguments (i : Fin 2) : Fin 3 := if i.val = 0 then 0 else 2

def baseTable : TableBlock 2 3 := TableBlock.ofBlock (WireEnum.fin 3) baseBlock
def gadgetTable : TableBlock 2 4 := TableBlock.ofBlock (WireEnum.fin 4) gadgetBlock
def splicedTable : TableBlock 2 (3 + 4) := baseTable.splice gadgetTable arguments
def storedTable : TableBlock 2 3 :=
  splicedTable.store (fun i : Fin 3 => if i.val = 1 then some (2 : Fin 4) else none)

example : splicedTable.nodes = 4 := rfl
example : splicedTable.graph = (baseBlock.splice gadgetBlock arguments).graph := rfl
example : splicedTable.table.map Fin.val = [0, 2, 3, 0, 4, 5, 4] := rfl
example : (splicedTable.lookup 5).val = 5 := rfl
example (x : Reg 2) : splicedTable.value x 5 = ((x 0 ^^ x 1) && !(x 0)) := rfl
example : storedTable.nodes = 4 := rfl
example : storedTable.table.map Fin.val = [0, 5, 3] := rfl

def sampleSteps : List (GrandDAGCounts.Step (Fin 3)) :=
  [ .conj 0 1 (fun i => if i.val = 2 then some () else none),
    .call gadgetBlock arguments (fun i => if i.val = 1 then some 2 else none) ]

def runTable : TableBlock 3 3 :=
  (TableBlock.input 3).run (WireEnum.fin 3) sampleSteps

def runBlock : GrandDAGBlock 3 (Fin 3) :=
  GrandDAGCounts.run (GrandDAGBlock.input 3) sampleSteps

example : runTable.nodes = 3 := rfl
example : runTable.nodes = runBlock.nodes := rfl
example : runTable.graph = runBlock.graph := rfl
example : runTable.table.map Fin.val = [0, 5, 3] := rfl
example : (runTable.table.map Fin.val).length = 3 := rfl
example : (sampleSteps.map GrandDAGCounts.Step.nodeCost) = [1, 2] := rfl
example : (sampleSteps.map GrandDAGCounts.Step.nodeCost).sum = 3 := rfl
example : (runTable.lookup 1).val < 3 + runTable.nodes := runTable.lookup_val_lt 1
example : (runTable.code (Function.Embedding.refl (Fin 9))).length ≤ 93 :=
  runTable.code_length_le (Function.Embedding.refl (Fin 9))
example (x : Reg 3) : runTable.value x 1 = ((x 0 && x 1) && !(x 0)) := rfl
example {L : ℕ} (emb : Fin (3 + 3 + 3) ↪ Fin L) :
    grandBooleanCode runTable.graph runTable.lookup emb =
      grandBooleanCode runBlock.graph runBlock.out emb := rfl

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_input' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_input

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_select' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_select

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_push' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_push

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_splice' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_splice

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_store' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_store

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_mux' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_mux

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_ge' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_ge

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_clip' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_clip

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_nonzero' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_nonzero

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_mul' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_mul

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_divide' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_divide

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_count' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_count

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_step' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_step

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.matches_run' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms matches_run

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.tableBlock_grandBooleanCode_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms tableBlock_grandBooleanCode_eq

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.table_map_val_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms table_map_val_length

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.lookup_val_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms lookup_val_lt

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.mem_table_val_lt' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_table_val_lt

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.Matches.lookup_val_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Matches.lookup_val_lt

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.Matches.mem_table_val_lt' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Matches.mem_table_val_lt

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.Matches.code_length_eq' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Matches.code_length_eq

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.code_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms code_length_le

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.clip_nodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms clip_nodes

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.nonzero_nodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonzero_nodes

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.count_nodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms count_nodes

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.step_nodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_nodes

/--
info: 'QuantumAlgorithmResearch.CouplingCPCharacterization.General.TableBlock.run_nodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms run_nodes

end Tests.CouplingCPFiniteTable
