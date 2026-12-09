import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGFiniteTable
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanFiniteData
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Combinators and Finite-Data Bridge for `TableBlock`

Extends `GrandDAGFiniteTable` with:
- `WireEnum.bool` and `WireEnum.equiv` for enumerating composite wire types,
- finite-table equality and bitwise-OR combinators (`equalStep`, `equalLoop`,
  `equal`, `orAt`) with `General.Matches` proofs,
- `TableStep` and `TableBlock.tableStep` / `TableBlock.tableRun`, which splice
  sub-`TableBlock`s directly without `TableBlock.ofBlock`,
- `TableBlock.outs` and `TableBlock.toData`, connecting `TableBlock` directly to
  `GrandBooleanFiniteData.Data` via `GrandBooleanFiniteData.fromValues`.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

theorem Matches.cast_nodes {m o N : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι}
    (h : General.Matches e t g) (hn : g.nodes = N) :
    General.Matches e t
      ⟨N, hn ▸ g.graph, fun i => Fin.cast (congrArg (m + ·) hn) (g.out i)⟩ := by
  subst hn
  exact h

namespace WireEnum

/-- Canonical enumeration of `Bool` into `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def bool : WireEnum Bool 2 where
  toFin := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ofFin := fun j => decide (j.val ≠ 0)
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun j => by
    by_cases hj : j.val = 0
    · apply Fin.ext
      simp [hj]
    · apply Fin.ext
      have := j.isLt
      simp [hj]
      omega

@[simp] theorem bool_toFin_false : bool.toFin false = ⟨0, by decide⟩ := rfl
@[simp] theorem bool_toFin_true : bool.toFin true = ⟨1, by decide⟩ := rfl

/-- Transport a `WireEnum τ o` along an equivalence `ι ≃ τ`. -/
def equiv {ι τ : Type} {o : ℕ} (eqv : ι ≃ τ) (e : WireEnum τ o) : WireEnum ι o where
  toFin := fun i => e.toFin (eqv i)
  ofFin := fun j => eqv.symm (e.ofFin j)
  left_inv := fun i => by simp
  right_inv := fun j => by simp

@[simp] theorem equiv_toFin {ι τ : Type} {o : ℕ} (eqv : ι ≃ τ) (e : WireEnum τ o) (i : ι) :
    (equiv eqv e).toFin i = e.toFin (eqv i) := rfl

@[simp] theorem equiv_ofFin {ι τ : Type} {o : ℕ} (eqv : ι ≃ τ) (e : WireEnum τ o) (j : Fin o) :
    (equiv eqv e).ofFin j = eqv.symm (e.ofFin j) := rfl

end WireEnum

/-- Register-program step whose `.call` constructor carries an explicit
`TableBlock t w` directly rather than a `GrandDAGBlock`. -/
inductive TableStep (ι : Type) where
  | call {t w : ℕ} (u : TableBlock t w) (args : Fin t → ι) (dst : ι → Option (Fin w))
  | mux {w : ℕ} (a b : Fin w → ι) (c : ι) (dst : ι → Option (Fin w))
  | clip {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin w))
  | nonzero {w : ℕ} (a : Fin w → ι) (dst : ι → Option Unit)
  | conj (a b : ι) (dst : ι → Option Unit)
  | mul {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin (2 * w)))

/-- Structural correspondence between a `TableStep ι` and a `GrandDAGCounts.Step ι`. -/
inductive TableStep.Matches {ι : Type} :
    TableStep ι → GrandDAGCounts.Step ι → Prop where
  | call {t w : ℕ} (u : TableBlock t w) (h : GrandDAGBlock t (Fin w))
      (args : Fin t → ι) (dst : ι → Option (Fin w))
      (hu : General.Matches (WireEnum.fin w) u h) :
      TableStep.Matches (.call u args dst) (.call h args dst)
  | mux {w : ℕ} (a b : Fin w → ι) (c : ι) (dst : ι → Option (Fin w)) :
      TableStep.Matches (.mux a b c dst) (.mux a b c dst)
  | clip {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin w)) :
      TableStep.Matches (.clip a b dst) (.clip a b dst)
  | nonzero {w : ℕ} (a : Fin w → ι) (dst : ι → Option Unit) :
      TableStep.Matches (.nonzero a dst) (.nonzero a dst)
  | conj (a b : ι) (dst : ι → Option Unit) :
      TableStep.Matches (.conj a b dst) (.conj a b dst)
  | mul {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin (2 * w))) :
      TableStep.Matches (.mul a b dst) (.mul a b dst)

/-- Node cost added by a single `TableStep`. -/
def TableStep.nodeCost {ι : Type} : TableStep ι → ℕ
  | .call u _ _ => u.nodes
  | .mux (w := w) _ _ _ _ => 3 * w
  | .clip (w := w) _ _ _ => 13 * w + 2
  | .nonzero (w := w) _ _ => 10 * w + 4
  | .conj _ _ _ => 1
  | .mul (w := w) _ _ _ => (booleanWordMulProgram w).nodes

theorem TableStep.Matches.nodeCost_eq {ι : Type}
    {ts : TableStep ι} {s : GrandDAGCounts.Step ι}
    (hs : TableStep.Matches ts s) :
    ts.nodeCost = s.nodeCost := by
  cases hs with
  | call u h args dst hu => exact hu.nodes_eq
  | _ => rfl

theorem TableStep.Matches.sum_nodeCost_eq {ι : Type}
    {tss : List (TableStep ι)} {ss : List (GrandDAGCounts.Step ι)}
    (hss : List.Forall₂ TableStep.Matches tss ss) :
    (tss.map TableStep.nodeCost).sum = (ss.map GrandDAGCounts.Step.nodeCost).sum := by
  induction hss with
  | nil => rfl
  | cons hs _ ih =>
      simp only [List.map_cons, List.sum_cons, hs.nodeCost_eq, ih]

namespace TableBlock

/-- Finite-table `equalStep`: one AND-of-XNOR update on the accumulator wire `o`. -/
def equalStep {m o : ℕ} (t : TableBlock m (o + 1)) (p : Fin o × Fin o) :
    TableBlock m (o + 1) :=
  let a := t.push (.xor (Fin.castAdd 1 p.1) (Fin.castAdd 1 p.2))
  let b := a.push (.neg (Fin.natAdd (o + 1) 0))
  let c := b.push (.conj (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd o 0)))
    (Fin.natAdd ((o + 1) + 1) 0))
  c.select (splitFin
    (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))))
    (fun _ => Fin.natAdd (((o + 1) + 1) + 1) 0))

@[simp] theorem equalStep_nodes {m o : ℕ} (t : TableBlock m (o + 1))
    (p : Fin o × Fin o) :
    (t.equalStep p).nodes = t.nodes + 3 := by
  simp [equalStep]

theorem matches_equalStep {m o : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m (o + 1)) (g : GrandDAGBlock m (ι ⊕ Unit))
    (p : ι × ι) (ht : General.Matches (e.sum WireEnum.unit) t g) :
    General.Matches (e.sum WireEnum.unit)
      (t.equalStep (e.toFin p.1, e.toFin p.2))
      (g.equalStep p) := by
  have ha := matches_push (e.sum WireEnum.unit) t g (.xor (.inl p.1) (.inl p.2)) ht
  have hb := matches_push ((e.sum WireEnum.unit).sum WireEnum.unit) _ _ (.neg (.inr ())) ha
  have hc := matches_push (((e.sum WireEnum.unit).sum WireEnum.unit).sum WireEnum.unit) _ _
    (.conj (.inl (.inl (.inr ()))) (.inr ())) hb
  apply matches_select_of
    ((((e.sum WireEnum.unit).sum WireEnum.unit).sum WireEnum.unit).sum WireEnum.unit)
    (e.sum WireEnum.unit) _ _
    (splitFin
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))))
      (fun _ => Fin.natAdd (((o + 1) + 1) + 1) 0))
    (Sum.elim (fun i => .inl (.inl (.inl (.inl i)))) (fun _ => .inr ())) hc
  intro x
  cases x with
  | inl i => simp
  | inr u => cases u; simp

/-- Finite-table `equalLoop`: iterate `equalStep` over a list of wire pairs. -/
def equalLoop {m o : ℕ} (t : TableBlock m (o + 1)) :
    List (Fin o × Fin o) → TableBlock m (o + 1)
  | [] => t
  | p :: ps => equalLoop (t.equalStep p) ps

@[simp] theorem equalLoop_nodes {m o : ℕ} (t : TableBlock m (o + 1))
    (ps : List (Fin o × Fin o)) :
    (t.equalLoop ps).nodes = t.nodes + 3 * ps.length := by
  induction ps generalizing t with
  | nil => simp [equalLoop]
  | cons p ps ih =>
      simp only [equalLoop, ih, equalStep_nodes, List.length_cons]
      omega

theorem matches_equalLoop {m o : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m (o + 1)) (g : GrandDAGBlock m (ι ⊕ Unit))
    (ps : List (ι × ι)) (ht : General.Matches (e.sum WireEnum.unit) t g) :
    General.Matches (e.sum WireEnum.unit)
      (t.equalLoop (ps.map (fun p => (e.toFin p.1, e.toFin p.2))))
      (g.equalLoop ps) := by
  induction ps generalizing t g with
  | nil => exact ht
  | cons p ps ih =>
      exact ih (t.equalStep (e.toFin p.1, e.toFin p.2)) (g.equalStep p)
        (matches_equalStep e t g p ht)

/-- Finite-table `equal`: push `.constant true` and run `equalLoop`. -/
def equal {m o : ℕ} (t : TableBlock m o) (ps : List (Fin o × Fin o)) :
    TableBlock m (o + 1) :=
  (t.push (.constant true)).equalLoop ps

@[simp] theorem equal_nodes {m o : ℕ} (t : TableBlock m o)
    (ps : List (Fin o × Fin o)) :
    (t.equal ps).nodes = t.nodes + 1 + 3 * ps.length := by
  simp [equal]

theorem matches_equal {m o : ℕ} {ι : Type}
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (ps : List (ι × ι)) (ht : General.Matches e t g) :
    General.Matches (e.sum WireEnum.unit)
      (t.equal (ps.map (fun p => (e.toFin p.1, e.toFin p.2))))
      (g.equal ps) :=
  matches_equalLoop e (t.push (.constant true)) (g.push (.constant true)) ps
    (matches_push e t g (.constant true) ht)

/-- Finite-table `orAt`: replace wire `target` with `target || hit` using three Boolean nodes. -/
def orAt {m o : ℕ} (t : TableBlock m o) (target hit : Fin o) : TableBlock m o :=
  let a := t.push (.xor target hit)
  let b := a.push (.conj (Fin.castAdd 1 target) (Fin.castAdd 1 hit))
  let c := b.push (.xor (Fin.castAdd 1 (Fin.natAdd o 0)) (Fin.natAdd (o + 1) 0))
  c.select (fun i =>
    if i = target then Fin.natAdd ((o + 1) + 1) 0
    else Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))

@[simp] theorem orAt_nodes {m o : ℕ} (t : TableBlock m o) (target hit : Fin o) :
    (t.orAt target hit).nodes = t.nodes + 3 := by
  simp [orAt]

theorem matches_orAt {m o : ℕ} {ι : Type} [DecidableEq ι]
    (e : WireEnum ι o) (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (target hit : ι) (ht : General.Matches e t g) :
    General.Matches e (t.orAt (e.toFin target) (e.toFin hit)) (g.orAt target hit) := by
  have ha := matches_push e t g (.xor target hit) ht
  have hb := matches_push (e.sum WireEnum.unit) _ _ (.conj (.inl target) (.inl hit)) ha
  have hc := matches_push ((e.sum WireEnum.unit).sum WireEnum.unit) _ _
    (.xor (.inl (.inr ())) (.inr ())) hb
  apply matches_select_of (((e.sum WireEnum.unit).sum WireEnum.unit).sum WireEnum.unit)
    e _ _
    (fun i =>
      if i = e.toFin target then Fin.natAdd ((o + 1) + 1) 0
      else Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
    (fun i => if i = target then .inr () else .inl (.inl (.inl i))) hc
  intro i
  by_cases hi : i = target
  · subst hi
    simp
  · have hne : e.toFin i ≠ e.toFin target := by
      intro h
      exact hi (by simpa using congrArg e.ofFin h)
    simp [hi, hne]

/-- Execute one `TableStep` on a `TableBlock` without `TableBlock.ofBlock`. -/
def tableStep {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o)
    (s : TableStep ι) : TableBlock m o :=
  match s with
  | .call (w := w) u args dst =>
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

@[simp] theorem tableStep_nodes {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (s : TableStep ι) :
    (t.tableStep e s).nodes = t.nodes + s.nodeCost := by
  cases s <;> simp [tableStep, TableStep.nodeCost]

theorem matches_tableStep {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (ts : TableStep ι) (s : GrandDAGCounts.Step ι)
    (ht : General.Matches e t g) (hs : TableStep.Matches ts s) :
    General.Matches e (t.tableStep e ts) (s.emit g) := by
  cases hs with
  | call u h args dst hu =>
      exact matches_store e (WireEnum.fin _) _ _ dst
        (matches_splice e (WireEnum.fin _) t g u h args ht hu)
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

/-- Execute a list of `TableStep`s on a `TableBlock`. -/
def tableRun {m o : ℕ} {ι : Type} (e : WireEnum ι o) (t : TableBlock m o) :
    List (TableStep ι) → TableBlock m o
  | [] => t
  | s :: ss => tableRun e (t.tableStep e s) ss

@[simp] theorem tableRun_nodes {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (ss : List (TableStep ι)) :
    (t.tableRun e ss).nodes = t.nodes + (ss.map TableStep.nodeCost).sum := by
  induction ss generalizing t with
  | nil => simp [tableRun]
  | cons s ss ih =>
      simp only [tableRun, ih, tableStep_nodes, List.map_cons, List.sum_cons]
      omega

theorem matches_tableRun {m o : ℕ} {ι : Type} (e : WireEnum ι o)
    (t : TableBlock m o) (g : GrandDAGBlock m ι)
    (tss : List (TableStep ι)) (ss : List (GrandDAGCounts.Step ι))
    (ht : General.Matches e t g)
    (hss : List.Forall₂ TableStep.Matches tss ss) :
    General.Matches e (t.tableRun e tss) (GrandDAGCounts.run g ss) := by
  induction hss generalizing t g with
  | nil => exact ht
  | @cons ts s _ _ hs _ ih =>
      exact ih (t.tableStep e ts) (s.emit g) (matches_tableStep e t g ts s ht hs)

/-- Untyped output wire-address list of a `TableBlock`. -/
def outs {m o : ℕ} (t : TableBlock m o) : List ℕ :=
  t.table.map Fin.val

@[simp] theorem outs_length {m o : ℕ} (t : TableBlock m o) :
    t.outs.length = o :=
  t.table_map_val_length

theorem outs_lt {m o : ℕ} (t : TableBlock m o) :
    ∀ a ∈ t.outs, a < m + t.nodes :=
  fun _ ha => t.mem_table_val_lt ha

theorem outs_eq_of_matches {m o : ℕ} {ι : Type} {e : WireEnum ι o}
    {t : TableBlock m o} {g : GrandDAGBlock m ι} (h : General.Matches e t g) :
    t.outs = List.ofFn (fun j : Fin o => (g.out (e.ofFin j)).val) :=
  h.table_val

theorem outs_eq_of_matches_fin {m o : ℕ}
    {t : TableBlock m o} {g : GrandDAGBlock m (Fin o)}
    (h : General.Matches (WireEnum.fin o) t g) :
    t.outs = List.ofFn (fun j : Fin o => (g.out j).val) :=
  h.table_val

theorem outs_length_le_code_length {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    o ≤ (t.code emb).length := by
  have h := grandBooleanCode_exact_length t.graph t.lookup emb
  change (t.code emb).length = _ at h
  omega

/-- Convert a `TableBlock` directly into a `GrandBooleanFiniteData.Data` payload
using `GrandBooleanFiniteData.fromValues` on `t.outs`. -/
def toData {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    GrandBooleanFiniteData.Data m t.nodes o L :=
  GrandBooleanFiniteData.fromValues t.graph t.outs t.outs_length t.outs_lt emb

@[simp] theorem toData_outputs_length {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).outputs.length = o :=
  (t.toData emb).outputs_length

@[simp] theorem toData_physical_length {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).physical.length = m + t.nodes + o :=
  (t.toData emb).physical_length

theorem toData_out_val_lt {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) (j : Fin o) :
    ((t.toData emb).out j).val < m + t.nodes :=
  ((t.toData emb).out j).isLt

theorem toData_out {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).out = t.lookup := by
  funext i
  apply Fin.ext
  simp [toData, outs, lookup, GrandBooleanFiniteData.out_fromValues]

theorem toData_embedding {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).embedding = emb :=
  GrandBooleanFiniteData.embedding_fromValues t.graph t.outs t.outs_length t.outs_lt emb

theorem toData_native {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).native = grandBooleanNative t.graph t.lookup emb := by
  change grandBooleanNative t.graph (t.toData emb).out (t.toData emb).embedding = _
  rw [toData_out, toData_embedding]

theorem toData_code {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).code = grandBooleanCode t.graph t.lookup emb := by
  change grandBooleanCode t.graph (t.toData emb).out (t.toData emb).embedding = _
  rw [toData_out, toData_embedding]

theorem toData_resources {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    finiteWordLegal L (t.toData emb).code = true ∧
      QueryCount (finiteCodeCircuit L (t.toData emb).code) = 0 ∧
      GateCount (finiteCodeCircuit L (t.toData emb).code) = (t.toData emb).code.length ∧
      (t.toData emb).code.length ≤ 30 * t.nodes + o := by
  rw [toData_code]
  exact grandBooleanCode_resources t.graph t.lookup emb

theorem toData_code_length_le {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    (t.toData emb).code.length ≤ 30 * t.nodes + o := by
  rw [toData_code]
  exact t.code_length_le emb

theorem o_le_toData_code_length {m o L : ℕ} (t : TableBlock m o)
    (emb : Fin (m + t.nodes + o) ↪ Fin L) :
    o ≤ (t.toData emb).code.length := by
  rw [toData_code]
  exact t.outs_length_le_code_length emb

theorem toData_code_eq_of_matches_fin {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : General.Matches (WireEnum.fin o) t g)
    (emb : Fin (m + g.nodes + o) ↪ Fin L) :
    (t.toData (castEmbedding h.nodes_eq emb)).code =
      grandBooleanCode g.graph g.out emb := by
  rw [toData_code]
  exact tableBlock_grandBooleanCode_eq t g h emb

theorem toData_code_eq_of {m o L : ℕ}
    (t : TableBlock m o) (g : GrandDAGBlock m (Fin o))
    (h : General.Matches (WireEnum.fin o) t g)
    (embT : Fin (m + t.nodes + o) ↪ Fin L)
    (embG : Fin (m + g.nodes + o) ↪ Fin L)
    (hemb : ∀ (i : Fin (m + t.nodes + o)) (j : Fin (m + g.nodes + o)),
      i.val = j.val → embT i = embG j) :
    (t.toData embT).code = grandBooleanCode g.graph g.out embG := by
  rw [toData_code]
  exact tableBlock_grandBooleanCode_eq_of t g h embT embG hemb

end TableBlock

export TableBlock (equalStep_nodes equalLoop_nodes equal_nodes
  orAt_nodes tableStep_nodes tableRun_nodes
  matches_equalStep matches_equalLoop matches_equal
  matches_orAt matches_tableStep matches_tableRun)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
