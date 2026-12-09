import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArithmetic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A small data-only register program for the source-count DAG. Every step
appends actual Boolean nodes, retains earlier selectors, and has a proved
classical interpretation. It is not a supplied count/output certificate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace GrandDAGCounts
open GrandDAGBlock
variable {m : ℕ} {ι τ : Type}

def update (v : ι → Bool) (out : τ → Bool) (dst : ι → Option τ) : ι → Bool :=
  fun i => (dst i).elim (v i) out

def store (g : GrandDAGBlock m (ι ⊕ τ)) (dst : ι → Option τ) : GrandDAGBlock m ι :=
  g.select (fun i => (dst i).elim (.inl i) Sum.inr)

private theorem value_store_of (g : GrandDAGBlock m (ι ⊕ τ)) (dst : ι → Option τ)
    (v : ι → Bool) (out : τ → Bool) (x : Reg m)
    (hl : ∀ i, g.value x (.inl i) = v i)
    (hr : (fun j => g.value x (.inr j)) = out) :
    (store g dst).value x = update v out dst := by
  funext i
  cases hd : dst i with
  | none => simp [store, update, hd, hl]
  | some j => simpa [store, update, hd] using congrFun hr j

inductive Step (ι : Type) where
  | call {t w : ℕ} (h : GrandDAGBlock t (Fin w)) (args : Fin t → ι) (dst : ι → Option (Fin w))
  | mux {w : ℕ} (a b : Fin w → ι) (c : ι) (dst : ι → Option (Fin w))
  | clip {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin w))
  | nonzero {w : ℕ} (a : Fin w → ι) (dst : ι → Option Unit)
  | conj (a b : ι) (dst : ι → Option Unit)
  | mul {w : ℕ} (a b : Fin w → ι) (dst : ι → Option (Fin (2*w)))

def Step.emit (s : Step ι) (g : GrandDAGBlock m ι) : GrandDAGBlock m ι :=
  match s with
  | .call h args dst => store (g.splice h args) dst
  | .mux a b c dst => store (GrandDAGCounts.mux g a b c) dst
  | .clip a b dst => store (GrandDAGCounts.clip g a b) dst
  | .nonzero a dst => store (GrandDAGCounts.nonzero g a) dst
  | .conj a b dst => store (g.push (.conj a b)) dst
  | .mul a b dst => store (GrandDAGCounts.mul g a b) dst

def Step.eval (s : Step ι) (v : ι → Bool) : ι → Bool :=
  match s with
  | .call h args dst => update v (h.value (v ∘ args)) dst
  | .mux a b c dst => update v (if v c then v ∘ a else v ∘ b) dst
  | .clip a b dst => update v
      (if booleanWordLSBValue _ (v ∘ b) ≤ booleanWordLSBValue _ (v ∘ a) then v ∘ b else v ∘ a) dst
  | .nonzero a dst => update v (fun _ => decide (booleanWordLSBValue _ (v ∘ a) ≠ 0)) dst
  | .conj a b dst => update v (fun _ => v a && v b) dst
  | .mul a b dst => update v (booleanWordMulResult _ (v ∘ a) (v ∘ b)) dst

theorem Step.value_emit (s : Step ι) (g : GrandDAGBlock m ι) (x : Reg m) :
    (s.emit g).value x = s.eval (g.value x) := by
  cases s with
  | call h args dst =>
    exact value_store_of _ dst _ _ x (value_splice_left g h args x)
      (funext (value_splice_right g h args x))
  | mux a b c dst =>
    exact value_store_of _ dst _ _ x (value_mux_left g a b c x) (value_mux_right g a b c x)
  | clip a b dst =>
    exact value_store_of _ dst _ _ x (value_clip_left g a b x) (value_clip_right g a b x)
  | nonzero a dst =>
    exact value_store_of _ dst _ _ x (value_nonzero_left g a x)
      (funext (fun j => by cases j; exact value_nonzero_right g a x))
  | conj a b dst =>
    exact value_store_of _ dst _ _ x (value_push_left g (.conj a b) x)
      (funext (fun _ => value_push_right g (.conj a b) x ()))
  | mul a b dst =>
    apply value_store_of _ dst _ _ x (value_mul_left g a b x)
    funext j
    simp only [GrandDAGCounts.mul, value_splice_right, pair_map]
    rfl

def run (g : GrandDAGBlock m ι) : List (Step ι) → GrandDAGBlock m ι
  | [] => g
  | s :: ss => run (s.emit g) ss

def eval (v : ι → Bool) : List (Step ι) → (ι → Bool)
  | [] => v
  | s :: ss => eval (s.eval v) ss

theorem value_run (g : GrandDAGBlock m ι) (ss : List (Step ι)) (x : Reg m) :
    (run g ss).value x = eval (g.value x) ss := by
  induction ss generalizing g with
  | nil => rfl
  | cons s ss ih => rw [run, eval, ih, Step.value_emit]
def Step.nodeCost (s : Step ι) : ℕ :=
  match s with
  | .call h _ _ => h.nodes
  | .mux (w:=w) _ _ _ _ => 3*w
  | .clip (w:=w) _ _ _ => 13*w+2
  | .nonzero (w:=w) _ _ => 10*w+4
  | .conj _ _ _ => 1
  | .mul (w:=w) _ _ _ => (booleanWordMulProgram w).nodes

@[simp] theorem nodes_store (g : GrandDAGBlock m (ι ⊕ τ)) (dst : ι → Option τ) :
    (store g dst).nodes = g.nodes := rfl

@[simp] theorem Step.nodes_emit (s : Step ι) (g : GrandDAGBlock m ι) :
    (s.emit g).nodes = g.nodes+s.nodeCost := by
  cases s <;> simp [Step.emit,Step.nodeCost]

theorem nodes_run (g : GrandDAGBlock m ι) (ss : List (Step ι)) :
    (run g ss).nodes = g.nodes+(ss.map Step.nodeCost).sum := by
  induction ss generalizing g with
  | nil => simp [run]
  | cons s ss ih => simp [run,ih,Nat.add_assoc]
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
