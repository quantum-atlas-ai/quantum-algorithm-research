import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
import Mathlib.Logic.Equiv.Fin.Basic
set_option backward.isDefEq.respectTransparency false
/-! Finite macros compiled by one global assembly. All generated instructions
are the original single-bit push/pop/halt operations; metadata only chooses
static addresses. Local execution and resource bounds are specifications. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
open BitStackAssembly BitStackComposition
open scoped BigOperators

structure Atom (K : ℕ) where
  states : ℕ
  arity : ℕ
  body : Fin states → BitStackInstruction states arity
  entry : Fin states
  ports : Fin arity ↪ Fin K

def haltAtom (K : ℕ) : Atom K where
  states := 1
  arity := 0
  body := fun _ => .halt
  entry := 0
  ports := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩

inductive Macro (K : ℕ) where
  | skip : Macro K
  | atom : Atom K → Macro K
  | seq : Macro K → Macro K → Macro K
  | ifFlag : Fin K → Macro K → Macro K → Macro K → Macro K

inductive Flow (K : ℕ) (N : Type) where
  | ret : Flow K N
  | jump : N → Flow K N
  | branch : Fin K → N → N → N → Flow K N

def Flow.rewire {K : ℕ} {N M : Type} (f : N → M) (onReturn : Flow K M) :
    Flow K N → Flow K M
  | .ret => onReturn
  | .jump n => .jump (f n)
  | .branch i e z o => .branch i (f e) (f z) (f o)

/-- All metadata is finite code-generation data; Node is never a runtime register. -/
structure CFG (K : ℕ) where
  Node : Type
  count : ℕ
  index : Node ≃ Fin count
  finite : Fintype Node
  decidable : DecidableEq Node
  block : Node → Atom K
  entry : Node
  flow : Node → Flow K Node

def unitIndex : Unit ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => ()
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; exact Subsingleton.elim _ _

def single {K : ℕ} (a : Atom K) : CFG K where
  Node := Unit
  count := 1
  index := unitIndex
  finite := inferInstance
  decidable := inferInstance
  block := fun _ => a
  entry := ()
  flow := fun _ => .ret

def sequence {K : ℕ} (p q : CFG K) : CFG K := by
  letI := p.finite
  letI := p.decidable
  letI := q.finite
  letI := q.decidable
  exact {
    Node := p.Node ⊕ q.Node
    count := p.count + q.count
    index := (Equiv.sumCongr p.index q.index).trans finSumFinEquiv
    finite := inferInstance
    decidable := inferInstance
    block := Sum.elim p.block q.block
    entry := Sum.inl p.entry
    flow := Sum.elim
      (fun n => Flow.rewire Sum.inl (.jump (Sum.inr q.entry)) (p.flow n))
      (fun n => Flow.rewire Sum.inr .ret (q.flow n)) }

def conditional {K : ℕ} (flag : Fin K) (e z o : CFG K) : CFG K := by
  letI := e.finite
  letI := e.decidable
  letI := z.finite
  letI := z.decidable
  letI := o.finite
  letI := o.decidable
  let N := Unit ⊕ (e.Node ⊕ (z.Node ⊕ o.Node))
  let ie : e.Node → N := fun n => Sum.inr (Sum.inl n)
  let iz : z.Node → N := fun n => Sum.inr (Sum.inr (Sum.inl n))
  let io : o.Node → N := fun n => Sum.inr (Sum.inr (Sum.inr n))
  exact {
    Node := N
    count := 1 + (e.count + (z.count + o.count))
    index := (Equiv.sumCongr unitIndex
      ((Equiv.sumCongr e.index
        ((Equiv.sumCongr z.index o.index).trans finSumFinEquiv)).trans
          finSumFinEquiv)).trans finSumFinEquiv
    finite := inferInstance
    decidable := inferInstance
    block := Sum.elim (fun _ => haltAtom K)
      (Sum.elim e.block (Sum.elim z.block o.block))
    entry := Sum.inl ()
    flow := Sum.elim
      (fun _ => .branch flag (ie e.entry) (iz z.entry) (io o.entry))
      (Sum.elim (fun n => Flow.rewire ie .ret (e.flow n))
        (Sum.elim (fun n => Flow.rewire iz .ret (z.flow n))
          (fun n => Flow.rewire io .ret (o.flow n)))) }

def lower {K : ℕ} : Macro K → CFG K
  | .skip => single (haltAtom K)
  | .atom a => single a
  | .seq p q => sequence (lower p) (lower q)
  | .ifFlag i e z o => conditional i (lower e) (lower z) (lower o)

structure Compiled (K : ℕ) where
  states : ℕ
  program : Fin states → BitStackInstruction states (K+1)
  entry : Fin states
  exit : Fin states

/-- One global assembly. Inner fragments never acquire additional connectors. -/
def compileCFG {K : ℕ} (g : CFG K) : Compiled K := by
  letI := g.finite
  letI := g.decidable
  let ix := (Equiv.optionCongr g.index).trans (finSuccEquiv g.count).symm
  let blocks := g.count + 1
  let atoms : Fin blocks → Atom K := fun b =>
    match ix.symm b with
    | none => haltAtom K
    | some n => g.block n
  let sizes : Fin blocks → ℕ := fun b => (atoms b).states
  let arities : Fin blocks → ℕ := fun b => (atoms b).arity
  let entryOf : Fin blocks → Fin (∑ b, sizes b) := fun b =>
    blockEmbedding sizes b (atoms b).entry
  let target : g.Node → Fin (∑ b, sizes b) := fun n => entryOf (ix (some n))
  let final := entryOf (ix none)
  let transfer : Flow K g.Node → BitStackInstruction (∑ b, sizes b) (K+1) := fun f =>
    match f with
    | .ret => paidJump final
    | .jump n => paidJump (target n)
    | .branch i e z o => .pop i.castSucc (target e) (target z) (target o)
  let onHalt : (b : Fin blocks) → Fin (sizes b) →
      BitStackInstruction (∑ a, sizes a) (K+1) := fun b _ =>
    match ix.symm b with
    | none => .halt
    | some n => transfer (g.flow n)
  exact {
    states := ∑ b, sizes b
    program := assemble sizes arities (fun b => (atoms b).body)
      (fun b => (atoms b).ports) onHalt
    entry := target g.entry
    exit := final }

def compile {K : ℕ} (c : Macro K) : Compiled K := compileCFG (lower c)

/-- A specification relation using only actual local bit-stack runs. Fuel is
an upper bound, so local surplus halt fuel is not silently spent in a continuation. -/
inductive Executes {K : ℕ} : Macro K → (Fin K → List Bool) →
    (Fin K → List Bool) → ℕ → Prop where
  | skip (f : Fin K → List Bool) : Executes .skip f f 1
  | atom (a : Atom K) (f : Fin K → List Bool) (fuel : ℕ)
      (hhalt : a.body (bitStackRun a.body fuel
        ⟨a.entry, fun i => f (a.ports i)⟩).pc = .halt) :
      Executes (.atom a) f
        (framedTapes a.ports
          (bitStackRun a.body fuel ⟨a.entry, fun i => f (a.ports i)⟩).tapes f)
        (fuel+1)
  | seq {p q : Macro K} {f g h : Fin K → List Bool} {m n : ℕ}
      (hp : Executes p f g m) (hq : Executes q g h n) :
      Executes (.seq p q) f h (m+n)
  | empty {i : Fin K} {e z o : Macro K} {f h : Fin K → List Bool} {n : ℕ}
      (hf : f i = []) (he : Executes e f h n) :
      Executes (.ifFlag i e z o) f h (n+1)
  | zero {i : Fin K} {e z o : Macro K} {f h : Fin K → List Bool}
      {tail : List Bool} {n : ℕ} (hf : f i = false :: tail)
      (hz : Executes z (Function.update f i tail) h n) :
      Executes (.ifFlag i e z o) f h (n+1)
  | one {i : Fin K} {e z o : Macro K} {f h : Fin K → List Bool}
      {tail : List Bool} {n : ℕ} (hf : f i = true :: tail)
      (ho : Executes o (Function.update f i tail) h n) :
      Executes (.ifFlag i e z o) f h (n+1)

def stateSize {K : ℕ} : Macro K → ℕ
  | .skip => 1
  | .atom a => a.states
  | .seq p q => stateSize p + stateSize q
  | .ifFlag _ e z o => 1 + stateSize e + stateSize z + stateSize o

def UsesPort {K : ℕ} : Macro K → Fin K → Prop
  | .skip, _ => False
  | .atom a, i => ∃ j, a.ports j = i
  | .seq p q, i => UsesPort p i ∨ UsesPort q i
  | .ifFlag flag e z o, i =>
      i = flag ∨ UsesPort e i ∨ UsesPort z i ∨ UsesPort o i

/-- Whole compiler contract, including actual paid exits and prefix invariants. -/
def MacroCompilerSpecification : Prop :=
  ∀ (K : ℕ) (c : Macro K),
    let C := compile c
    C.states = stateSize c + 1 ∧
    C.program C.exit = .halt ∧
    (∀ pc, C.program pc = .halt → pc = C.exit) ∧
    NoPushFresh C.program ∧
    (∀ (f : Fin K → List Bool) (i : Fin K), ¬ UsesPort c i → ∀ steps,
      (bitStackRun C.program steps ⟨C.entry, Fin.snoc f []⟩).tapes i.castSucc = f i) ∧
    (∀ (f h : Fin K → List Bool) (budget : ℕ), Executes c f h budget →
      let input : BitStackConfig C.states (K+1) := ⟨C.entry, Fin.snoc f []⟩
      let output : BitStackConfig C.states (K+1) := ⟨C.exit, Fin.snoc h []⟩
      (∃ steps ≤ budget, bitStackRun C.program steps input = output) ∧
      bitStackRun C.program budget input = output ∧
      (∀ extra, bitStackRun C.program (budget+extra) input = output) ∧
      (∀ j, (bitStackRun C.program j input).tapes (Fin.last K) = []) ∧
      (∀ j, j ≤ budget →
        bitStackStoredBits (bitStackRun C.program j input) ≤ bitStackStoredBits input+j))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
