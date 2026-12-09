module

public import QuantumAlgorithmResearch.SinglePairResistance.DirectGraph
public import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!

Realification of finite complex word-query circuits, with exact output laws and the same
number of physical XOR calls.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

variable {A W : Type*} {w T : ℕ}

/-- The complex amplitudes of address, word and workspace registers. -/
abbrev State (A : Type*) (w : ℕ) (W : Type*) := A → BitVec w × W → ℂ

/-- Apply one adjacency-word XOR, which is its own inverse. -/
def query (word : A → BitVec w) (ψ : State A w W) : State A w W :=
  fun a b => ψ a (b.1 ^^^ word a, b.2)

variable [Fintype A] [Fintype (BitVec w)] [Fintype W]

/-- The complex inner product in query coordinates. -/
def overlap (ψ φ : State A w W) : ℂ := ∑ a, ∑ b, conj (ψ a b) * φ a b

/-- The distribution on classical output events, measured in the coordinate basis. -/
def probability (outcome : A → (BitVec w × W) → ℝ) (E : ℝ → Prop)
    (ψ : State A w W) : ℝ :=
  ∑ a, ∑ b, if E (outcome a b) then Complex.normSq (ψ a b) else 0

/-- A complex circuit with fixed graph-independent isometries and a final basis readout. -/
structure Program (A : Type*) (w : ℕ) (W : Type*) [Fintype A] [Fintype (BitVec w)]
    [Fintype W] (T : ℕ) where
  initial : State A w W
  normalized : overlap initial initial = 1
  between : Fin T → State A w W → State A w W
  preserves : ∀ i ψ φ, overlap (between i ψ) (between i φ) = overlap ψ φ
  outcome : A → BitVec w × W → ℝ

/-- Run at most the specified number of physical calls, applying the next fixed gate after each. -/
def Program.run (P : Program A w W T) (word : A → BitVec w) : ℕ → State A w W
  | 0 => P.initial
  | n + 1 => if h : n < T then P.between ⟨n, h⟩ (query word (P.run word n)) else P.run word n

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] in
/-- Real and imaginary coordinates occupy an extra workspace bit. -/
def split (ψ : State A w W) : Query.State A (BitVec w × (W × Bool)) :=
  fun a b => if b.2.2 then (ψ a (b.1, b.2.1)).im else (ψ a (b.1, b.2.1)).re

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] in
/-- Reassemble the pair of real coordinates into a complex amplitude. -/
def join (ψ : Query.State A (BitVec w × (W × Bool))) : State A w W :=
  fun a b => ⟨ψ a (b.1, (b.2, false)), ψ a (b.1, (b.2, true))⟩

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] in
/-- Reassembly inverts coordinate splitting. -/
theorem join_split (ψ : State A w W) : join (split ψ) = ψ := by
  funext a b
  simp [join, split]

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] in
/-- Splitting inverts coordinate reassembly. -/
theorem split_join (ψ : Query.State A (BitVec w × (W × Bool))) : split (join ψ) = ψ := by
  funext a ⟨b, j, e⟩
  cases e <;> rfl

/-- The real overlap is the real part of the complex inner product. -/
theorem overlap_split (ψ φ : State A w W) :
    Query.overlap (split ψ) (split φ) = (overlap ψ φ).re := by
  unfold Query.overlap overlap
  simp only [Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_bool, split, Bool.false_eq_true,
    ↓reduceIte, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Reading an event and ignoring the real/imaginary coordinate preserves its probability. -/
theorem probability_split (outcome : A → BitVec w × W → ℝ) (E : ℝ → Prop)
    (ψ : State A w W) :
    Query.probability (fun a b => outcome a (b.1, b.2.1)) E (split ψ) =
      probability outcome E ψ := by
  unfold Query.probability probability
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, split, Bool.false_eq_true, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [Complex.normSq_apply]
    ring
  · simp

/-- Translate a complex circuit into the real-coordinate model using one extra workspace bit. -/
def Program.realify (P : Program A w W T) : Query.Program A (BitVec w × (W × Bool)) T where
  initial := split P.initial
  normalized := by rw [overlap_split, P.normalized, Complex.one_re]
  between i ψ := split (P.between i (join ψ))
  preserves i ψ φ := by
    rw [overlap_split, P.preserves, ← overlap_split, split_join, split_join]
  outcome a b := P.outcome a (b.1, b.2.1)

/-- For any fixed oracle family implementing the same physical XOR, the states agree at each
charged call after realification. -/
theorem Program.realify_run (P : Program A w W T) {q : ℕ}
    (O : Query.WordOracle q A (BitVec w × (W × Bool))) (x : Fin q → Bool)
    (word : A → BitVec w)
    (physical : ∀ ψ a b, O.act x ψ a b = ψ a (b.1 ^^^ word a, b.2)) (n : ℕ) :
    P.realify.run O x n = split (P.run word n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < T
    · simp only [Query.Program.run, Program.run, h, ↓reduceDIte, ih]
      have same : O.act x (split (P.run word n)) = split (query word (P.run word n)) := by
        funext a b
        rw [physical]
        rfl
      rw [same]
      simp [Program.realify, join_split]
    · simp [Query.Program.run, Program.run, h, ih]

/-- Conversion preserves the whole output law, with the same worst-case query budget T. -/
theorem Program.realify_probability (P : Program A w W T) {q : ℕ}
    (O : Query.WordOracle q A (BitVec w × (W × Bool))) (x : Fin q → Bool)
    (word : A → BitVec w)
    (physical : ∀ ψ a b, O.act x ψ a b = ψ a (b.1 ^^^ word a, b.2)) (E : ℝ → Prop) :
    Query.probability P.realify.outcome E (P.realify.run O x T) =
      probability P.outcome E (P.run word T) := by
  rw [P.realify_run O x word physical]
  exact probability_split P.outcome E _

end QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery
