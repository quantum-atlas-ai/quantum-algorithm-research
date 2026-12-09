module

public import QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery
import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!

An ordinary XOR call implements a controlled call using one reusable uniform word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

variable {A W : Type*} {w T : ℕ}
variable [Fintype A] [Fintype (BitVec w)] [Fintype W]

/-- Apply the oracle only in the enabled workspace sectors. -/
def controlled (enabled : W → Bool) (word : A → BitVec w) (ψ : State A w W) :
    State A w W := fun a b => if enabled b.2 then query word ψ a b else ψ a b

/-- A circuit with one potential call per stage and control stored in the workspace. -/
structure ControlledProgram (A : Type*) (w : ℕ) (W : Type*) [Fintype A] [Fintype (BitVec w)]
    [Fintype W] (T : ℕ) where
  initial : State A w W
  normalized : overlap initial initial = 1
  enabled : Fin T → W → Bool
  between : Fin T → State A w W → State A w W
  preserves : ∀ i ψ φ, overlap (between i ψ) (between i φ) = overlap ψ φ
  homogeneous : ∀ i (c : ℂ) ψ, between i (c • ψ) = c • between i ψ
  outcome : A → BitVec w × W → ℝ

/-- Evaluate the specified prefix of the controlled-query circuit. -/
def ControlledProgram.run (P : ControlledProgram A w W T) (word : A → BitVec w) :
    ℕ → State A w W
  | 0 => P.initial
  | n + 1 => if h : n < T then
      P.between ⟨n, h⟩ (controlled (P.enabled ⟨n, h⟩) word (P.run word n)) else P.run word n

/-- One component of a normalized uniform word, which is invariant under XOR. -/
def uniform (w : ℕ) [Fintype (BitVec w)] : ℝ :=
  (Real.sqrt (Fintype.card (BitVec w) : ℝ))⁻¹

/-- A uniformly weighted word register has total squared mass one. -/
theorem uniform_norm (w : ℕ) [Fintype (BitVec w)] :
    (Fintype.card (BitVec w) : ℝ) * uniform w ^ 2 = 1 := by
  have h : (0 : ℝ) < Fintype.card (BitVec w) := by exact_mod_cast Fintype.card_pos
  rw [uniform, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

variable (A W w) in
/-- The padded circuit adds a spare word while retaining the same physical query register. -/
abbrev PaddedState := State A w (W × BitVec w)

/-- Tensor a state with the uniform spare word. -/
def withSpare (ψ : State A w W) : PaddedState A W w :=
  fun a b => (uniform w : ℂ) * ψ a (b.1, b.2.1)

/-- Fix the value of the spare word to extract a slice. -/
def slice (ψ : PaddedState A W w) (r : BitVec w) : State A w W :=
  fun a b => ψ a (b.1, (b.2, r))

/-- The padded inner product sums the inner products on spare-word slices. -/
theorem overlap_slices (ψ φ : PaddedState A W w) :
    overlap ψ φ = ∑ r, overlap (slice ψ r) (slice φ r) := by
  unfold overlap slice
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- Tensoring with the uniform word preserves inner products. -/
theorem overlap_withSpare (ψ φ : State A w W) :
    overlap (withSpare ψ) (withSpare φ) = overlap ψ φ := by
  rw [overlap_slices]
  have h : ((Fintype.card (BitVec w) : ℕ) : ℂ) * (uniform w : ℂ) ^ 2 = 1 := by
    exact_mod_cast uniform_norm w
  have scaled (r : BitVec w) :
      overlap (slice (withSpare ψ) r) (slice (withSpare φ) r) =
        (uniform w : ℂ) ^ 2 * overlap ψ φ := by
    unfold overlap slice withSpare
    simp only [map_mul, Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [scaled, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, h, one_mul]

/-- Swap the physical and spare word precisely in the disabled sectors. -/
def route (enabled : W → Bool) (ψ : PaddedState A W w) : PaddedState A W w :=
  fun a b => if enabled b.2.1 then ψ a b else ψ a (b.2.2, (b.2.1, b.1))

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] in
/-- A second controlled swap undoes the first. -/
theorem route_route (enabled : W → Bool) (ψ : PaddedState A W w) :
    route enabled (route enabled ψ) = ψ := by
  funext a ⟨b, j, r⟩
  cases h : enabled j <;> simp [route, h]

/-- Routing is a permutation of the word coordinates and preserves the inner product. -/
theorem overlap_route (enabled : W → Bool) (ψ φ : PaddedState A W w) :
    overlap (route enabled ψ) (route enabled φ) = overlap ψ φ := by
  let e : Equiv.Perm (BitVec w × (W × BitVec w)) :=
    ⟨fun b => if enabled b.2.1 then b else (b.2.2, (b.2.1, b.1)),
      fun b => if enabled b.2.1 then b else (b.2.2, (b.2.1, b.1)),
      fun ⟨b,j,r⟩ => by cases h : enabled j <;> simp [h],
      fun ⟨b,j,r⟩ => by cases h : enabled j <;> simp [h]⟩
  unfold overlap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e (fun b => conj (ψ a b) * φ a b)]
  apply Finset.sum_congr rfl
  intro b _
  cases h : enabled b.2.1 <;> simp [e, route, h]

omit [Fintype A] [Fintype W] in
/-- One physical XOR acts as the desired controlled call on the routed state.
A disabled query touches only the uniform word and leaves its branch unchanged. -/
theorem query_route_spare (enabled : W → Bool) (word : A → BitVec w) (ψ : State A w W) :
    query word (route enabled (withSpare ψ)) =
      route enabled (withSpare (controlled enabled word ψ)) := by
  funext a ⟨b, j, r⟩
  cases h : enabled j <;> simp [query, route, withSpare, controlled, h]

/-- Apply the same input-independent gate on each spare-word slice. -/
def liftGate (gate : State A w W → State A w W) (ψ : PaddedState A W w) :
    PaddedState A W w := fun a b => gate (slice ψ b.2.2) a (b.1, b.2.1)

/-- A lifted gate preserves overlap whenever the original gate does. -/
theorem overlap_liftGate (gate : State A w W → State A w W)
    (h : ∀ ψ φ, overlap (gate ψ) (gate φ) = overlap ψ φ) (ψ φ : PaddedState A W w) :
    overlap (liftGate gate ψ) (liftGate gate φ) = overlap ψ φ := by
  rw [overlap_slices, overlap_slices ψ φ]
  refine Finset.sum_congr rfl fun r _ => ?_
  change overlap (gate (slice ψ r)) (gate (slice φ r)) = _
  exact h _ _

omit [Fintype A] [Fintype W] in
/-- On the initialized spare register, lifting implements the original gate and keeps the spare. -/
theorem liftGate_withSpare (gate : State A w W → State A w W)
    (linear : ∀ (c : ℂ) ψ, gate (c • ψ) = c • gate ψ) (ψ : State A w W) :
    liftGate gate (withSpare ψ) = withSpare (gate ψ) := by
  funext a b
  exact congrFun (congrFun (linear (uniform w : ℂ) ψ) a) (b.1, b.2.1)

/-- Outside the active stages no routing is needed. -/
def ControlledProgram.routing (P : ControlledProgram A w W T) (n : ℕ) (j : W) : Bool :=
  if h : n < T then P.enabled ⟨n, h⟩ j else true

/-- Replace each controlled slot with one ordinary XOR and two free routing gates. -/
def ControlledProgram.pad (P : ControlledProgram A w W T) : Program A w (W × BitVec w) T where
  initial := route (P.routing 0) (withSpare P.initial)
  normalized := by rw [overlap_route, overlap_withSpare, P.normalized]
  between i ψ :=
    route (P.routing (i.val + 1)) (liftGate (P.between i) (route (P.routing i.val) ψ))
  preserves i ψ φ := by rw [overlap_route, overlap_liftGate _ (P.preserves i), overlap_route]
  outcome a b := P.outcome a (b.1, b.2.1)

/-- The same prefix budget implements the controlled circuit with its spare word intact. -/
theorem ControlledProgram.pad_run (P : ControlledProgram A w W T) (word : A → BitVec w) (n : ℕ)
    (hn : n ≤ T) :
    P.pad.run word n = route (P.routing n) (withSpare (P.run word n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < T := hn
    have hr : P.routing n = P.enabled ⟨n, h⟩ := by funext j; simp [ControlledProgram.routing, h]
    simp only [Program.run, ControlledProgram.run, h, ↓reduceDIte, ih (Nat.le_of_lt h)]
    rw [query_route_spare]
    simp only [ControlledProgram.pad, route_route, liftGate_withSpare _ (P.homogeneous _), hr]

/-- The spare word can be ignored in every output event. -/
theorem probability_withSpare (outcome : A → BitVec w × W → ℝ) (E : ℝ → Prop)
    (ψ : State A w W) :
    probability (fun a b => outcome a (b.1, b.2.1)) E (withSpare ψ) = probability outcome E ψ := by
  unfold probability
  simp only [Fintype.sum_prod_type, withSpare]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : E (outcome a (b,j))
  · simp only [h, ↓reduceIte, Complex.normSq_mul, Complex.normSq_ofReal, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ← pow_two, uniform_norm, one_mul]
  · simp [h]

/-- Padding preserves the output distribution and uses exactly T physical slots. -/
theorem ControlledProgram.pad_probability (P : ControlledProgram A w W T) (word : A → BitVec w)
    (E : ℝ → Prop) :
    probability P.pad.outcome E (P.pad.run word T) =
      probability P.outcome E (P.run word T) := by
  rw [P.pad_run word T le_rfl]
  have h : route (P.routing T) (withSpare (P.run word T)) = withSpare (P.run word T) := by
    funext a b
    simp [route, ControlledProgram.routing]
  rw [h]
  exact probability_withSpare P.outcome E _

end QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery
