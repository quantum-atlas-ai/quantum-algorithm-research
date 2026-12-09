module

public import QuantumAlgorithmResearch.SinglePairResistance.ControlledQuery
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Norm

/-!

Deferred measurement for finite adaptive instruments. A history records the classical
outcomes and any private Kraus index. Its amplitude is unnormalized, so its squared
norm includes the probability of arriving at that history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical InnerProductSpace

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery

variable {A W H : Type*} {w T : ℕ}
variable [Fintype A] [Fintype (BitVec w)] [Fintype W] [Fintype H]

/-- All physical query registers, excluding the classical history. -/
abbrev Registers (A : Type*) (w : ℕ) (W : Type*) := A × (BitVec w × W)

/-- One unnormalized branch. -/
abbrev Branch (A : Type*) (w : ℕ) (W : Type*) := EuclideanSpace ℂ (Registers A w W)

/-- The direct sum of the branches of an adaptive computation. -/
abbrev BranchTable (A : Type*) (w : ℕ) (W H : Type*) :=
  EuclideanSpace ℂ (Registers A w W × H)

/-- Fix a history to read its unnormalized state. -/
def branch (ψ : BranchTable A w W H) (h : H) : Branch A w W :=
  WithLp.toLp 2 fun d => ψ (d, h)

/-- The table norm is the total probability mass of the histories. -/
theorem norm_sq_branches (ψ : BranchTable A w W H) :
    ‖ψ‖ ^ 2 = ∑ h, ‖branch ψ h‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, branch]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The subspace supported on a given collection of histories. -/
def supported (live : Finset H) : Submodule ℂ (BranchTable A w W H) where
  carrier := {ψ | ∀ h, h ∉ live → ∀ d, ψ (d, h) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro ψ φ hp hf h hh d
    change ψ (d,h) + φ (d,h) = 0
    rw [hp h hh d, hf h hh d, add_zero]
  smul_mem' := by
    intro c ψ hp h hh d
    change c * ψ (d,h) = 0
    rw [hp h hh d, mul_zero]

/-- Adaptive finite word computation. Each live child has a single parent history and a
linear Kraus operator. Completeness expresses the trace-preserving instrument at every
parent. Terminal POVM outcomes are recorded as children in the last instrument. For zero
queries their probabilities are already part of the graph-independent initial preparation. -/
structure AdaptiveProgram (A : Type*) (w : ℕ) (W H : Type*) [Fintype A] [Fintype (BitVec w)]
    [Fintype W] [Fintype H] (T : ℕ) where
  live : ℕ → Finset H
  initial : supported (A := A) (w := w) (W := W) (live 0)
  normalized : ‖initial.val‖ = 1
  enabled : Fin T → H → Bool
  parent : Fin T → H → H
  parent_mem : ∀ i h, h ∈ live (i.val + 1) → parent i h ∈ live i.val
  kraus : Fin T → H → Branch A w W →ₗ[ℂ] Branch A w W
  complete : ∀ i h, h ∈ live i.val → ∀ ψ,
    (∑ j ∈ (live (i.val + 1)).filter (fun j => parent i j = h), ‖kraus i j ψ‖ ^ 2) = ‖ψ‖ ^ 2
  output : H → ℝ

namespace AdaptiveProgram

/-- The actual branch update applies a child Kraus operator to its parent branch. -/
def step (P : AdaptiveProgram A w W H T) (i : Fin T) (ψ : BranchTable A w W H) :
    BranchTable A w W H :=
  WithLp.toLp 2 fun (d,h) =>
    if h ∈ P.live (i.val + 1) then P.kraus i h (branch ψ (P.parent i h)) d else 0

/-- The branch update is supported on the next layer of histories. -/
theorem step_supported (P : AdaptiveProgram A w W H T) (i : Fin T)
    (ψ : BranchTable A w W H) : P.step i ψ ∈ supported (P.live (i.val + 1)) := by
  intro h hh d
  simp [step, hh]

/-- A live branch is exactly its prescribed Kraus image. -/
theorem branch_step (P : AdaptiveProgram A w W H T) (i : Fin T) (ψ : BranchTable A w W H)
    (h : H) (hh : h ∈ P.live (i.val + 1)) :
    branch (P.step i ψ) h = P.kraus i h (branch ψ (P.parent i h)) := by
  ext d
  simp [branch, step, hh]

/-- Inactive histories have no probability mass. -/
theorem norm_sq_live {live : Finset H} (ψ : BranchTable A w W H) (hψ : ψ ∈ supported live) :
    ‖ψ‖ ^ 2 = ∑ h ∈ live, ‖branch ψ h‖ ^ 2 := by
  rw [norm_sq_branches]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun h _ hh => ?_
  have zero : branch ψ h = 0 := by
    ext d
    exact hψ h hh d
  rw [zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Kraus completeness preserves total branch mass on the input layer. -/
theorem norm_step (P : AdaptiveProgram A w W H T) (i : Fin T)
    (ψ : supported (A := A) (w := w) (W := W) (P.live i.val)) :
    ‖P.step i ψ‖ = ‖ψ.val‖ := by
  have h : ‖P.step i ψ‖ ^ 2 = ‖ψ.val‖ ^ 2 := by
    rw [norm_sq_live _ (P.step_supported i ψ), norm_sq_live _ ψ.property]
    rw [← Finset.sum_fiberwise_of_maps_to (P.parent_mem i)]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← P.complete i h hh (branch ψ h)]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
    rw [P.branch_step i ψ j hj, hj']
  nlinarith [norm_nonneg (P.step i ψ), norm_nonneg ψ.val]

/-- On its active input layer a history update is a linear isometry. -/
def stepIsometry (P : AdaptiveProgram A w W H T) (i : Fin T) :
    supported (A := A) (w := w) (W := W) (P.live i.val) →ₗᵢ[ℂ] BranchTable A w W H where
  toFun ψ := P.step i ψ
  map_add' ψ φ := by
    ext ⟨d,h⟩
    by_cases hh : h ∈ P.live (i.val + 1)
    · have eq : branch (ψ.val + φ.val) (P.parent i h) =
          branch ψ (P.parent i h) + branch φ (P.parent i h) := rfl
      simp [step, hh, eq]
    · simp [step, hh]
  map_smul' c ψ := by
    ext ⟨d,h⟩
    by_cases hh : h ∈ P.live (i.val + 1)
    · have eq : branch (c • ψ.val) (P.parent i h) = c • branch ψ (P.parent i h) := rfl
      simp [step, hh, eq]
    · simp [step, hh]
  norm_map' := P.norm_step i

/-- Extend from the active history subspace. The chosen action on inactive coordinates
is graph-independent and is never used by the execution. -/
def deferredGate (P : AdaptiveProgram A w W H T) (i : Fin T) :
    BranchTable A w W H →ₗᵢ[ℂ] BranchTable A w W H :=
  (P.stepIsometry i).extend

/-- Deferred gates agree with the branch semantics on every reachable state. -/
theorem deferredGate_apply (P : AdaptiveProgram A w W H T) (i : Fin T)
    (ψ : BranchTable A w W H) (hψ : ψ ∈ supported (P.live i.val)) :
    P.deferredGate i ψ = P.step i ψ :=
  (P.stepIsometry i).extend_apply ⟨ψ, hψ⟩

/-- Uncurry into the history table. -/
def toTable (ψ : State A w (W × H)) : BranchTable A w W H :=
  WithLp.toLp 2 fun (⟨a,b,j⟩,h) => ψ a (b,j,h)

/-- Read the table as coherent amplitudes of the workspace with a history register. -/
def toState (ψ : BranchTable A w W H) : State A w (W × H) :=
  fun a ⟨b,j,h⟩ => ψ ((a,b,j),h)

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] [Fintype H] in
/-- Flattening and reading the table commute. -/
theorem toState_toTable (ψ : State A w (W × H)) : toState (toTable ψ) = ψ := by
  funext a ⟨b,j,h⟩
  rfl

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] [Fintype H] in
/-- Reading and then flattening recovers the original table. -/
theorem toTable_toState (ψ : BranchTable A w W H) : toTable (toState ψ) = ψ := by
  ext ⟨⟨a,b,j⟩,h⟩
  rfl

/-- The table and coherent register conventions have the same inner product. -/
theorem overlap_toState (ψ φ : BranchTable A w W H) :
    overlap (toState ψ) (toState φ) = ⟪ψ, φ⟫_ℂ := by
  simp only [overlap, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type, toState, Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Apply the controlled oracle independently to every enabled branch. -/
def queryTable (enabled : H → Bool) (word : A → BitVec w) (ψ : BranchTable A w W H) :
    BranchTable A w W H :=
  toTable (controlled (fun j => enabled j.2) word (toState ψ))

omit [Fintype A] [Fintype (BitVec w)] [Fintype W] [Fintype H] in
/-- A query preserves the zero entries of inactive histories. -/
theorem query_supported (enabled : H → Bool) (word : A → BitVec w) {live : Finset H}
    (ψ : BranchTable A w W H) (hψ : ψ ∈ supported live) :
    queryTable enabled word ψ ∈ supported live := by
  intro h hh ⟨a,b,j⟩
  have zero := hψ h hh
  change (if enabled h then ψ ((a,b ^^^ word a,j),h) else ψ ((a,b,j),h)) = 0
  split <;> exact zero _

/-- Execute the adaptive branch semantics with optional graph calls and recorded outcomes. -/
def run (P : AdaptiveProgram A w W H T) (word : A → BitVec w) :
    ℕ → BranchTable A w W H
  | 0 => P.initial.val
  | n + 1 => if h : n < T then
      P.step ⟨n,h⟩ (queryTable (P.enabled ⟨n,h⟩) word (P.run word n)) else P.run word n

/-- Each prefix has mass only in its designated layer of histories. -/
theorem run_supported (P : AdaptiveProgram A w W H T) (word : A → BitVec w) (n : ℕ)
    (hn : n ≤ T) : P.run word n ∈ supported (P.live n) := by
  cases n with
  | zero => exact P.initial.property
  | succ n =>
    have hl : n < T := hn
    simpa only [run, hl, ↓reduceDIte] using P.step_supported ⟨n,hl⟩
      (queryTable (P.enabled ⟨n,hl⟩) word (P.run word n))

/-- Defer all measurements into coherent history registers, with the same potential call slots. -/
def defer (P : AdaptiveProgram A w W H T) : ControlledProgram A w (W × H) T where
  initial := toState P.initial.val
  normalized := by
    rw [overlap_toState, inner_self_eq_norm_sq_to_K, P.normalized]
    norm_num
  enabled i j := P.enabled i j.2
  between i ψ := toState (P.deferredGate i (toTable ψ))
  preserves i ψ φ := by
    rw [overlap_toState, (P.deferredGate i).inner_map_map, ← overlap_toState,
      toState_toTable, toState_toTable]
  homogeneous i c ψ := by
    have h : toTable (c • ψ) = c • toTable ψ := rfl
    rw [h, map_smul]
    rfl
  outcome _ b := P.output b.2.2

/-- The coherent run agrees with the unnormalized amplitudes at every classical history. -/
theorem defer_run (P : AdaptiveProgram A w W H T) (word : A → BitVec w) (n : ℕ)
    (hn : n ≤ T) : P.defer.run word n = toState (P.run word n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < T := hn
    simp only [ControlledProgram.run, run, h, ↓reduceDIte, ih h.le]
    change toState (P.deferredGate ⟨n,h⟩ (queryTable (P.enabled ⟨n,h⟩) word (P.run word n))) = _
    rw [P.deferredGate_apply _ _ (query_supported _ _ _ (P.run_supported word n h.le))]

/-- The operational output distribution sums the masses of terminal histories. -/
def outputProbability (P : AdaptiveProgram A w W H T) (word : A → BitVec w)
    (E : ℝ → Prop) : ℝ :=
  ∑ h, if E (P.output h) then ‖branch (P.run word T) h‖ ^ 2 else 0

/-- Delaying the instruments until the terminal history readout preserves every output event. -/
theorem defer_probability (P : AdaptiveProgram A w W H T) (word : A → BitVec w)
    (E : ℝ → Prop) :
    probability P.defer.outcome E (P.defer.run word T) = P.outputProbability word E := by
  rw [P.defer_run word T le_rfl]
  simp only [probability, outputProbability, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    toState, defer, branch, Complex.sq_norm]
  let g := fun (a : A) (b : BitVec w) (j : W) (h : H) =>
    if E (P.output h) then Complex.normSq ((P.run word T) ((a,b,j),h)) else 0
  change (∑ a, ∑ b, ∑ j, ∑ h, g a b j h) = _
  calc
    _ = ∑ a, ∑ b, ∑ h, ∑ j, g a b j h := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ h, ∑ b, ∑ j, g a b j h := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ b, ∑ j, g a b j h := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : E (P.output h) <;> simp [g, hh]

/-- The composed compilation preserves the complete classical output law using exactly T
ordinary word queries, even when some histories stop querying earlier. -/
theorem compile_probability (P : AdaptiveProgram A w W H T) {q : ℕ}
    (O : Query.WordOracle q A (BitVec w × (((W × H) × BitVec w) × Bool)))
    (x : Fin q → Bool) (word : A → BitVec w)
    (physical : ∀ ψ a b, O.act x ψ a b = ψ a (b.1 ^^^ word a, b.2)) (E : ℝ → Prop) :
    Query.probability P.defer.pad.realify.outcome E (P.defer.pad.realify.run O x T) =
      P.outputProbability word E := by
  rw [P.defer.pad.realify_probability O x word physical, P.defer.pad_probability,
    P.defer_probability]

end AdaptiveProgram

end QuantumAlgorithmResearch.SinglePairResistance.ComplexQuery
