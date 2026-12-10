module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.HistoryControl
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.InstrumentDilation
import Mathlib.Tactic.Linarith

/-!

# Delayed measurements on a finite instrument tree
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset NormedSpace
open scoped BigOperators

@[expose] public section

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]

/-- Type and direction of the call selected at a classical history. A halted history may
perform further angle-independent operations. -/
inductive OracleAction
  | halted | forward | inverse
  deriving DecidableEq

/-- The charge is determined by the executed primitive. Forward and inverse calls both cost one. -/
def OracleAction.charge : OracleAction → ℕ
  | .halted => 0
  | .forward | .inverse => 1

/-- The inverse call uses the negative generator. A halted branch gets the identity. -/
noncomputable def OracleAction.generator (G : AmplitudeOperator A) : OracleAction → AmplitudeOperator A
  | .halted => 0
  | .forward => G
  | .inverse => -G

theorem OracleAction.generator_skew (G : AmplitudeOperator A)
    (hG : G ∈ skewAdjoint (AmplitudeOperator A)) (a : OracleAction) :
    a.generator G ∈ skewAdjoint (AmplitudeOperator A) := by
  cases a
  · exact (skewAdjoint _).zero_mem
  · exact hG
  · exact (skewAdjoint _).neg_mem hG

theorem OracleAction.generator_contracts (G : AmplitudeOperator A) (hG : ‖G‖ ≤ 1) (a : OracleAction) :
    ‖a.generator G‖ ≤ 1 := by
  cases a <;> simp [OracleAction.generator, hG]

/-- One finite tree written in order of calls along each branch. Every child is a Kraus
refinement of a reported outcome and has a unique parent. Free operations between
successive oracle calls are the instrument on that edge. The initial state includes
the free preparation, other oracles held fixed, and any outcomes before the first call. -/
structure InstrumentTree (I H A : Type) [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]
    (T : ℕ) where
  layout : I ≃ H × A
  initial : Amplitudes I
  initial_bound : ‖initial‖ ≤ 1
  live : ℕ → Finset H
  initial_live : ∀ h ∉ live 0, historySlice layout initial h = 0
  oracle : AmplitudeOperator A
  oracle_skew : oracle ∈ skewAdjoint (AmplitudeOperator A)
  oracle_contracts : ‖oracle‖ ≤ 1
  action : Fin T → H → OracleAction
  parent : Fin T → H → H
  parent_live : ∀ i j, j ∈ live (i.val + 1) → parent i j ∈ live i.val
  kraus : Fin T → H → AmplitudeOperator A
  complete : ∀ i h, h ∈ live i.val → ∀ v,
    (∑ j ∈ (live (i.val + 1)).filter (fun j => parent i j = h), ‖kraus i j v‖ ^ 2) = ‖v‖ ^ 2
  halted_stays : ∀ i (hn : i.val + 1 < T) j, j ∈ live (i.val + 1) →
    action i (parent i j) = .halted → action ⟨i.val + 1, hn⟩ j = .halted

namespace InstrumentTree

variable {T : ℕ} (P : InstrumentTree I H A T)

/-- Histories outside the live support and halted histories have a zero generator. -/
noncomputable def branchGenerator (i : Fin T) (h : H) : AmplitudeOperator A :=
  if h ∈ P.live i.val then (P.action i h).generator P.oracle else 0

/-- The coherent gate sends each live child the appropriate Kraus image of its parent. -/
noncomputable def instrumentGate (i : Fin T) : AmplitudeOperator I :=
  let L : Amplitudes I →ₗ[ℂ] Amplitudes I :=
    { toFun := fun ψ => WithLp.toLp 2 fun x =>
        if (P.layout x).1 ∈ P.live (i.val + 1) then
          P.kraus i (P.layout x).1
            (historySlice P.layout ψ (P.parent i (P.layout x).1)) (P.layout x).2
        else 0
      map_add' := fun ψ φ => by
        ext x
        by_cases hx : (P.layout x).1 ∈ P.live (i.val + 1)
        · simp only [hx, ↓reduceIte, PiLp.add_apply]
          rw [show historySlice P.layout (ψ + φ) (P.parent i (P.layout x).1) =
            historySlice P.layout ψ (P.parent i (P.layout x).1) +
              historySlice P.layout φ (P.parent i (P.layout x).1) from rfl, map_add]
          rfl
        · simp [hx, PiLp.add_apply]
      map_smul' := fun c ψ => by
        ext x
        by_cases hx : (P.layout x).1 ∈ P.live (i.val + 1)
        · simp only [hx, ↓reduceIte, PiLp.smul_apply, RingHom.id_apply]
          rw [show historySlice P.layout (c • ψ) (P.parent i (P.layout x).1) =
            c • historySlice P.layout ψ (P.parent i (P.layout x).1) from rfl, map_smul]
          rfl
        · simp [hx, PiLp.smul_apply] }
  L.toContinuousLinearMap

/-- Each branch of the gate refines exactly one operational child. -/
theorem slice_instrumentGate (i : Fin T) (ψ : Amplitudes I) (h : H) :
    historySlice P.layout (P.instrumentGate i ψ) h =
      if h ∈ P.live (i.val + 1) then P.kraus i h (historySlice P.layout ψ (P.parent i h)) else 0 := by
  ext a
  by_cases hh : h ∈ P.live (i.val + 1) <;>
    simp only [historySlice_apply, instrumentGate, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, hh, ↓reduceIte, PiLp.zero_apply]

/-- Kraus completeness bounds the operator on the entire coherent space. -/
theorem instrumentGate_contracts (i : Fin T) : ‖P.instrumentGate i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_history P.layout, norm_sq_history P.layout ψ]
  simp only [P.slice_instrumentGate]
  calc
    _ = ∑ j ∈ P.live (i.val + 1),
      ‖P.kraus i j (historySlice P.layout ψ (P.parent i j))‖ ^ 2 := by
      have hFilter : (univ : Finset H).filter (fun j => j ∈ P.live (i.val + 1)) =
          P.live (i.val + 1) := by ext j; simp
      rw [← hFilter, Finset.sum_filter]
      exact sum_congr rfl fun j _ => by simp; split <;> simp
    _ = ∑ h ∈ P.live i.val, ‖historySlice P.layout ψ h‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (P.parent_live i)]
      refine sum_congr rfl fun h hh => ?_
      rw [← P.complete i h hh (historySlice P.layout ψ h)]
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.mp hj).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ => sq_nonneg _

/-- Coherent control and the corresponding instrument define one potential query slot. -/
noncomputable def potentialSlot (i : Fin T) : QuerySlot (Amplitudes I) where
  generator := historyControl P.layout (P.branchGenerator i)
  skew := historyControl_skew _ _ fun h => by
    unfold branchGenerator
    split
    · exact OracleAction.generator_skew _ P.oracle_skew _
    · exact (skewAdjoint _).zero_mem
  generator_bound := historyControl_contracts _ _ fun h => by
    unfold branchGenerator
    split
    · exact OracleAction.generator_contracts _ P.oracle_contracts _
    · simp
  gate := P.instrumentGate i
  gate_bound := P.instrumentGate_contracts i

/-- The operational branch evaluates its unique parent, calls the appropriate oracle and
then applies the child Kraus operator. Earlier calls use the same instance angle. -/
noncomputable def runBranch (θ : ℝ) : ℕ → H → Amplitudes A
  | 0, h => historySlice P.layout P.initial h
  | n + 1, h => if hn : n < T then
      let i : Fin T := ⟨n, hn⟩
      if h ∈ P.live (n + 1) then
        P.kraus i h (exp (θ • (P.action i (P.parent i h)).generator P.oracle)
          (runBranch θ n (P.parent i h)))
      else 0
    else runBranch θ n h

/-- Operational states have support in the live histories at the designated depth. -/
theorem runBranch_inactive (θ : ℝ) (n : ℕ) (hn : n ≤ T) (h : H) (hh : h ∉ P.live n) :
    P.runBranch θ n h = 0 := by
  cases n with
  | zero => exact P.initial_live h hh
  | succ n => simp [runBranch, show n < T by omega, hh]

/-- Extending a coherent prefix by its slot preserves the operational branch rule. -/
theorem slice_potentialSlot (θ : ℝ) (i : Fin T) (ψ : Amplitudes I) (h : H) :
    historySlice P.layout ((P.potentialSlot i).operator θ ψ) h =
      if h ∈ P.live (i.val + 1) then
        P.kraus i h (exp (θ • (P.action i (P.parent i h)).generator P.oracle)
          (historySlice P.layout ψ (P.parent i h)))
      else 0 := by
  simp only [QuerySlot.operator, potentialSlot, mul_apply_eq_comp, P.slice_instrumentGate]
  split
  · rename_i hh
    rw [historySlice_exp]
    simp [branchGenerator, P.parent_live i h hh]
  · rfl

/-- All potential slots, including a zero generator when no live branch queries. -/
noncomputable def potentialPrefix : ℕ → List (QuerySlot (Amplitudes I))
  | 0 => []
  | n + 1 => if hn : n < T then P.potentialSlot ⟨n, hn⟩ :: potentialPrefix n else potentialPrefix n

/-- Delaying every instrument recovers the operational amplitude on each resolved history. -/
theorem defer_branch (θ : ℝ) (n : ℕ) (h : H) :
    historySlice P.layout (purifiedState P.initial θ (P.potentialPrefix n)) h = P.runBranch θ n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · simp only [potentialPrefix, runBranch, hn, ↓reduceDIte, purifiedState, P.slice_potentialSlot, ih]
    · simpa only [potentialPrefix, runBranch, hn, ↓reduceDIte] using ih h

end InstrumentTree

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
