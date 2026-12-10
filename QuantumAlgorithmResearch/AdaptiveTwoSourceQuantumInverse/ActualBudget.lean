module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.OperationalLowerBound
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.FreeSchedule
import Mathlib.Tactic.Positivity

/-!

# Actual positive-probability budgets of finite instrument trees
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset NormedSpace
open scoped BigOperators

@[expose] public section

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H] {T : ℕ}

namespace InstrumentTree

variable (P : InstrumentTree I H A T)

/-- A runtime cap on a set of angles: every over-budget terminal history has zero
amplitude and hence zero Born probability. Inactive histories already have zero amplitude. -/
def RunBudget (angles : Set ℝ) (Q : ℕ) : Prop :=
  ∀ θ ∈ angles, ∀ h, Q < P.pathCharge T h → P.runBranch θ T h = 0

/-- The cap persists when it is raised or the legal inputs are restricted. -/
theorem RunBudget.mono {angles angles' : Set ℝ} {Q Q' : ℕ}
    (h : P.RunBudget angles Q) (hangles : angles' ⊆ angles) (hQ : Q ≤ Q') :
    P.RunBudget angles' Q' :=
  fun θ hθ j hj => h θ (hangles hθ) j (hQ.trans_lt hj)

/-- Under a joint cap, either promised set may supply the no-overflow certificate. -/
theorem runBudget_union_max {angles angles' : Set ℝ} {Q Q' : ℕ}
    (h : P.RunBudget angles Q) (h' : P.RunBudget angles' Q') :
    P.RunBudget (angles ∪ angles') (max Q Q') := by
  intro θ hθ j hj
  rcases hθ with hθ | hθ
  · exact h θ hθ j ((le_max_left Q Q').trans_lt hj)
  · exact h' θ hθ j ((le_max_right Q Q').trans_lt hj)

/-- A nonzero incoming amplitude has a live child of nonzero amplitude, by Kraus
completeness and invertibility of the exponential at the parent. -/
theorem exists_nonzero_child (θ : ℝ) (i : Fin T) (h : H)
    (hv : P.runBranch θ i.val h ≠ 0) :
    ∃ j ∈ P.live (i.val + 1), P.parent i j = h ∧ P.runBranch θ (i.val + 1) j ≠ 0 := by
  have hh : h ∈ P.live i.val := by
    by_contra hm
    exact hv (P.runBranch_inactive θ _ i.isLt.le h hm)
  let g : AmplitudeOperator A := θ • (P.action i h).generator P.oracle
  let v := exp g (P.runBranch θ i.val h)
  have hv' : v ≠ 0 := by
    intro hz
    apply hv
    let : NormedAlgebra ℚ (AmplitudeOperator A) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hg : exp (-g) * exp g = 1 := by
      rw [← exp_add_of_commute ((Commute.refl g).neg_left), neg_add_cancel, exp_zero]
    have he := congrArg (fun L : AmplitudeOperator A => L (P.runBranch θ i.val h)) hg
    change exp (-g) v = P.runBranch θ i.val h at he
    simpa only [hz, map_zero] using he.symm
  by_contra! hc
  have hz (j : H) (hj : j ∈ (P.live (i.val + 1)).filter (fun j => P.parent i j = h)) :
      ‖P.kraus i j v‖ ^ 2 = 0 := by
    obtain ⟨hl, hp⟩ := mem_filter.mp hj
    have he := hc j hl hp
    simp only [runBranch, i.isLt, ↓reduceDIte, hl, ↓reduceIte, Fin.eta, hp] at he
    change P.kraus i j v = 0 at he
    simp [he]
  have hs := P.complete i h hh v
  simp only [sum_eq_zero hz] at hs
  exact hv' (by simpa using hs.symm)

/-- Every over-budget prefix has zero amplitude whenever all over-budget terminals
have zero amplitude. A positive-mass prefix would have a positive-mass continuation
whose charge cannot decrease. -/
theorem runBranch_zero_of_over_budget (θ : ℝ)
    (Q : ℕ) (hQ : ∀ h, Q < P.pathCharge T h → P.runBranch θ T h = 0)
    (n : ℕ) (hn : n ≤ T) (h : H) (hc : Q < P.pathCharge n h) :
    P.runBranch θ n h = 0 := by
  revert h hc
  refine Nat.decreasingInduction (motive := fun n _ => ∀ h, Q < P.pathCharge n h →
    P.runBranch θ n h = 0) ?_ hQ hn
  intro n hn ih h hc
  by_contra hv
  obtain ⟨j, _, hp, hj⟩ := P.exists_nonzero_child θ ⟨n, hn⟩ h hv
  apply hj (ih j ?_)
  simp only [pathCharge, hn, ↓reduceDIte, hp]
  exact hc.trans_le (Nat.le_add_right _ _)

/-- A live history that would make a call after the capped number of slots arrives
with zero amplitude. This is a statement about the input to the next oracle call. -/
theorem runBranch_zero_at_overflow (θ : ℝ) (Q : ℕ)
    (hQ : ∀ h, Q < P.pathCharge T h → P.runBranch θ T h = 0)
    (i : Fin T) (hi : Q ≤ i.val) (h : H) (ha : P.action i h ≠ .halted) :
    P.runBranch θ i.val h = 0 := by
  by_contra hv
  have hh : h ∈ P.live i.val := by
    by_contra hm
    exact hv (P.runBranch_inactive θ _ i.isLt.le h hm)
  obtain ⟨j, _, hp, hj⟩ := P.exists_nonzero_child θ i h hv
  apply hj (P.runBranch_zero_of_over_budget θ Q hQ _ i.isLt _ ?_)
  have hCharge : (P.action i h).charge = 1 := by
    cases he : P.action i h <;> simp_all [OracleAction.charge]
  simp only [pathCharge, i.isLt, ↓reduceDIte, Fin.eta, hp, P.pathCharge_at_call _ i.isLt h hh ha,
    hCharge]
  omega

/-- Keep the same free instruments and replace every call beyond the cap by the
identity. The existing compiler absorbs all those now-idle layers into free gates. -/
noncomputable def truncate (Q : ℕ) : InstrumentTree I H A T :=
  { P with
    action := fun i h => if i.val < Q then P.action i h else .halted
    halted_stays := by
      intro i hn j hj hh
      by_cases hq : i.val + 1 < Q
      · have hi : i.val < Q := by omega
        simpa only [hq, ite_true] using
          P.halted_stays i hn j hj (by simpa only [hi, ite_true] using hh)
      · simp only [hq, ite_false] }

/-- The truncated protocol's structural charge is at most the runtime cap. -/
theorem truncate_hardBudget_le (Q : ℕ) : (P.truncate Q).hardBudget ≤ Q := by
  have hBound (n : ℕ) (h : H) : (P.truncate Q).pathCharge n h ≤ min n Q := by
    induction n generalizing h with
    | zero => simp [pathCharge]
    | succ n ih =>
      by_cases hn : n < T
      · rw [pathCharge, dite_eq_left hn]
        let i : Fin T := ⟨n, hn⟩
        change (P.truncate Q).pathCharge n (P.parent i h) +
          (if n < Q then P.action i (P.parent i h) else .halted).charge ≤ _
        have hp := ih (P.parent i h)
        by_cases hq : n < Q
        · rw [ite_eq_left hq]
          have hCharge : (P.action i (P.parent i h)).charge ≤ 1 := by
            cases P.action i (P.parent i h) <;> decide
          omega
        · rw [ite_eq_right hq, show OracleAction.halted.charge = 0 from rfl, Nat.add_zero]
          exact hp.trans (min_le_min_right Q (Nat.le_succ n))
      · rw [pathCharge, dite_eq_right hn]
        exact (ih h).trans (min_le_min_right Q (Nat.le_succ n))
  exact Finset.sup_le fun h _ => (hBound T h).trans (min_le_right _ _)

/-- Replacing the overflow calls preserves every prefix amplitude on each legal input. -/
theorem truncate_runBranch (Q : ℕ) {angles : Set ℝ} (hQ : P.RunBudget angles Q)
    (θ : ℝ) (hθ : θ ∈ angles) (n : ℕ) (h : H) :
    (P.truncate Q).runBranch θ n h = P.runBranch θ n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < T
    · let i : Fin T := ⟨n, hn⟩
      let j := P.parent i h
      have hLive : (P.truncate Q).live = P.live := rfl
      have hParent : (P.truncate Q).parent = P.parent := rfl
      simp only [runBranch, hn, ↓reduceDIte, hLive, hParent, ih]
      by_cases hq : n < Q
      · have hAction : (P.truncate Q).action i j = P.action i j := ite_eq_left hq
        rw [hAction]
        rfl
      · have hAction : (P.truncate Q).action i j = .halted := ite_eq_right hq
        rw [hAction]
        by_cases ha : P.action i j = .halted
        · rw [ha]
          rfl
        · rw [P.runBranch_zero_at_overflow θ Q (hQ θ hθ) i (Nat.le_of_not_gt hq) j ha]
          simp only [map_zero]
    · simpa only [runBranch, hn, ↓reduceDIte] using ih h

/-- Relabeling registers keeps the same positive-probability runtime cap. -/
theorem reindex_runBudget {J : Type} [Fintype J] (layout : J ≃ H × A)
    (angles : Set ℝ) (Q : ℕ) :
    (P.reindex layout).RunBudget angles Q ↔ P.RunBudget angles Q := by
  unfold RunBudget
  simp only [P.reindex_pathCharge, P.reindex_runBranch]

/-- Each resolved terminal history gives an actual Born record of the delayed circuit.
Analytic continuation of every over-budget record gives the same cap at all real angles. -/
theorem runBudget_of_open_interval {b : ℝ} (hb : 0 < b) {Q : ℕ}
    (hQ : P.RunBudget (Set.Ioo (-b) b) Q) :
    P.RunBudget Set.univ Q := by
  let tree := P.reindex (Equiv.refl (H × A))
  let state (t : ℝ) := purifiedState tree.initial t (tree.potentialPrefix T)
  have hcoord (t : ℝ) (j : H) (a : A) : state t (j, a) = P.runBranch t T j a := by
    have he := tree.defer_branch t T j
    change historySlice (Equiv.refl (H × A)) (state t) j =
      (P.reindex (Equiv.refl (H × A))).runBranch t T j at he
    rw [P.reindex_runBranch] at he
    simpa only [historySlice_apply, Equiv.refl_symm, Equiv.refl_apply] using
      congrArg (fun v : Amplitudes A => v a) he
  have hmass (t : ℝ) (j : H) :
      recordFunction (Equiv.refl A) state j t = ‖P.runBranch t T j‖ ^ 2 := by
    rw [record_mass_eq, EuclideanSpace.norm_sq_eq]
    simp only [hcoord]
  intro θ _ j hj
  have hzero := no_overflow_of_open_interval tree.initial (tree.potentialPrefix T) j hb
    (fun t ht => by rw [hmass, hQ t ht j hj]; simp) θ
  rw [hmass] at hzero
  simpa using hzero

/-- Truncation preserves the complete subnormalized output matrix of every public
record on each legal input. -/
theorem truncate_terminalDensity {Y E S : Type} [Fintype Y] [Fintype E] [Fintype S]
    [DecidableEq A] (P : InstrumentTree (Y × (E × S)) H A T)
    {angles : Set ℝ} {Q : ℕ} (hQ : P.RunBudget angles Q) (θ : ℝ) (hθ : θ ∈ angles) (y : Y) :
    (P.truncate Q).terminalDensity θ y = P.terminalDensity θ y := by
  have hl : (P.truncate Q).layout = P.layout := rfl
  ext i j
  simp only [terminalDensity, hl, InstrumentTree.runDensity_eq, P.truncate_runBranch Q hQ θ hθ]

/-- The complete success and conditional accuracy contract transfers on legal inputs. -/
theorem truncate_terminalAccuracy {Y E S : Type} [Fintype Y] [Fintype E] [Fintype S]
    [DecidableEq A] (P : InstrumentTree (Y × (E × S)) H A T)
    {angles : Set ℝ} {Q : ℕ} (hQ : P.RunBudget angles Q) (θ : ℝ) (hθ : θ ∈ angles)
    (target : Matrix S S ℂ) (ε : ℝ) :
    (P.truncate Q).TerminalAccuracy θ target ε ↔ P.TerminalAccuracy θ target ε := by
  unfold TerminalAccuracy
  simp only [P.truncate_terminalDensity hQ θ hθ]

/-- Truncating and reindexing in either order gives the same protocol. -/
theorem truncate_reindex {J : Type} [Fintype J] (layout : J ≃ H × A) (Q : ℕ) :
    (P.truncate Q).reindex layout = (P.reindex layout).truncate Q := rfl

end InstrumentTree

namespace FreeInstrumentSchedule

/-- The runtime cap on the schedule's actual resolved Kraus histories. -/
def RunBudget (P : FreeInstrumentSchedule I H A T) (angles : Set ℝ) (Q : ℕ) : Prop :=
  P.resolveTree.RunBudget angles Q

/-- Truncate the charged clock while retaining each original free circuit. -/
noncomputable def truncate (P : FreeInstrumentSchedule I H A T) (Q : ℕ) :
    FreeInstrumentSchedule I H A T :=
  { P with
    action := (P.resolveTree.truncate Q).action
    halted_stays := (P.resolveTree.truncate Q).halted_stays }

/-- Resolving the truncated schedule gives precisely the truncated Kraus tree. -/
theorem resolveTree_truncate (P : FreeInstrumentSchedule I H A T) (Q : ℕ) :
    (P.truncate Q).resolveTree = P.resolveTree.truncate Q := rfl

end FreeInstrumentSchedule

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
