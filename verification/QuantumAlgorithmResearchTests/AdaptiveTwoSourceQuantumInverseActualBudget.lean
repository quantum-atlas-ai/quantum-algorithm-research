module

import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.ActualLowerBound

open QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
open scoped BigOperators

/-- A free schedule that is accurate on both classes obeys the bounds for the larger
of its class-specific runtime caps, and even for its smooth-class cap alone. -/
theorem freeSchedule_run_query_regression (Cfine Crough : ℝ) (hf : 0 ≤ Cfine) (hr : 0 ≤ Crough) :
    ∃ R ≥ 1, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (m : ℕ) (hm : 0 < m), (1 / 2 : ℝ) ^ (m - 1) ≤ ρ ^ 2 →
        ∃ tail : Fin m, 0 < tail.val ∧
          ∀ {I : Type} [Fintype I] {T : ℕ}
            (P : FreeInstrumentSchedule I (Fin 3 × Fin 2) (Fin 4 × Fin m) T)
            (Qfine Qrough : ℕ),
            P.RunBudget (dyadicInputAngles ⟨0, hm⟩ tail 1 (ρ ^ 3)) Qfine →
            DyadicInstrumentAccuracy ⟨0, hm⟩ tail ρ Cfine Crough
              (P.resolveTree.reindex recordLayout) →
            (P.RunBudget (dyadicInputAngles ⟨0, hm⟩ tail (1 / 4) (ρ ^ 3)) Qrough →
              1 / (192 * (R + 1)) < (max Qfine Qrough : ℕ) * ρ ^ 3 ∧
              1 / (128 * R) ≤ (max Qfine Qrough : ℕ) * ρ ^ 2) ∧
            (1 / (192 * (R + 1)) < (Qfine : ℝ) * ρ ^ 3 ∧
              1 / (128 * R) ≤ (Qfine : ℝ) * ρ ^ 2) := by
  obtain ⟨R, hR, r, hr, hBounds⟩ := dyadic_recorded_run_query_lower Cfine Crough hf hr
  refine ⟨R, hR, r, hr, ?_⟩
  intro ρ hρ hs m hm hSpectrum
  obtain ⟨tail, ht, hb⟩ := hBounds ρ hρ hs m hm hSpectrum
  refine ⟨tail, ht, ?_⟩
  intro I _ T P Qfine Qrough hFine hAccuracy
  exact ⟨fun hRough => (hb P.resolveTree (max Qfine Qrough) hAccuracy).1
    (P.resolveTree.runBudget_union_max hFine hRough),
    (hb P.resolveTree Qfine hAccuracy).2 hFine⟩

namespace PhantomBudgetRegression

/-- Astra's padding example: a second history makes real calls but starts at zero amplitude. -/
private noncomputable def phantom (N : ℕ) : InstrumentTree (Bool × Fin 2) Bool (Fin 2) N where
  layout := Equiv.refl _
  initial := EuclideanSpace.single (false, 0) 1
  initial_bound := by simp [PiLp.norm_single]
  live := fun _ => Finset.univ
  initial_live := by simp
  oracle := rotationGenerator 0 1
  oracle_skew := rotationGenerator_skew _ _
  oracle_contracts := rotationGenerator_norm (by decide)
  action := fun _ b => if b then .forward else .halted
  parent := fun _ b => b
  parent_live := by simp
  kraus := fun _ _ => 1
  complete := by
    intro i h hh ψ
    have he : (Finset.univ.filter (fun j : Bool => j = h)) = {h} := by ext j; simp
    rw [he]; simp
  halted_stays := by intro i hn j hj; cases j <;> simp

/-- The live terminal of the padded history incurs one structural charge in each layer. -/
private theorem phantom_budget (N : ℕ) : (phantom N).hardBudget = N := by
  have path (n : ℕ) (hn : n ≤ N) : (phantom N).pathCharge n true = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : n < N := hn
      simpa [InstrumentTree.pathCharge, h, phantom,OracleAction.charge] using ih (Nat.le_of_lt h)
  apply le_antisymm
  · rw [← InstrumentTree.chargedLayers_eq_hardBudget]; exact InstrumentTree.chargedLayers_le _ _
  · have hp := (phantom N).pathCharge_le_hardBudget N le_rfl true (Finset.mem_univ _)
    rwa [path N le_rfl] at hp

/-- The padded history stays at zero amplitude for every angle and depth. -/
private theorem phantom_unreachable (N : ℕ) (θ : ℝ) (n : ℕ) : (phantom N).runBranch θ n true = 0 := by
  induction n with
  | zero =>
    ext a
    simp [InstrumentTree.runBranch, historySlice, phantom, EuclideanSpace.single]
  | succ n ih =>
    by_cases h : n < N
    · simpa [InstrumentTree.runBranch, h, phantom, OracleAction.generator] using congrArg
        (fun v : Amplitudes (Fin 2) => NormedSpace.exp (θ • rotationGenerator 0 1) v) ih
    · simpa [InstrumentTree.runBranch, h] using ih

/-- The original history stays halted at every depth. -/
private theorem phantom_free (N : ℕ) (n : ℕ) : (phantom N).pathCharge n false = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < N <;> simpa [InstrumentTree.pathCharge, h, phantom,OracleAction.charge] using ih

/-- The same padding has identity free segments in the scheduled representation. -/
private noncomputable def phantomSchedule (N : ℕ) :
    FreeInstrumentSchedule (Bool × Fin 2) Bool (Fin 2) N where
  layout := (phantom N).layout
  initial := (phantom N).initial
  initial_bound := (phantom N).initial_bound
  live := (phantom N).live
  initial_live := (phantom N).initial_live
  oracle := (phantom N).oracle
  oracle_skew := (phantom N).oracle_skew
  oracle_contracts := (phantom N).oracle_contracts
  action := (phantom N).action
  parent := (phantom N).parent
  parent_live := (phantom N).parent_live
  segment := fun _ _ => .boundary ()
  childIndex := by
    intro i h _
    refine ⟨fun _ => ⟨0, by decide⟩, fun _ => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact Subtype.ext (Finset.mem_filter.mp hj).2.symm
    · intro j
      apply Fin.ext
      have hj := j.isLt
      change j.val < 1 at hj
      change 0 = j.val
      omega
  halted_stays := (phantom N).halted_stays

/-- Resolving the free segments gives the original padded tree. -/
private theorem phantomSchedule_exact (N : ℕ) : (phantomSchedule N).resolveTree = phantom N := by
  have hk (i : Fin N) (j : Bool) : (phantomSchedule N).resolve i j = 1 := by
    let P := phantomSchedule N
    have hj : j ∈ (P.live (i.val + 1)).filter (fun u => P.parent i u = j) := by simp [P, phantomSchedule, phantom]
    have hp : j ∈ P.live i.val := Finset.mem_univ _
    have h := P.resolve_on_fiber i j hp ⟨j, hj⟩
    exact h.trans (by simp [P, phantomSchedule, FreeInstrumentTree.collapse])
  have he : (phantomSchedule N).resolve = (phantom N).kraus := funext fun i => funext fun j => hk i j
  unfold FreeInstrumentSchedule.resolveTree
  unfold phantom
  congr 1

/-- Padding the schedule by any number of calling layers leaves its least runtime
cap at zero on every set of angles, even though the structural cap grows by N. -/
private theorem phantom_runBudget (N : ℕ) (angles : Set ℝ) :
    (phantomSchedule N).RunBudget angles 0 ∧ (phantomSchedule N).resolveTree.hardBudget = N := by
  refine ⟨?_, (congrArg InstrumentTree.hardBudget (phantomSchedule_exact N)).trans (phantom_budget N)⟩
  change (phantomSchedule N).resolveTree.RunBudget angles 0
  rw [phantomSchedule_exact]
  intro θ _ b h
  cases b
  · exact ((phantom_free N N).not_gt h).elim
  · exact phantom_unreachable N θ N

/-- Each Boolean history is also its public label. -/
private def phantomRecordLayout : (Bool × (Unit × Fin 2)) ≃ Bool × Fin 2 where
  toFun x := (x.1, x.2.2)
  invFun x := (x.1, (), x.2)
  left_inv := by rintro ⟨b, ⟨⟨⟩, a⟩⟩; rfl
  right_inv := by rintro ⟨b, a⟩; rfl

/-- The padded schedule can be implemented with zero paid slots, preserving the
terminal matrix of both public records at every angle. -/
private theorem phantom_truncation (N : ℕ) :
    let P := (phantomSchedule N).resolveTree.reindex phantomRecordLayout
    let P₀ := ((phantomSchedule N).truncate 0).resolveTree.reindex phantomRecordLayout
    (P₀.compile N).slots.length = 0 ∧ ∀ θ y, P₀.terminalDensity θ y = P.terminalDensity θ y := by
  dsimp only
  rw [FreeInstrumentSchedule.resolveTree_truncate, InstrumentTree.truncate_reindex]
  let P := (phantomSchedule N).resolveTree.reindex phantomRecordLayout
  have hQ : P.RunBudget Set.univ 0 :=
    ((phantomSchedule N).resolveTree.reindex_runBudget phantomRecordLayout Set.univ 0).mpr
      (phantom_runBudget N Set.univ).1
  exact ⟨(P.truncate 0).compile_hardBudget.trans (Nat.eq_zero_of_le_zero (P.truncate_hardBudget_le 0)),
    fun θ y => P.truncate_terminalDensity hQ θ (Set.mem_univ _) y⟩

end PhantomBudgetRegression
