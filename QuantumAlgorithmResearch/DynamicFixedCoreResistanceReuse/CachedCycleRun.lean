module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntervalCycleCache
public import Init.Data.Vector.Lemmas

/-!

# Execute addressed corrections from an installed cycle table
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open scoped BigOperators

@[expose] public section

/-- Build the materialized cache by reading one path per cycle and
return the visits performed by that same allocation loop. -/
noncomputable def installCycleTable {h : ℕ} (T : WeightedBlockTree h) :
    (m : ℕ) → (Fin m → List SignedInterval) → Vector (CachedBlockCycle h) m × ℕ
  | 0, _ => (#v[], 0)
  | m + 1, paths =>
    let (prior, visits) := installCycleTable T m (fun i => paths i.castSucc)
    let (row, count) := cacheIntervalCycle T (paths (Fin.last m))
    (prior.push row, visits + count + 2)


/-- Install cache rows by direct indices into the original path table. -/
def installCycleTableIndexed {h : ℕ} (T : WeightedBlockTree h)
    (m : ℕ) (paths : Fin m → List SignedInterval) : Vector (CachedBlockCycle h) m × ℕ :=
  foldIndexed (α := fun n => Vector (CachedBlockCycle h) n × ℕ)
    (#v[], 0) fun i (prior, visits) =>
      let (row, count) := cacheIntervalCycle T (paths i)
      (prior.push row, visits + count + 2)

/-- The fixed-index installer builds exactly the reference table. -/
@[csimp] theorem installCycleTable_eq_indexed : @installCycleTable = @installCycleTableIndexed := by
  funext h T m paths
  induction m with
  | zero => rfl
  | succ m ih =>
    have hPrefix := ih (fun i => paths i.castSucc)
    unfold installCycleTableIndexed at hPrefix ⊢
    simp only [installCycleTable, foldIndexed_succ]
    rw [hPrefix]
    rfl

/-- Each directly addressed cycle is the result of compiling its signed
intervals. The stated bound is uniform in the supplied path family. -/
theorem installCycleTable_spec {h m : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Fin m → List SignedInterval) (B : ℕ) (hLen : ∀ i, (paths i).length ≤ B)
    (hDisjoint : ∀ i, (paths i).Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j) :
    let installed := installCycleTable T m paths
    (∀ i : Fin m, installed.1[i] = (cacheIntervalCycle T (paths i)).1) ∧
      installed.2 ≤ m * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) := by
  induction m with
  | zero => exact ⟨fun i => i.elim0, by simp [installCycleTable]⟩
  | succ m ih =>
    let prior (i : Fin m) := paths i.castSucc
    let s := Fin.last m
    let row := cacheIntervalCycle T (paths s)
    obtain ⟨hPrior, hVisits⟩ := ih prior (fun i => hLen i.castSucc) (fun i => hDisjoint i.castSucc)
    have hCount := (cacheIntervalCycle_spec T hT (paths s) (hDisjoint s)).2.2.2
    have hRow := hCount.trans (Nat.mul_le_mul_left _ (hLen s))
    refine ⟨fun i => ?_, ?_⟩
    · change ((installCycleTable T m prior).1.push row.1)[i.val] = _
      by_cases hi : i.val < m
      · rw [Vector.getElem_push_lt hi]
        have hAddr : Fin.castSucc (⟨i.val, hi⟩ : Fin m) = i := Fin.ext rfl
        exact (hPrior ⟨i.val, hi⟩).trans (by change (cacheIntervalCycle T (paths _)).1 = _; rw [hAddr])
      · have hEnd : i = s := Fin.ext (by have hi' := i.isLt; dsimp [s]; omega)
        subst i
        change ((installCycleTable T m prior).1.push row.1)[m] = _
        rw [Vector.getElem_push_eq]
    · change (installCycleTable T m prior).2 + row.2 + 2 ≤ _
      change row.2 ≤ _ at hRow
      rw [Nat.succ_mul]
      exact Nat.add_le_add hVisits (Nat.add_le_add_right hRow 2) |>.trans_eq (by ac_rfl)

/-- The computed cache norm depends on the resistance weights and the
signed cycle direction. It is valid for any other flow on the same
weighted coordinates. -/
def cycleTableMatches {h m : ℕ} (T : WeightedBlockTree h) (table : Vector (CachedBlockCycle h) m) : Prop :=
  ∀ i : Fin m, table[i].denominator = ∑ a : BlockLeaf h, ((T.cellAt a).1 : ℤ) *
    WeightedBlockTree.blockDirection table[i].blocks a ^ 2

theorem installedCycleTable_matches {h m : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Fin m → List SignedInterval) (B : ℕ) (hLen : ∀ i, (paths i).length ≤ B)
    (hDisjoint : ∀ i, (paths i).Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j) :
    let table := (installCycleTable T m paths).1
    cycleTableMatches T table ∧ ∀ i : Fin m, table[i].blocks.length ≤ 2 * (h + 1) * B := by
  have hEntry := (installCycleTable_spec T hT paths B hLen hDisjoint).1
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [hEntry i]
    exact (cacheIntervalCycle_spec T hT (paths i) (hDisjoint i)).2.1
  · rw [hEntry i]
    exact (cacheIntervalCycle_spec T hT (paths i) (hDisjoint i)).2.2.1.trans
      (Nat.mul_le_mul_left _ (hLen i))

/-- Count the stored cache payload by its actual records. Include the
vector reference and norm, then each signed list cell and its addressed
block constructors. This measures persistent storage of the cache. -/
def cycleCacheCells {h m : ℕ} (table : Vector (CachedBlockCycle h) m) : ℕ :=
  ∑ i : Fin m, (2 + (table[i].blocks.map fun b => b.1.depth + 3).sum)

theorem installedCycleTable_cells {h m : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Fin m → List SignedInterval) (B : ℕ) (hLen : ∀ i, (paths i).length ≤ B)
    (hDisjoint : ∀ i, (paths i).Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j) :
    cycleCacheCells (installCycleTable T m paths).1 ≤ m * (2 + (h + 3) * (2 * (h + 1) * B)) := by
  have hRow (bs : List (BlockAddress h × ℤ)) :
      (bs.map fun b => b.1.depth + 3).sum ≤ (h + 3) * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have hDepth := b.1.depth_le
      omega
  let installed := (installCycleTable T m paths).1
  have hBound := (installedCycleTable_matches T hT paths B hLen hDisjoint).2
  unfold cycleCacheCells
  calc
    _ ≤ ∑ _ : Fin m, (2 + (h + 3) * (2 * (h + 1) * B)) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_left ((hRow installed[i].blocks).trans
        (Nat.mul_le_mul_left _ (hBound i))) 2
    _ = _ := by simp [Nat.mul_comm]

/-- Run corrections using actual addressed cache reads. Each step
charges the read, integer division, and the executed block traversals. -/
def solveCachedCycles {h m : ℕ} (table : Vector (CachedBlockCycle h) m) :
    List (Fin m) → WeightedBlockTree h → WeightedBlockTree h × ℕ
  | [], T => (T, 0)
  | i :: is, T =>
    let row := table[i]
    let (next, current) := T.executeBlockCorrection row.blocks row.denominator
    let (final, later) := solveCachedCycles table is next
    (final, current + later + 2)

/-- Dense transcript of the same correction schedule, used for
refinement and convergence statements. -/
def denseCachedCycles {h m : ℕ} (table : Vector (CachedBlockCycle h) m) (r : BlockLeaf h → ℕ) :
    List (Fin m) → (BlockLeaf h → ℤ) → BlockLeaf h → ℤ
  | [], f => f
  | i :: is, f => denseCachedCycles table r is
      (stepIntegerCycle r f (WeightedBlockTree.blockDirection table[i].blocks))

/-- Every cache lookup and block update comes from the executed
schedule. The implementation preserves the weighted coordinates and
implements the dense correction transcript. -/
theorem solveCachedCycles_spec {h m : ℕ} (table : Vector (CachedBlockCycle h) m)
    (tickets : List (Fin m)) (T : WeightedBlockTree h) (hT : T.consistent)
    (hCache : cycleTableMatches T table) (B : ℕ) (hLen : ∀ i : Fin m, table[i].blocks.length ≤ B) :
    let out := solveCachedCycles table tickets T
    out.1.consistent ∧
    (∀ a, (out.1.cellAt a).1 = (T.cellAt a).1 ∧
      (out.1.cellAt a).2 = denseCachedCycles table (fun a => (T.cellAt a).1) tickets
        (fun a => (T.cellAt a).2) a) ∧
    out.2 ≤ (2 * (h + 1) * B + 2) * tickets.length := by
  induction tickets generalizing T with
  | nil => exact ⟨hT, fun _ => ⟨rfl, rfl⟩, by simp [solveCachedCycles]⟩
  | cons i is ih =>
    let step := T.executeBlockCorrection table[i].blocks table[i].denominator
    obtain ⟨hNext, hVisit, hCells⟩ := T.executeBlockCorrection_spec hT table[i].blocks table[i].denominator (hCache i)
    have hRes : (fun a => (step.1.cellAt a).1) = fun a => (T.cellAt a).1 :=
      funext fun a => (hCells a).1
    have hFlow : (fun a => (step.1.cellAt a).2) = stepIntegerCycle (fun a => (T.cellAt a).1)
        (fun a => (T.cellAt a).2) (WeightedBlockTree.blockDirection table[i].blocks) :=
      funext fun a => (hCells a).2
    have hStill : cycleTableMatches step.1 table := by
      intro j
      have hEq (a : BlockLeaf h) := congrFun hRes a
      simpa only [hEq] using hCache j
    obtain ⟨hCons, hRefines, hCount⟩ := ih step.1 hNext hStill
    refine ⟨hCons, fun a => ?_, ?_⟩
    · have hh := hRefines a
      rw [hRes, hFlow] at hh
      exact ⟨hh.1.trans (hCells a).1, hh.2⟩
    · have hStep := hVisit.trans (Nat.mul_le_mul_left _ (hLen i))
      change step.2 + (solveCachedCycles table is step.1).2 + 2 ≤ _
      change step.2 ≤ _ at hStep
      rw [List.length_cons, Nat.mul_succ]
      omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
