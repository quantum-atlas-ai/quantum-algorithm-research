module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ThreeSolveReadout
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TreeVoltageReadout
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedSpectralSampling

/-!

# Accuracy of the voltage words of the actual cached correction
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Decode the vertex words read by the three-solve program. An exact
signed-width condition permits direct comparison with the proof flow. -/
theorem readTreeWords_treeVoltage {h n q depth : ℕ}
    (root : RootedEdgeTree (Fin n) (BlockLeaf h) depth) (tree : WeightedBlockTree h)
    (consistent : tree.consistent) (paths : Fin n → List (BlockAddress h × ℤ))
    (direction : ∀ v a, WeightedBlockTree.blockDirection (paths v) a = root.path v a)
    (r : BlockLeaf h → ℕ) (weights : ∀ a, (tree.cellAt a).1 = r a)
    (scale : ℕ)
    (lower : ∀ v, -((2 : ℤ) ^ q) ≤ (tree.readCycleBlocks (paths v)).1)
    (upper : ∀ v, (tree.readCycleBlocks (paths v)).1 < (2 : ℤ) ^ q) :
    (fun v : Fin n => ((readTreeWords (q := q + 1) tree n paths).1[v].toInt : ℝ) / scale) =
      root.treeVoltage (fun a => (r a : ℝ)) (decodeFlow scale (cachedCellFlow tree)) := by
  funext v
  rw [readTreeWords_noWrap tree consistent paths v (lower v) (upper v)]
  rw [(tree.readCycleBlocks_spec consistent (paths v)).1]
  rw [← root.voltageNumerator_refines r (cachedCellFlow tree) scale v]
  simp only [RootedEdgeTree.voltageNumerator, cachedCellFlow, weights, direction]

/-- On the same finite word tapes as the executed solver, squared
voltage error is bounded by the actual flow-gap estimate times the
stretch of the rooted tree. The demand may be arbitrary and signed. -/
theorem cachedVoltage_failure {h m n b cap q depth : ℕ}
    (root : RootedEdgeTree (Fin n) (BlockLeaf h) depth) (G : IntegerCycles (BlockLeaf h) (Fin n) m)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (opt : BlockLeaf h → ℝ)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (cycles : Vector (CachedBlockCycle h) m) (paths : Fin n → List (BlockAddress h × ℤ))
    (hNorm : cycleTableMatches T cycles) (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection cycles[i].blocks = G.cycle i)
    (pathDir : ∀ v a, WeightedBlockTree.blockDirection (paths v) a = root.path v a)
    (scores : ScoreTree (Fin m)) (hC : scores.consistent) (hTot : scores.total = G.scores.sum)
    (hScore : ∀ f, scores.weighted f = ∑ i, (G.score i : ℝ) * f (some i))
    (hWidth : scores.total ≤ 2 ^ b)
    (hFeas : G.divergence (decodeFlow scale (cachedCellFlow T)) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0)
    (steps : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let Ω := Fin cap → Fin (2 ^ b)
    let flow (seed : Fin steps → Ω) :=
      (executeWordCachedSolver cycles scores T steps (IndexedPivotGraph.sampleTape ∘ seed)).1.1
    let observe (seed : Fin steps → Ω) v :=
      ((readTreeWords (q := q + 1) (flow seed) n paths).1[v].toInt : ℝ) / scale
    (∀ seed v, -((2 : ℤ) ^ q) ≤ ((flow seed).readCycleBlocks (paths v)).1 ∧
      ((flow seed).readCycleBlocks (paths v)).1 < (2 : ℤ) ^ q) →
    let reject : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
    let rate := 1 - (1 - reject ^ cap) / (G.scores.sum : ℝ)
    seedChance (fun seed => ε ≤ root.inverseEdgeEnergy G.weight
      (observe seed - root.treeVoltage G.weight opt)) ≤
      root.treeTotalStretch G.weight *
        (rate ^ steps * G.gap scale opt (cachedCellFlow T) + (steps : ℝ) * G.rounding scale) / ε := by
  let Ω := Fin cap → Fin (2 ^ b)
  let flow (seed : Fin steps → Ω) :=
    (executeWordCachedSolver cycles scores T steps (IndexedPivotGraph.sampleTape ∘ seed)).1.1
  let err (seed : Fin steps → Ω) := root.inverseEdgeEnergy G.weight
    (root.treeVoltage G.weight (decodeFlow scale (cachedCellFlow (flow seed))) - root.treeVoltage G.weight opt)
  let stretch := root.treeTotalStretch G.weight
  have positive (a : BlockLeaf h) : 0 < G.weight a := by
    change (0 : ℝ) < (G.resistance a : ℝ)
    exact_mod_cast G.positive a
  have nonnegative (seed : Fin steps → Ω) : 0 ≤ err seed :=
    sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (positive e).le
  have stretchNonnegative : 0 ≤ stretch :=
    sum_nonneg fun e _ => div_nonneg (flowEnergy_nonneg _ _ (fun a => (positive a).le)) (positive e).le
  dsimp only
  intro noWrap
  have observe (seed : Fin steps → Ω) :
      (fun v : Fin n => ((readTreeWords (q := q + 1) (flow seed) n paths).1[v].toInt : ℝ) / scale) =
        root.treeVoltage G.weight (decodeFlow scale (cachedCellFlow (flow seed))) := by
    let B := ∑ i : Fin m, cycles[i].blocks.length
    have hLen (i : Fin m) : cycles[i].blocks.length ≤ B :=
      single_le_sum (f := fun j : Fin m => cycles[j].blocks.length) (fun _ _ => Nat.zero_le _) (mem_univ i)
    obtain ⟨consistent, weights, _, _, _⟩ := executeWordCachedSolver_invariant G cycles scores T hT hNorm
      hRes hDir B cap hLen scale steps (IndexedPivotGraph.sampleTape ∘ seed)
      (fun j => by simp [IndexedPivotGraph.sampleTape])
    exact readTreeWords_treeVoltage root (flow seed) consistent paths pathDir G.resistance weights scale
      (fun v => (noWrap seed v).1) (fun v => (noWrap seed v).2)
  let read (seed : Fin steps → Ω) (v : Fin n) :=
    ((readTreeWords (q := q + 1) (flow seed) n paths).1[v].toInt : ℝ) / scale
  have readEq : (fun seed : Fin steps → Ω => ε ≤ root.inverseEdgeEnergy G.weight
      (read seed - root.treeVoltage G.weight opt)) = (fun seed => ε ≤ err seed) := by
    funext seed
    dsimp only [read, err]
    rw [observe seed]
  change seedChance (fun seed : Fin steps → Ω => ε ≤ root.inverseEdgeEnergy G.weight
    (read seed - root.treeVoltage G.weight opt)) ≤ _
  rw [readEq]
  apply (seedChance_ge err nonnegative ε hε).trans
  apply div_le_div_of_nonneg_right _ hε.le
  have hErr (seed : Fin steps → Ω) : err seed ≤ stretch * G.gap scale opt (cachedCellFlow (flow seed)) := by
    dsimp only [err]
    rw [← root.treeVoltage_sub, mul_comm]
    exact root.treeVoltage_energy_bound G.weight _ positive
  refine (seedMean_mono hErr).trans ?_
  rw [seedMean_mul]
  apply mul_le_mul_of_nonneg_left _ stretchNonnegative
  exact executeWordCachedSolver_gap G hm scale hs opt T hT cycles hNorm hRes hDir scores hC hTot hScore
    hWidth hFeas hOpt steps

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
