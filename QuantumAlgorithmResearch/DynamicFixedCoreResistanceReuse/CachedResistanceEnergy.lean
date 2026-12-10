module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordCachedSolver
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ElectricalFlowOptimum

/-!

# A counted finite-word resistance readout
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Visit a weighted flow tree once to accumulate its energy. Carrying
the common ancestor offset avoids one path lookup for every leaf. -/
def readCachedEnergy : {h : ℕ} → ℤ → WeightedBlockTree h → ℤ × ℕ
  | _, offset, .leaf r f => ((r : ℤ) * (f + offset) ^ 2, 1)
  | _, offset, .node _ _ tag l r =>
    let (x, xVisit) := readCachedEnergy (offset + tag) l
    let (y, yVisit) := readCachedEnergy (offset + tag) r
    (x + y, xVisit + yVisit + 1)

theorem readCachedEnergy_spec {h : ℕ} (T : WeightedBlockTree h) (offset : ℤ) :
    (readCachedEnergy offset T).1 = ∑ a : BlockLeaf h, ((T.cellAt a).1 : ℤ) *
      (cachedCellFlow T a + offset) ^ 2 ∧
    (readCachedEnergy offset T).2 + 1 = 2 ^ (h + 1) := by
  induction T generalizing offset with
  | leaf r f =>
    refine ⟨?_, rfl⟩
    change (r : ℤ) * (f + offset) ^ 2 = ∑ _ : BlockLeaf 0, (r : ℤ) * (f + offset) ^ 2
    simp
  | @node h total moment tag l r ihl ihr =>
    obtain ⟨hl, hcl⟩ := ihl (offset + tag)
    obtain ⟨hr, hcr⟩ := ihr (offset + tag)
    constructor
    · rw [sum_blockLeaves]
      simp only [readCachedEnergy, hl, hr, WeightedBlockTree.cellAt, cachedCellFlow,
        Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true]
      simp only [add_assoc, add_comm tag offset]
    · change (readCachedEnergy (offset + tag) l).2 + (readCachedEnergy (offset + tag) r).2 + 1 + 1 = _
      rw [pow_succ (2 : ℕ) (h + 1)]
      omega

/-- The ordinary cached solver and the energy scan consume one common
flow state. The returned work includes both the solving and reading
visits, and the returned tape fragments are the actual consumed words. -/
def estimateCachedResistance {h m b : ℕ} (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (T : WeightedBlockTree h) (steps : ℕ)
    (tapes : Fin steps → List (BitVec b)) : (ℤ × ℕ) × List (List (BitVec b)) :=
  let solver := executeWordCachedSolver table scores T steps tapes
  let readout := readCachedEnergy 0 solver.1.1
  ((readout.1, solver.1.2 + readout.2), solver.2)

/-- The literal finite-rejection solver with its counted energy scan
approximates the optimum resistance. The right hand side uses neither
the observed failure rate nor a postselected sequence of tickets. -/
theorem estimateCachedResistance_relative {h m b d : ℕ} {V : Type} (G : IntegerCycles (BlockLeaf h) V m)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (opt : BlockLeaf h → ℝ)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (table : Vector (CachedBlockCycle h) m) (hNorm : cycleTableMatches T table)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (scores : ScoreTree (Fin m)) (hC : scores.consistent) (hTot : scores.total = G.scores.sum)
    (hScore : ∀ f, scores.weighted f = ∑ i, (G.score i : ℝ) * f (some i))
    (hWidth : scores.total ≤ 2 ^ b)
    (hFeas : G.divergence (decodeFlow scale (cachedCellFlow T)) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0)
    (hR : 0 < flowEnergy G.weight opt) (steps : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let Ω := Fin d → Fin (2 ^ b)
    let reject : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
    let rate := 1 - (1 - reject ^ d) / (G.scores.sum : ℝ)
    seedChance (fun seed : Fin steps → Ω =>
      let tapes j := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed j i)
      |((estimateCachedResistance table scores T steps tapes).1.1 : ℝ) / (scale : ℝ) ^ 2 -
        flowEnergy G.weight opt| > ε * flowEnergy G.weight opt) ≤
        (rate ^ steps * G.gap scale opt (cachedCellFlow T) + (steps : ℝ) * G.rounding scale) /
          (ε * flowEnergy G.weight opt) := by
  let Ω := Fin d → Fin (2 ^ b)
  let tape (o : Ω) := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (o i)
  let out (seed : Fin steps → Ω) := (executeWordCachedSolver table scores T steps (tape ∘ seed)).1.1
  let B := ∑ i : Fin m, table[i].blocks.length
  have hLen (i : Fin m) : table[i].blocks.length ≤ B :=
    single_le_sum (f := fun j : Fin m => table[j].blocks.length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hGap (seed : Fin steps → Ω) : 0 ≤ G.gap scale opt (cachedCellFlow (out seed)) :=
    flowEnergy_nonneg _ _ (fun _ => Nat.cast_nonneg _)
  have hRead (seed : Fin steps → Ω) :
      |((estimateCachedResistance table scores T steps (tape ∘ seed)).1.1 : ℝ) / (scale : ℝ) ^ 2 -
        flowEnergy G.weight opt| = G.gap scale opt (cachedCellFlow (out seed)) := by
    obtain ⟨_, hWeights, hDemand, _, _⟩ := executeWordCachedSolver_invariant G table scores T hT hNorm hRes hDir
      B d hLen scale steps (tape ∘ seed) (fun i => by simp [tape])
    have hZ : G.divergence (decodeFlow scale (cachedCellFlow (out seed)) - opt) = 0 := by
      change G.divergence (decodeFlow scale (cachedCellFlow
        (executeWordCachedSolver table scores T steps (tape ∘ seed)).1.1) - opt) = 0
      rw [map_sub, hDemand, hFeas, sub_self]
    change |((readCachedEnergy 0 (out seed)).1 : ℝ) / (scale : ℝ) ^ 2 - flowEnergy G.weight opt| = _
    rw [(readCachedEnergy_spec (out seed) 0).1]
    have hN : (∑ a, ((out seed).cellAt a).1 * (cachedCellFlow (out seed) a + 0) ^ 2 : ℤ) =
        G.readoutNumerator (cachedCellFlow (out seed)) := by
      simp only [IntegerCycles.readoutNumerator, add_zero, show ∀ a, ((out seed).cellAt a).1 = G.resistance a from hWeights]
    rw [hN, G.readout_refines, flow_gap_eq _ _ _ (hOpt _ hZ)]
    exact abs_of_nonneg (hGap seed)
  change seedChance (fun seed : Fin steps → Ω =>
    |((estimateCachedResistance table scores T steps (tape ∘ seed)).1.1 : ℝ) / (scale : ℝ) ^ 2 -
      flowEnergy G.weight opt| > ε * flowEnergy G.weight opt) ≤ _
  simp_rw [hRead]
  refine (seedChance_mono (fun _ h => h.le)).trans ((seedChance_ge _ hGap _ (by positivity)).trans ?_)
  exact div_le_div_of_nonneg_right
    (executeWordCachedSolver_gap G hm scale hs opt T hT table hNorm hRes hDir scores hC hTot hScore
      hWidth hFeas hOpt steps) (by positivity)

/-- Install signed intervals and integer ticket scores, run the addressed
correction loop and only then read the resulting flow energy. -/
def installEstimateCachedResistance {h m b : ℕ} (T : WeightedBlockTree h)
    (paths : Vector (List SignedInterval) m) (chordR : Vector ℕ m) (height steps : ℕ)
    (tapes : Fin steps → List (BitVec b)) : (ℤ × ℕ) × List (List (BitVec b)) :=
  let cache := installCycleTable T m (fun i => paths[i])
  let sampler := installCycleSampler cache.1 chordR height
  let result := estimateCachedResistance cache.1 sampler.1 T steps tapes
  ((result.1.1, cache.2 + sampler.2 + result.1.2), result.2)

/-- The preparation, correction, and energy reads are charged by the
same execution. The static number of records per interval and the
actual consumed words give independent bounds on its two memory tables. -/
theorem installEstimateCachedResistance_resources {h m b : ℕ} {V : Type}
    (G : IntegerCycles (BlockLeaf h) V m) (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Vector (List SignedInterval) m) (chordR : Vector ℕ m)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDirection : ∀ i : Fin m, ∀ a, intervalDirection paths[i] (leafOffset false a) = G.cycle i a)
    (hChord : ∀ i : Fin m, chordR[i] = G.resistance (G.chord i))
    (B height : ℕ) (hCap : m ≤ 2 ^ height) (hB : ∀ i : Fin m, paths[i].length ≤ B)
    (hDis : ∀ i : Fin m, paths[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)
    (steps D : ℕ) (tapes : Fin steps → List (BitVec b)) (hTape : ∀ i, (tapes i).length ≤ D) :
    let run := installEstimateCachedResistance T paths chordR height steps tapes
    let B' := 2 * (h + 1) * B
    run.1.2 ≤
      m * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) +
      6 * 2 ^ height + steps * (2 * height + 1 + 2 * (h + 1) * B' + 3) + 2 ^ (h + 1) ∧
    (run.2.map List.length).sum ≤ steps * D ∧
    cycleCacheCells (installCycleTable T m (fun i => paths[i])).1 ≤ m * (2 + (h + 3) * B') := by
  let cache := installCycleTable T m (fun i => paths[i])
  let sampler := installCycleSampler cache.1 chordR height
  let run := executeWordCachedSolver cache.1 sampler.1 T steps tapes
  obtain ⟨hNorm, hLen⟩ := installedCycleTable_matches T hT (fun i => paths[i]) B hB hDis
  obtain ⟨hAt, hPrep⟩ := installCycleTable_spec T hT (fun i => paths[i]) B hB hDis
  have hDir (i : Fin m) : WeightedBlockTree.blockDirection cache.1[i].blocks = G.cycle i := by
    funext a
    have hEntry := hAt i
    change cache.1[i] = _ at hEntry
    rw [hEntry, (cacheIntervalCycle_spec T hT paths[i] (hDis i)).1 a, hDirection i a]
  obtain ⟨_, _, hHeight, _, hSampler, _⟩ :=
    installCycleSampler_law G cache.1 chordR T hNorm hRes hDir hChord hCap
  obtain ⟨_, _, _, hWork, hWords⟩ := executeWordCachedSolver_invariant G cache.1 sampler.1 T hT
    hNorm hRes hDir (2 * (h + 1) * B) D hLen 1 steps tapes hTape
  have hRead := (readCachedEnergy_spec run.1.1 0).2
  have hStore := installedCycleTable_cells T hT (fun i => paths[i]) B hB hDis
  refine ⟨?_, hWords, hStore⟩
  change cache.2 + sampler.2 + (run.1.2 + (readCachedEnergy 0 run.1.1).2) ≤ _
  change cache.2 ≤ _ at hPrep
  change sampler.2 + 4 = _ at hSampler
  change sampler.1.height = height at hHeight
  change run.1.2 ≤ steps * (2 * sampler.1.height + 1 + 2 * (h + 1) * (2 * (h + 1) * B) + 3) at hWork
  rw [hHeight] at hWork
  omega

/-- The optimum flow, the integer sampling distribution and the rounding
loss are determined from the submitted cycle layout and the actual start.
The resulting tail compares the physical energy readout to the Thomson
resistance of the dipole. -/
theorem installEstimateCachedResistance_dipole {h m b d : ℕ} {V : Type} [DecidableEq V]
    (G : IntegerCycles (BlockLeaf h) V m) (hm : 0 < m)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Vector (List SignedInterval) m) (chordR : Vector ℕ m)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDirection : ∀ i : Fin m, ∀ a, intervalDirection paths[i] (leafOffset false a) = G.cycle i a)
    (hChord : ∀ i : Fin m, chordR[i] = G.resistance (G.chord i))
    (B height : ℕ) (hCap : m ≤ 2 ^ height) (hB : ∀ i : Fin m, paths[i].length ≤ B)
    (hDis : ∀ i : Fin m, paths[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)
    (hWidth : G.scores.sum ≤ 2 ^ b) (scale : ℕ) (hs : 0 < scale) (s t : V) (hst : s ≠ t)
    (hDemand : G.divergence (decodeFlow scale (cachedCellFlow T)) = Pi.single s 1 - Pi.single t 1)
    (steps : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let R := flowResistance G.divergence G.weight (Pi.single s 1 - Pi.single t 1)
    let total := G.scores.sum
    let reject : ℝ := ((2 ^ b - (2 ^ b / total) * total : ℕ) : ℝ) / (2 ^ b : ℝ)
    let rate := 1 - (1 - reject ^ d) / (total : ℝ)
    seedChance (fun seed : Fin steps → (Fin d → Fin (2 ^ b)) =>
      let tapes j := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed j i)
      |((installEstimateCachedResistance T paths chordR height steps tapes).1.1 : ℝ) / (scale : ℝ) ^ 2 - R| >
        ε * R) ≤
      (rate ^ steps * flowEnergy G.weight (decodeFlow scale (cachedCellFlow T)) +
        (steps : ℝ) * G.rounding scale) / (ε * R) := by
  let cache := installCycleTable T m (fun i => paths[i])
  let sampler := (installCycleSampler cache.1 chordR height).1
  let start := decodeFlow scale (cachedCellFlow T)
  obtain ⟨hNorm, _⟩ := installedCycleTable_matches T hT (fun i => paths[i]) B hB hDis
  have hAt := (installCycleTable_spec T hT (fun i => paths[i]) B hB hDis).1
  have hDir (i : Fin m) : WeightedBlockTree.blockDirection cache.1[i].blocks = G.cycle i := by
    funext a
    have hRow : cache.1[i] = (cacheIntervalCycle T paths[i]).1 := hAt i
    rw [hRow, (cacheIntervalCycle_spec T hT paths[i] (hDis i)).1 a, hDirection i a]
  obtain ⟨hCons, hTotal, _, _, _, hScores⟩ :=
    installCycleSampler_law G cache.1 chordR T hNorm hRes hDir hChord hCap
  have hE (a : BlockLeaf h) : 0 < G.weight a := by
    change (0 : ℝ) < (G.resistance a : ℝ)
    exact_mod_cast G.positive a
  obtain ⟨opt, hD, hOrth⟩ := electricalFlow_exists G.divergence G.weight start fun a => (hE a).le
  have hMatch := hD.trans hDemand
  have hOptPos := dipole_energy_pos G.divergence G.weight opt hE s t hst hMatch
  have hR : flowResistance G.divergence G.weight (Pi.single s 1 - Pi.single t 1) = flowEnergy G.weight opt := by
    rw [← hMatch]
    exact flowResistance_eq G.divergence G.weight opt (fun a => (hE a).le) hOrth
  have hStart := estimateCachedResistance_relative (d := d) G hm scale hs opt T hT cache.1 hNorm hRes hDir
    sampler hCons hTotal hScores (hTotal ▸ hWidth) hD.symm hOrth hOptPos steps ε hε
  change sampler.total = G.scores.sum at hTotal
  dsimp only at hStart
  rw [hTotal] at hStart
  dsimp only
  rw [hR]
  refine hStart.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hz : G.divergence (start - opt) = 0 := by rw [map_sub, hD, sub_self]
  have hGap : G.gap scale opt (cachedCellFlow T) ≤ flowEnergy G.weight start := by
    change flowEnergy G.weight (start - opt) ≤ _
    rw [← flow_gap_eq _ _ _ (hOrth _ hz)]
    exact sub_le_self _ hOptPos.le
  let count := G.scores.sum
  let r : ℝ := ((2 ^ b - (2 ^ b / count) * count : ℕ) : ℝ) / (2 ^ b : ℝ)
  have hRej : r ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.sub_le _ _
  have hρ : 0 ≤ 1 - (1 - r ^ d) / (count : ℝ) := by
    apply sub_nonneg.mpr
    have hC : (1 : ℝ) ≤ count := by exact_mod_cast G.sum_scores_pos hm
    exact (div_le_one (by positivity)).mpr ((sub_le_self _ (by positivity)).trans hC)
  exact add_le_add (mul_le_mul_of_nonneg_left hGap (pow_nonneg hρ _)) le_rfl

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
