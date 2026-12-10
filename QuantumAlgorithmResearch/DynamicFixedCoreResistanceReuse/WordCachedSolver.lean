module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingTicketCoupling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CachedCycleRun
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntegerCycleSolver

/-!

# Finite-word random corrections on the compiled block cache
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- The solver uses the cached weighted square norm and the resistance
of the actual chord. Nothing scans dense cycle coordinates at runtime. -/
def installCycleSampler {h m : ℕ} (table : Vector (CachedBlockCycle h) m) (chordR : Vector ℕ m)
    (height : ℕ) : ScoreTree (Fin m) × ℕ :=
  ScoreTree.build
    (fun i => if hi : i < m then some (⟨i, hi⟩, table[i].denominator.toNat / chordR[i] + 1) else none)
    height 0

/-- The rounded stretch scores are literally the driving distribution
in the cached solver. -/
theorem installCycleSampler_law {h m Vh : ℕ} {V : Type}
    (G : IntegerCycles (BlockLeaf h) V m) (table : Vector (CachedBlockCycle h) m)
    (chordR : Vector ℕ m) (T : WeightedBlockTree h)
    (hNorm : cycleTableMatches T table)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (hChord : ∀ i : Fin m, chordR[i] = G.resistance (G.chord i))
    (hVh : m ≤ 2 ^ Vh) :
    let r := installCycleSampler table chordR Vh
    r.1.consistent ∧ r.1.total = G.scores.sum ∧ r.1.height = Vh ∧
      r.1.recordCount + 1 = 2 ^ (Vh + 1) ∧ r.2 + 4 = 6 * 2 ^ Vh ∧
      ∀ f, r.1.weighted f = ∑ i, (G.score i : ℝ) * f (some i) := by
  let scores := Vector.ofFn G.score
  have hD (i : Fin m) : table[i].denominator = (G.energyNat i : ℤ) := by
    rw [hNorm i, hDir i]
    simp only [hRes, IntegerCycles.energyNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Int.natCast_natAbs, sq_abs]
  have hInstall : installCycleSampler table chordR Vh = ScoreTree.install scores Vh := by
    unfold installCycleSampler ScoreTree.install
    congr 1
    funext i
    by_cases hi : i < m
    · simp only [hi, ↓reduceDIte, scores, Vector.getElem_ofFn]
      let j : Fin m := ⟨i, hi⟩
      change some (j, table[j].denominator.toNat / chordR[j] + 1) = some (j, G.score j)
      rw [hD j, hChord j, Int.toNat_natCast]
      rfl
    · simp [hi]
  rw [hInstall]
  obtain ⟨hC, hH, hCells, hCount⟩ := ScoreTree.install_shape scores Vh
  have hTotal := ScoreTree.install_total scores Vh hVh
  rw [G.sum_scores]
  refine ⟨hC, ?_, hH, hCells, hCount, fun f => ?_⟩
  · simpa [scores] using hTotal
  · simpa [scores] using ScoreTree.install_weighted scores Vh hVh f

/-- Failed random words leave the flow unchanged. In a successful draw
the selected row controls both the residual and the actual writes. -/
def executeCachedDraw {h m b : ℕ} (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (T : WeightedBlockTree h) (tape : List (BitVec b)) :
    (WeightedBlockTree h × ℕ) × List (BitVec b) :=
  let draw := drawScoreTree scores tape
  let correction := draw.1.1.elim (T, 0) (fun i =>
    let row := table[i]
    let step := T.executeBlockCorrection row.blocks row.denominator
    (step.1, step.2 + 2))
  ((correction.1, draw.1.2 + correction.2), draw.2)

def cachedCellFlow {h : ℕ} (T : WeightedBlockTree h) (a : BlockLeaf h) : ℤ :=
  (T.cellAt a).2

/-- The same word draw refines a dense coordinate update and keeps the
original resistances, even on tapes that have no accepted ticket. -/
theorem executeCachedDraw_spec {h m b : ℕ} (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (T : WeightedBlockTree h) (tape : List (BitVec b))
    (hT : T.consistent) (hTable : cycleTableMatches T table)
    (B : ℕ) (hLen : ∀ i : Fin m, table[i].blocks.length ≤ B) :
    let result := executeCachedDraw table scores T tape
    let out := result.1.1
    let choice := (drawScoreTree scores tape).1.1
    out.consistent ∧ (∀ a, (out.cellAt a).1 = (T.cellAt a).1) ∧
      cachedCellFlow out = choice.elim (cachedCellFlow T) (fun i =>
        stepIntegerCycle (fun a => (T.cellAt a).1) (cachedCellFlow T)
          (WeightedBlockTree.blockDirection table[i].blocks)) ∧
      result.1.2 ≤ 2 * scores.height + 1 + 2 * (h + 1) * B + 2 ∧ result.2 <+: tape := by
  let r := drawScoreTree scores tape
  obtain ⟨hVisits, hWords⟩ := drawScoreTree_bounds scores tape
  have hRead : r.1.2 ≤ 2 * scores.height + 1 := hVisits
  change (executeCachedDraw table scores T tape).2 <+: tape at hWords
  cases hi : r.1.1 with
  | none =>
    change _ = none at hi
    simpa only [executeCachedDraw, ← show r = drawScoreTree scores tape from rfl, hi, Option.elim_none,
      Nat.add_zero] using
      (show T.consistent ∧ (∀ a, (T.cellAt a).1 = (T.cellAt a).1) ∧ cachedCellFlow T = cachedCellFlow T ∧
        r.1.2 ≤ 2 * scores.height + 1 + 2 * (h + 1) * B + 2 ∧ r.2 <+: tape from
        ⟨hT, fun _ => rfl, rfl, by omega, hWords⟩)
  | some i =>
    have hStep := T.executeBlockCorrection_spec hT table[i].blocks table[i].denominator (hTable i)
    have hh := hStep.2.1.trans (Nat.mul_le_mul_left _ (hLen i))
    change (T.executeBlockCorrection table[i].blocks table[i].denominator).2 ≤ _ at hh
    simp only [executeCachedDraw, ← show r = drawScoreTree scores tape from rfl, hi, Option.elim_some]
    exact ⟨hStep.1, fun a => (hStep.2.2 a).1, funext fun a => (hStep.2.2 a).2, by omega, hWords⟩

/-- A fixed number of finite-word attempts per correction gives the
same expected contraction as the dense solver, with skipped draws
discounting the rate by their exact rejection probability. -/
theorem executeCachedDraw_gap {h m b d : ℕ} {V : Type} (G : IntegerCycles (BlockLeaf h) V m)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (opt : BlockLeaf h → ℝ)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (table : Vector (CachedBlockCycle h) m) (hNorm : cycleTableMatches T table)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (scores : ScoreTree (Fin m)) (hC : scores.consistent) (hTot : scores.total = G.scores.sum)
    (hScore : ∀ f, scores.weighted f = ∑ i, (G.score i : ℝ) * f (some i))
    (hWidth : scores.total ≤ 2 ^ b)
    (hFeas : G.divergence (decodeFlow scale (cachedCellFlow T)) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0) :
    let r : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedMean (fun seed : Fin d → Fin (2 ^ b) =>
      let tape := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i)
      G.gap scale opt (cachedCellFlow (executeCachedDraw table scores T tape).1.1)) ≤
      (1 - (1 - r ^ d) / (G.scores.sum : ℝ)) * G.gap scale opt (cachedCellFlow T) + G.rounding scale := by
  let f := cachedCellFlow T
  let payoff (i : Option (Fin m)) :=
    G.gap scale opt (i.elim f (fun j => stepIntegerCycle G.resistance f (G.cycle j)))
  let B := ∑ i : Fin m, table[i].blocks.length
  have hLen (i : Fin m) : table[i].blocks.length ≤ B :=
    single_le_sum (f := fun j : Fin m => table[j].blocks.length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hStep (tape : List (BitVec b)) :
      G.gap scale opt (cachedCellFlow (executeCachedDraw table scores T tape).1.1) =
        payoff (drawScoreTree scores tape).1.1 := by
    have hh := (executeCachedDraw_spec table scores T tape hT hNorm B hLen).2.2.1
    change cachedCellFlow (executeCachedDraw table scores T tape).1.1 =
      (drawScoreTree scores tape).1.1.elim f _ at hh
    rw [hh]
    unfold payoff
    simp only [hDir, show (fun a => (T.cellAt a).1) = G.resistance from funext hRes]
    rfl
  simp only [hStep]
  rw [drawScoreTree_mean scores hC (hTot ▸ G.sum_scores_pos hm) hWidth d payoff, hScore payoff]
  let r : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
  have hR0 : 0 ≤ r := by dsimp [r]; positivity
  have hR1 : r ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.sub_le _ _
  have hKeep : 0 ≤ 1 - r ^ d := sub_nonneg.mpr (pow_le_one₀ hR0 hR1)
  have hKeep₁ : 1 - r ^ d ≤ 1 := sub_le_self _ (by positivity)
  have hConverge := G.mean_iterate_gap hm scale hs f opt hFeas hOpt
  rw [G.mean_iterate] at hConverge
  change (∑ i, (G.score i : ℝ) * payoff (some i)) / (G.scores.sum : ℝ) ≤ _ at hConverge
  have hRound : 0 ≤ G.rounding scale :=
    mul_nonneg (sum_nonneg fun i _ => (G.energy_pos i).le) (sq_nonneg _)
  rw [mul_div_assoc]
  change (1 - r ^ d) * ((∑ i, (G.score i : ℝ) * payoff (some i)) / (scores.total : ℝ)) +
    r ^ d * G.gap scale opt f ≤ (1 - (1 - r ^ d) / (G.scores.sum : ℝ)) * G.gap scale opt f + G.rounding scale
  have hDen : (∑ i, (G.score i : ℝ) * payoff (some i)) / (scores.total : ℝ) =
      (∑ i, (G.score i : ℝ) * payoff (some i)) / (G.scores.sum : ℝ) := by rw [hTot]
  rw [hDen]
  refine (add_le_add (mul_le_mul_of_nonneg_left hConverge hKeep) le_rfl).trans ?_
  have hLoss := mul_le_mul_of_nonneg_right hKeep₁ hRound
  calc
    _ = (1 - (1 - r ^ d) / (G.scores.sum : ℝ)) * G.gap scale opt f + (1 - r ^ d) * G.rounding scale := by ring
    _ ≤ _ := add_le_add le_rfl (hLoss.trans_eq (one_mul _))

/-- Keep the addressed work and the random words consumed by the actual
corrections. Each tape controls one attempted update, including skips. -/
noncomputable def executeWordCachedSolver {h m b : ℕ} (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (initial : WeightedBlockTree h) :
    (steps : ℕ) → (Fin steps → List (BitVec b)) → (WeightedBlockTree h × ℕ) × List (List (BitVec b))
  | 0, _ => ((initial, 0), [])
  | j + 1, seeds =>
    let prior := executeWordCachedSolver table scores initial j (fun i => seeds i.castSucc)
    let next := executeCachedDraw table scores prior.1.1 (seeds (Fin.last j))
    ((next.1.1, prior.1.2 + next.1.2 + 1), next.2 :: prior.2)


/-- Execute the correction loop against one fixed tape accessor. -/
def executeWordCachedSolverIndexed {h m b : ℕ} (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (initial : WeightedBlockTree h)
    (steps : ℕ) (tapes : Fin steps → List (BitVec b)) :
    (WeightedBlockTree h × ℕ) × List (List (BitVec b)) :=
  foldIndexed (α := fun _ => (WeightedBlockTree h × ℕ) × List (List (BitVec b)))
    ((initial, 0), []) fun i prior =>
      let next := executeCachedDraw table scores prior.1.1 (tapes i)
      ((next.1.1, prior.1.2 + next.1.2 + 1), next.2 :: prior.2)

/-- The compiled fixed-index loop preserves the reference execution. -/
@[csimp] theorem executeWordCachedSolver_eq_indexed :
    @executeWordCachedSolver = @executeWordCachedSolverIndexed := by
  funext h m b table scores initial steps tapes
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have hPrefix := ih (fun i => tapes i.castSucc)
    unfold executeWordCachedSolverIndexed at hPrefix ⊢
    simp only [executeWordCachedSolver, foldIndexed_succ]
    rw [hPrefix]

theorem executeWordCachedSolver_invariant {h m b : ℕ} {V : Type}
    (G : IntegerCycles (BlockLeaf h) V m) (table : Vector (CachedBlockCycle h) m)
    (scores : ScoreTree (Fin m)) (T : WeightedBlockTree h) (hT : T.consistent)
    (hNorm : cycleTableMatches T table) (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (B D : ℕ) (hLen : ∀ i : Fin m, table[i].blocks.length ≤ B) (scale : ℕ)
    (j : ℕ) (tapes : Fin j → List (BitVec b)) (hTape : ∀ i, (tapes i).length ≤ D) :
    let r := executeWordCachedSolver table scores T j tapes
    r.1.1.consistent ∧ (∀ a, (r.1.1.cellAt a).1 = G.resistance a) ∧
      G.divergence (decodeFlow scale (cachedCellFlow r.1.1)) =
        G.divergence (decodeFlow scale (cachedCellFlow T)) ∧
      r.1.2 ≤ j * (2 * scores.height + 1 + 2 * (h + 1) * B + 3) ∧
      (r.2.map List.length).sum ≤ j * D := by
  induction j with
  | zero => simp [executeWordCachedSolver, hT, hRes]
  | succ j ih =>
    let prior := executeWordCachedSolver table scores T j (fun i => tapes i.castSucc)
    let tape := tapes (Fin.last j)
    let next := executeCachedDraw table scores prior.1.1 tape
    obtain ⟨hPrior, hR, hF, hCount, hWords⟩ := ih (fun i => tapes i.castSucc) (fun i => hTape i.castSucc)
    have hNorm' : cycleTableMatches prior.1.1 table := by
      intro i
      simpa only [show ∀ a, (prior.1.1.cellAt a).1 = G.resistance a from hR] using
        (show table[i].denominator = ∑ a, (G.resistance a : ℤ) *
          WeightedBlockTree.blockDirection table[i].blocks a ^ 2 by simpa only [hRes] using hNorm i)
    obtain ⟨hNext, hWeights, hFlow, hVisits, hRead⟩ :=
      executeCachedDraw_spec table scores prior.1.1 tape hPrior hNorm' B hLen
    refine ⟨hNext, fun a => (hWeights a).trans (hR a), ?_, ?_, ?_⟩
    · change G.divergence (decodeFlow scale (cachedCellFlow next.1.1)) = _
      change cachedCellFlow next.1.1 = _ at hFlow
      rw [hFlow]
      cases hi : (drawScoreTree scores tape).1.1 with
      | none => exact hF
      | some i =>
        simp only [Option.elim_some, hDir, show (fun a => (prior.1.1.cellAt a).1) = G.resistance from funext hR]
        let f := cachedCellFlow prior.1.1
        let δ := integerCycleNumerator G.resistance f (G.cycle i) 1
        have he : decodeFlow scale (stepIntegerCycle G.resistance f (G.cycle i)) =
            correctFlow (decodeFlow scale f) (G.realCycle i) ((δ : ℝ) / scale) := by
          funext a
          simp only [decodeFlow, stepIntegerCycle, correctFlow, IntegerCycles.realCycle, Int.cast_add, Int.cast_mul, δ]
          ring
        exact (congrArg G.divergence he).trans
          ((correctFlow_conserves G.divergence _ _ _ (G.circulation i)).trans hF)
    · change prior.1.2 + next.1.2 + 1 ≤ _
      change prior.1.2 ≤ _ at hCount
      change next.1.2 ≤ _ at hVisits
      rw [Nat.succ_mul]
      omega
    · change ((next.2 :: prior.2).map List.length).sum ≤ _
      have hWord : next.2.length ≤ D := hRead.length_le.trans (hTape (Fin.last j))
      change (prior.2.map List.length).sum ≤ _ at hWords
      rw [List.map_cons, List.sum_cons, Nat.succ_mul]
      omega

/-- Iterate the one-step estimate over the actual independent word
tapes. The finite precision term accumulates at most linearly in the
hard correction budget. -/
theorem executeWordCachedSolver_gap {h m b d : ℕ} {V : Type} (G : IntegerCycles (BlockLeaf h) V m)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (opt : BlockLeaf h → ℝ)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (table : Vector (CachedBlockCycle h) m) (hNorm : cycleTableMatches T table)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (scores : ScoreTree (Fin m)) (hC : scores.consistent) (hTot : scores.total = G.scores.sum)
    (hScore : ∀ f, scores.weighted f = ∑ i, (G.score i : ℝ) * f (some i))
    (hWidth : scores.total ≤ 2 ^ b)
    (hFeas : G.divergence (decodeFlow scale (cachedCellFlow T)) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0) (steps : ℕ) :
    let Ω := Fin d → Fin (2 ^ b)
    let reject : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
    let rate := 1 - (1 - reject ^ d) / (G.scores.sum : ℝ)
    seedMean (fun seed : Fin steps → Ω =>
      let tapes j := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed j i)
      G.gap scale opt (cachedCellFlow (executeWordCachedSolver table scores T steps tapes).1.1)) ≤
        rate ^ steps * G.gap scale opt (cachedCellFlow T) + (steps : ℝ) * G.rounding scale := by
  let Ω := Fin d → Fin (2 ^ b)
  let : Nonempty Ω := ⟨fun _ => ⟨0, by positivity⟩⟩
  let tape (o : Ω) := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (o i)
  let result (j : ℕ) (seed : Fin j → Ω) := executeWordCachedSolver table scores T j (tape ∘ seed)
  let gap (x : WeightedBlockTree h) := G.gap scale opt (cachedCellFlow x)
  let reject : ℝ := ((2 ^ b - (2 ^ b / scores.total) * scores.total : ℕ) : ℝ) / (2 ^ b : ℝ)
  let rate := 1 - (1 - reject ^ d) / (G.scores.sum : ℝ)
  have hReject0 : 0 ≤ reject := by dsimp [reject]; positivity
  have hReject1 : reject ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.sub_le _ _
  have hRate : (0 : ℝ) ≤ rate ∧ rate ≤ 1 := by
    have hS : (1 : ℝ) ≤ (G.scores.sum : ℝ) := by exact_mod_cast G.sum_scores_pos hm
    have hA : 0 ≤ 1 - reject ^ d := sub_nonneg.mpr (pow_le_one₀ hReject0 hReject1)
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_trans (sub_le_self _ (by positivity)) hS))
    · exact sub_le_self _ (div_nonneg hA (by positivity))
  have hRound : 0 ≤ G.rounding scale :=
    mul_nonneg (sum_nonneg fun i _ => (G.energy_pos i).le) (sq_nonneg _)
  let B := ∑ i : Fin m, table[i].blocks.length
  have hLen (i : Fin m) : table[i].blocks.length ≤ B :=
    single_le_sum (f := fun j : Fin m => table[j].blocks.length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  change (seedMean fun seed : Fin steps → Ω => gap (result steps seed).1.1) ≤ _
  induction steps with
  | zero => simp [result, executeWordCachedSolver, seedMean_const, gap]
  | succ j ih =>
    let e : ((Fin j → Ω) × Ω) ≃ (Fin (j + 1) → Ω) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Ω))
    rw [← seedMean_equiv e]
    have hNext (p : (Fin j → Ω) × Ω) :
        (result (j + 1) (e p)).1.1 =
          (executeCachedDraw table scores (result j p.1).1.1 (tape p.2)).1.1 := by
      change (result (j + 1) (Fin.snoc p.1 p.2)).1.1 = _
      simp [result, executeWordCachedSolver, Function.comp_def]
    simp only [hNext]
    rw [seedMean_prod (fun (prior : Fin j → Ω) (o : Ω) =>
      gap (executeCachedDraw table scores (result j prior).1.1 (tape o)).1.1)]
    have hLocal (prior : Fin j → Ω) :
        (seedMean fun o : Ω => gap (executeCachedDraw table scores (result j prior).1.1 (tape o)).1.1) ≤
          rate * gap (result j prior).1.1 + G.rounding scale := by
      obtain ⟨hGood, hR, hF, _, _⟩ := executeWordCachedSolver_invariant G table scores T hT hNorm hRes hDir
        B d hLen scale j (tape ∘ prior) (fun i => by simp [tape])
      have hKeep : cycleTableMatches (result j prior).1.1 table := by
        intro i
        simpa only [show ∀ a, ((result j prior).1.1.cellAt a).1 = G.resistance a from hR] using
          (show table[i].denominator = ∑ a, (G.resistance a : ℤ) *
            WeightedBlockTree.blockDirection table[i].blocks a ^ 2 by simpa only [hRes] using hNorm i)
      exact executeCachedDraw_gap G hm scale hs opt (result j prior).1.1 hGood table hKeep
        hR hDir scores hC hTot hScore hWidth (hF.trans hFeas) hOpt
    refine (seedMean_mono hLocal).trans ?_
    rw [seedMean_add, seedMean_mul, seedMean_const]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih hRate.1) le_rfl).trans ?_
    have hLoss := mul_le_mul_of_nonneg_right hRate.2
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hRound)
    change _ ≤ rate ^ (j + 1) * gap T + ((j + 1 : ℕ) : ℝ) * G.rounding scale
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [hLoss]

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
