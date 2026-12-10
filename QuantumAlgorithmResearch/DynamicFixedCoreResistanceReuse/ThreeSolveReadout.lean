module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordCachedSolver
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CountedSparseReadout
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RootedTreeCycles
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedResistance
import Mathlib.Algebra.BigOperators.Fin

/-!

# Chain two interior solves through a terminal solve and readout
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

open scoped BigOperators

/-- Read solved tree-path voltages and store signed words in address
order. The count includes the row access and voltage-word write. -/
noncomputable def readTreeWords {h q : ℕ} (T : WeightedBlockTree h) :
    (p : ℕ) → (Fin p → List (BlockAddress h × ℤ)) → Vector (BitVec q) p × ℕ
  | 0, _ => (#v[], 0)
  | p + 1, paths =>
    let (prior, visits) := readTreeWords T p (fun i => paths i.castSucc)
    let (voltage, current) := T.readCycleBlocks (paths (Fin.last p))
    (prior.push (BitVec.ofInt q voltage), visits + current + 2)

/-- Route the actual projected terminal demand into the initial flow.
The arithmetic is a sequence of lazy signed path updates. -/
noncomputable def routeTerminalWords {h : ℕ} :
    (p : ℕ) → (Fin p → ℤ) → (Fin p → List (BlockAddress h × ℤ)) →
      WeightedBlockTree h → WeightedBlockTree h × ℕ
  | 0, _, _, T => (T, 0)
  | p + 1, demand, paths, T =>
    let (prior, visits) := routeTerminalWords p (fun i => demand i.castSucc)
      (fun i => paths i.castSucc) T
    let i := Fin.last p
    let (out, count) := WeightedBlockTree.writeCycleBlocks (demand i) (paths i) prior
    (out, visits + count + 2)

/-- Read paths by direct indices into the fixed table. -/
def readTreeWordsIndexed {h q : ℕ} (T : WeightedBlockTree h)
    (p : ℕ) (paths : Fin p → List (BlockAddress h × ℤ)) : Vector (BitVec q) p × ℕ :=
  foldIndexed (α := fun n => Vector (BitVec q) n × ℕ) (#v[], 0) fun i (prior, visits) =>
    let (voltage, current) := T.readCycleBlocks (paths i)
    (prior.push (BitVec.ofInt q voltage), visits + current + 2)

/-- The compiled voltage scan preserves the words and their exact charge. -/
@[csimp] theorem readTreeWords_eq_indexed : @readTreeWords = @readTreeWordsIndexed := by
  funext h q T p paths
  induction p with
  | zero => rfl
  | succ p ih =>
    have hPrefix := ih (fun i => paths i.castSucc)
    unfold readTreeWordsIndexed at hPrefix ⊢
    simp only [readTreeWords, foldIndexed_succ]
    rw [hPrefix]
    rfl

/-- Load signed demand while keeping both index spaces fixed. -/
def routeTerminalWordsIndexed {h : ℕ} (p : ℕ) (demand : Fin p → ℤ)
    (paths : Fin p → List (BlockAddress h × ℤ)) (T : WeightedBlockTree h) :
    WeightedBlockTree h × ℕ :=
  foldIndexed (α := fun _ => WeightedBlockTree h × ℕ) (T, 0) fun i (prior, visits) =>
    let (out, count) := WeightedBlockTree.writeCycleBlocks (demand i) (paths i) prior
    (out, visits + count + 2)

/-- The compiled routing loop preserves the signed updates and charge. -/
@[csimp] theorem routeTerminalWords_eq_indexed :
    @routeTerminalWords = @routeTerminalWordsIndexed := by
  funext h p demand paths T
  induction p with
  | zero => rfl
  | succ p ih =>
    have hPrefix := ih (fun i => demand i.castSucc) (fun i => paths i.castSucc)
    unfold routeTerminalWordsIndexed at hPrefix ⊢
    simp only [routeTerminalWords, foldIndexed_succ]
    rw [hPrefix]

theorem readTreeWords_bound {h p q : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Fin p → List (BlockAddress h × ℤ)) (B : ℕ) (hB : ∀ i, (paths i).length ≤ B) :
    (readTreeWords (q := q) T p paths).2 ≤ p * ((h + 1) * B + 2) := by
  induction p with
  | zero => simp [readTreeWords]
  | succ p ih =>
    let prior (i : Fin p) := paths i.castSucc
    let i := Fin.last p
    have hPrior := ih prior (fun j => hB j.castSucc)
    have hRow := (T.readCycleBlocks_spec hT (paths i)).2.trans (Nat.mul_le_mul_left _ (hB i))
    change (readTreeWords (q := q) T p prior).2 + (T.readCycleBlocks (paths i)).2 + 2 ≤ _
    rw [Nat.succ_mul]
    exact Nat.add_le_add hPrior (Nat.add_le_add_right hRow 2) |>.trans_eq (by ac_rfl)

theorem routeTerminalWords_spec {h p : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (demand : Fin p → ℤ) (paths : Fin p → List (BlockAddress h × ℤ))
    (B : ℕ) (hB : ∀ i, (paths i).length ≤ B) :
    let out := routeTerminalWords p demand paths T
    out.1.consistent ∧ (∀ a, (out.1.cellAt a).1 = (T.cellAt a).1) ∧
      out.2 ≤ p * ((h + 1) * B + 2) := by
  induction p with
  | zero => exact ⟨hT, fun _ => rfl, by simp [routeTerminalWords]⟩
  | succ p ih =>
    let prior := routeTerminalWords p (fun i => demand i.castSucc) (fun i => paths i.castSucc) T
    let i := Fin.last p
    obtain ⟨hCons, hRes, hCount⟩ := ih (fun j => demand j.castSucc) (fun j => paths j.castSucc)
      (fun j => hB j.castSucc)
    let next := WeightedBlockTree.writeCycleBlocks (demand i) (paths i) prior.1
    obtain ⟨hNext, hVisits, hCells⟩ := WeightedBlockTree.writeCycleBlocks_spec (demand i) (paths i) prior.1 hCons
    refine ⟨hNext, fun a => (hCells a).1.trans (hRes a), ?_⟩
    change prior.2 + next.2 + 2 ≤ _
    have hRow : next.2 ≤ (h + 1) * B := hVisits.trans (Nat.mul_le_mul_left _ (hB i))
    rw [Nat.succ_mul]
    exact Nat.add_le_add hCount (Nat.add_le_add_right hRow 2) |>.trans_eq (by ac_rfl)

/-- A computed terminal projection becomes the actual additive flow
on the cached root-path coordinates. -/
theorem routeTerminalWords_flow {h p : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (demand : Fin p → ℤ) (paths : Fin p → List (BlockAddress h × ℤ)) :
    ∀ a, ((routeTerminalWords p demand paths T).1.cellAt a).2 =
      (T.cellAt a).2 + ∑ i, demand i * WeightedBlockTree.blockDirection (paths i) a := by
  induction p with
  | zero => simp [routeTerminalWords]
  | succ p ih =>
    let prior := routeTerminalWords p (fun i => demand i.castSucc) (fun i => paths i.castSucc) T
    let i := Fin.last p
    let B := ∑ j : Fin p, (paths j.castSucc).length
    have hB (j : Fin p) : (paths j.castSucc).length ≤ B :=
      Finset.single_le_sum (f := fun i : Fin p => (paths i.castSucc).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hCons : prior.1.consistent := (routeTerminalWords_spec T hT (fun j => demand j.castSucc)
      (fun j => paths j.castSucc) B hB).1
    have hWrite := (WeightedBlockTree.writeCycleBlocks_spec (demand i) (paths i) prior.1 hCons).2.2
    intro a
    change ((WeightedBlockTree.writeCycleBlocks (demand i) (paths i) prior.1).1.cellAt a).2 = _
    rw [(hWrite a).2, Fin.sum_univ_castSucc]
    have hPrev := ih (fun j => demand j.castSucc) (fun j => paths j.castSucc) a
    change (prior.1.cellAt a).2 = _ at hPrev
    rw [hPrev]
    simp only [i, add_assoc]

/-- Routing an arbitrary projected demand on cached root paths gives
its grounded divergence. The zero-field hypothesis ensures there is
no residual demand from an earlier solve. -/
theorem routeTerminalWords_feasible {h p height : ℕ}
    (tree : RootedEdgeTree (Fin p) (BlockLeaf h) height) (T : WeightedBlockTree h)
    (consistent : T.consistent) (zeroFlow : ∀ a, (T.cellAt a).2 = 0)
    (demand : Fin p → ℤ) (paths : Fin p → List (BlockAddress h × ℤ))
    (hMatches : ∀ v a, WeightedBlockTree.blockDirection (paths v) a = tree.path v a)
    (scale : ℕ) :
    tree.divergence (decodeFlow scale (cachedCellFlow (routeTerminalWords p demand paths T).1)) =
      ∑ v : Fin p, ((demand v : ℝ) / scale) • (Pi.single v 1 - Pi.single tree.ground 1) := by
  have hFlow :
      cachedCellFlow (routeTerminalWords p demand paths T).1 = tree.initialSignedTreeFlow demand := by
    funext a
    simp only [cachedCellFlow, routeTerminalWords_flow T consistent demand paths a, zeroFlow,
      zero_add, hMatches, RootedEdgeTree.initialSignedTreeFlow]
  rw [hFlow]
  exact tree.initialSignedTreeFlow_feasible demand scale

/-- Each returned voltage word is the signed encoding of the dense
path drop in the executed flow state. -/
theorem readTreeWords_refines {h p q : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Fin p → List (BlockAddress h × ℤ)) :
    ∀ i : Fin p, (readTreeWords (q := q) T p paths).1[i] =
      BitVec.ofInt q (∑ a, ((T.cellAt a).1 : ℤ) * (T.cellAt a).2 *
        WeightedBlockTree.blockDirection (paths i) a) := by
  induction p with
  | zero => exact fun i => i.elim0
  | succ p ih =>
    intro i
    let prior (j : Fin p) := paths j.castSucc
    let voltage := (T.readCycleBlocks (paths (Fin.last p))).1
    change ((readTreeWords (q := q) T p prior).1.push (BitVec.ofInt q voltage))[i.val] = _
    by_cases hi : i.val < p
    · rw [Vector.getElem_push_lt hi]
      have hAddress : Fin.castSucc (⟨i.val, hi⟩ : Fin p) = i := Fin.ext rfl
      exact (ih prior ⟨i.val, hi⟩).trans (by dsimp only [prior]; rw [hAddress])
    · have hLast : i = Fin.last p := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi))
      subst i
      change ((readTreeWords (q := q) T p prior).1.push (BitVec.ofInt q voltage))[p] = _
      rw [Vector.getElem_push_eq]
      exact congrArg (BitVec.ofInt q) (T.readCycleBlocks_spec hT (paths (Fin.last p))).1

/-- When the voltage numerator fits the signed word, the consumer
decodes its full integer value rather than a residue. -/
theorem readTreeWords_noWrap {h p q : ℕ} (T : WeightedBlockTree h) (consistent : T.consistent)
    (paths : Fin p → List (BlockAddress h × ℤ)) (i : Fin p)
    (lower : -((2 : ℤ) ^ q) ≤ (T.readCycleBlocks (paths i)).1)
    (upper : (T.readCycleBlocks (paths i)).1 < (2 : ℤ) ^ q) :
    ((readTreeWords (q := q + 1) T p paths).1[i]).toInt = (T.readCycleBlocks (paths i)).1 := by
  rw [readTreeWords_refines T consistent paths i, ← (T.readCycleBlocks_spec consistent (paths i)).1]
  exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) (by simpa using lower) (by simpa using upper)

/-- Operands for one interior or terminal correction program. Its
tickets address the cache. Its vertex rows address tree-path blocks. -/
structure CachedSolveInput (h m p : ℕ) where
  start : WeightedBlockTree h
  cycles : Vector (CachedBlockCycle h) m
  tickets : List (Fin m)
  vertex : Vector (CachedBlockCycle h) p

/-- Integer decoding denominators. The base terminal demand uses
`conductance * leafPotential`, the same denominator as both cross terms.
Terminal resistance words use `terminalResistance`. -/
structure ResistanceReadoutScale where
  conductance : { n : ℕ // 0 < n }
  leafPotential : { n : ℕ // 0 < n }
  terminalResistance : { n : ℕ // 0 < n }
  shortedCoordinate : { n : ℕ // 0 < n }

/-- Terminal potential words are resistance words times routed demand words. -/
def ResistanceReadoutScale.terminalPotential (units : ResistanceReadoutScale) : ℕ :=
  units.terminalResistance.val * units.conductance.val * units.leafPotential.val

/-- Sum squared differences between the two rows of the same shorted
embedding. Decode signed coordinates before subtracting or squaring. -/
def shortedDistanceNumerator {d a : ℕ} (xs ys : Fin d → BitVec a) : ℤ :=
  Fin.foldl d (fun acc i =>
    let drop := (xs i).toInt - (ys i).toInt
    acc + drop * drop) 0

/-- The distance fold agrees with the squared Euclidean numerator. -/
theorem shortedDistanceNumerator_eq_sum {d a : ℕ} (xs ys : Fin d → BitVec a) :
    shortedDistanceNumerator xs ys = ∑ i, ((xs i).toInt - (ys i).toInt) ^ 2 := by
  induction d with
  | zero => simp [shortedDistanceNumerator, Fin.foldl]
  | succ d ih =>
    have h := ih (xs ∘ Fin.castSucc) (ys ∘ Fin.castSucc)
    let drop := (xs (Fin.last d)).toInt - (ys (Fin.last d)).toInt
    simpa only [shortedDistanceNumerator, Fin.foldl_succ_last, Fin.sum_univ_castSucc, pow_two,
      Function.comp_apply, drop] using congrArg (fun total => total + drop * drop) h

/-- Decode both final contributions in the same resistance units. -/
def decodeThreeResistance (units : ResistanceReadoutScale) (shorted energy : ℤ) : ℚ :=
  (shorted : ℚ) / (units.shortedCoordinate.val : ℚ) ^ 2 +
    (energy : ℚ) / ((units.conductance.val : ℚ) * (units.terminalPotential : ℚ) ^ 2)

/-- Rational assembly implements the real-valued energy sum exactly. -/
theorem decodeThreeResistance_real (units : ResistanceReadoutScale) (shorted energy : ℤ) :
    (decodeThreeResistance units shorted energy : ℝ) =
      (shorted : ℝ) / (units.shortedCoordinate.val : ℝ) ^ 2 +
        (energy : ℝ) / ((units.conductance.val : ℝ) * (units.terminalPotential : ℝ) ^ 2) := by
  simp [decodeThreeResistance]

/-- Observations of the two leaf solves and the terminal solve. The
terminal demand and potential belong to this same execution. -/
structure ThreeSolveTrace (k q : ℕ) where
  projected : Vector ℤ k
  terminalWords : Vector (BitVec q) k
  shortedNumerator : ℤ
  energyNumerator : ℤ
  visits : ℕ

/-- Run both interior solves and route their actual signed projection.
The terminal update starts from the zero-flow tree supplied by the caller. -/
def executeThreeSolveTrace {h ml mr mt pl pr k w q n d a : ℕ}
    (left : CachedSolveInput h ml pl) (right : CachedSolveInput h mr pr)
    (terminal : CachedSolveInput h mt k)
    (runLeft runRight runTerminal : WeightedBlockTree h → WeightedBlockTree h × ℕ)
    (shorted : Fin n → Fin d → BitVec a) (s t : Fin n)
    (leftCross : List (CrossWordRow k pl w)) (rightCross : List (CrossWordRow k pr w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) : ThreeSolveTrace k q :=
  let (lFlow, lSolve) := runLeft left.start
  let (rFlow, rSolve) := runRight right.start
  let (lWords, lRead) := readTreeWords (q := q) lFlow pl (fun i => left.vertex[i].blocks)
  let (rWords, rRead) := readTreeWords (q := q) rFlow pr (fun i => right.vertex[i].blocks)
  let (lDemand, lScan) := executeCrossProjection lWords leftCross baseDemand
  let (both, rScan) := executeCrossProjection rWords rightCross lDemand
  let (loaded, route) := routeTerminalWords k (fun i => both[i]) (fun i => terminal.vertex[i].blocks) terminal.start
  let (tFlow, tSolve) := runTerminal loaded
  let (tWords, tRead) := readTreeWords (q := q) tFlow k (fun i => terminal.vertex[i].blocks)
  let (core, coreScan) := executeEdgeEnergy tWords retained
  let (extra, extraScan) := executeEdgeEnergy tWords active
  let short := shortedDistanceNumerator (shorted s) (shorted t)
  ⟨both, tWords, short, core + extra,
    lSolve + rSolve + lRead + rRead + lScan + rScan + route + tSolve + tRead + coreScan + extraScan +
      (2 * d + 10)⟩

/-- Read the two energies of the actual three-solve execution in common
resistance units, with the zero answer for a repeated endpoint. -/
def executeThreeSolveReadoutWith {h ml mr mt pl pr k w q n d a : ℕ}
    (left : CachedSolveInput h ml pl) (right : CachedSolveInput h mr pr)
    (terminal : CachedSolveInput h mt k)
    (runLeft runRight runTerminal : WeightedBlockTree h → WeightedBlockTree h × ℕ)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n)
    (leftCross : List (CrossWordRow k pl w)) (rightCross : List (CrossWordRow k pr w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) : ℚ × ℕ :=
  if s = t then (0, 1) else
  let trace := executeThreeSolveTrace (q := q) left right terminal runLeft runRight runTerminal
    shorted s t leftCross rightCross baseDemand retained active
  (decodeThreeResistance units trace.shortedNumerator trace.energyNumerator, trace.visits)

/-- Decode the actual accumulated load in the common demand scale. -/
noncomputable def ThreeSolveTrace.demand {k q : ℕ} (trace : ThreeSolveTrace k q)
    (units : ResistanceReadoutScale) (j : Fin k) : ℝ :=
  (trace.projected[j] : ℝ) / ((units.conductance.val : ℝ) * units.leafPotential.val)

/-- The two physical terms of the actual executable readout. -/
noncomputable def ThreeSolveTrace.shorted {k q : ℕ} (trace : ThreeSolveTrace k q)
    (units : ResistanceReadoutScale) : ℝ :=
  (trace.shortedNumerator : ℝ) / (units.shortedCoordinate.val : ℝ) ^ 2

noncomputable def ThreeSolveTrace.energy {k q : ℕ} (trace : ThreeSolveTrace k q)
    (units : ResistanceReadoutScale) : ℝ :=
  (trace.energyNumerator : ℝ) / ((units.conductance.val : ℝ) * (units.terminalPotential : ℝ) ^ 2)

/-- Combine the projected-demand, shorted-embedding, spectral and
voltage errors at the literal three-solve consumer. The terminal
estimates concern the decoded load computed by the two leaf solves. -/
theorem executeThreeSolveReadoutWith_accuracy {h ml mr mt pl pr k w q n d a : ℕ}
    {E : Type} [SeminormedAddCommGroup E]
    (left : CachedSolveInput h ml pl) (right : CachedSolveInput h mr pr)
    (terminal : CachedSolveInput h mt k)
    (runLeft runRight runTerminal : WeightedBlockTree h → WeightedBlockTree h × ℕ)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n) (hst : s ≠ t)
    (leftCross : List (CrossWordRow k pl w)) (rightCross : List (CrossWordRow k pr w))
    (baseDemand : Vector ℤ k) (retained active : List (ConductanceEdge (Fin k) w))
    (demandNorm : (Fin k → ℝ) → E) (exactDemand : E)
    {shortedExact terminalOpt R θ δ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (split : R = shortedExact + ‖exactDemand‖ ^ 2) (hS : 0 ≤ shortedExact) :
    let trace := executeThreeSolveTrace (q := q) left right terminal runLeft runRight runTerminal
      shorted s t leftCross rightCross baseDemand retained active
    let approx := demandNorm (trace.demand units)
    ‖approx - exactDemand‖ ≤ θ * Real.sqrt R →
    |trace.shorted units - shortedExact| ≤ δ * R →
    |terminalOpt - ‖approx‖ ^ 2| ≤ 4 * δ * R →
    |trace.energy units - terminalOpt| ≤ δ * R →
    |((executeThreeSolveReadoutWith (q := q) left right terminal runLeft runRight runTerminal
      shorted units s t leftCross rightCross baseDemand retained active).1 : ℝ) - R| ≤
      (3 * θ + 6 * δ) * R := by
  let trace := executeThreeSolveTrace (q := q) left right terminal runLeft runRight runTerminal
    shorted s t leftCross rightCross baseDemand retained active
  let approx := demandNorm (trace.demand units)
  dsimp only
  intro hProjected hShorted hTerminal hVoltage
  have hOutput :
      ((executeThreeSolveReadoutWith (q := q) left right terminal runLeft runRight runTerminal
        shorted units s t leftCross rightCross baseDemand retained active).1 : ℝ) =
        trace.shorted units + trace.energy units := by
    simp only [executeThreeSolveReadoutWith, ite_eq_right hst, decodeThreeResistance_real]
    rfl
  rw [hOutput]
  refine grounded_readout_accuracy exactDemand approx hR hθ hθ₁ split hS hProjected hShorted hTerminal ?_
  rw [show trace.shorted units + trace.energy units - (trace.shorted units + terminalOpt) =
    trace.energy units - terminalOpt by ring]
  exact hVoltage

/-- Read the exact or prescribed cycle correction branch. -/
def executeThreeSolveReadout {h m p k w q n d a : ℕ}
    (left right : CachedSolveInput h m p) (terminal : CachedSolveInput h m k)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n)
    (leftCross rightCross : List (CrossWordRow k p w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) : ℚ × ℕ :=
  executeThreeSolveReadoutWith (q := q) left right terminal
    (solveCachedCycles left.cycles left.tickets) (solveCachedCycles right.cycles right.tickets)
    (solveCachedCycles terminal.cycles terminal.tickets)
    shorted units s t leftCross rightCross baseDemand retained active

/-- Fixed-capacity words for a solve. The cap also bounds the work of
rejected draws and the live payload of the generated tape fragments. -/
structure CachedSolveTapes (m b : ℕ) where
  scores : ScoreTree (Fin m)
  steps : ℕ
  cap : ℕ
  words : Fin steps → { tape : List (BitVec b) // tape.length ≤ cap }

/-- Execute corrections and reserve the full random-word budget.
With no chords the routed start already solves the tree. -/
def CachedSolveTapes.run {h m b : ℕ} (tapes : CachedSolveTapes m b)
    (table : Vector (CachedBlockCycle h) m) (start : WeightedBlockTree h) : WeightedBlockTree h × ℕ :=
  if m = 0 then (start, 1) else
    let result := executeWordCachedSolver table tapes.scores start tapes.steps (fun i => (tapes.words i).val)
    (result.1.1, result.1.2 + tapes.steps * (tapes.cap + 1) + 1)

/-- The capped correction preserves the routed divergence and covers
the entire tape budget on every outcome, including an empty chord table. -/
theorem CachedSolveTapes.run_spec {h m b : ℕ} {V : Type}
    (tapes : CachedSolveTapes m b) (G : IntegerCycles (BlockLeaf h) V m)
    (table : Vector (CachedBlockCycle h) m) (T : WeightedBlockTree h)
    (hT : T.consistent) (hNorm : cycleTableMatches T table)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDir : ∀ i : Fin m, WeightedBlockTree.blockDirection table[i].blocks = G.cycle i)
    (B scale : ℕ) (hLen : ∀ i : Fin m, table[i].blocks.length ≤ B) :
    let out := tapes.run table T
    out.1.consistent ∧ (∀ a, (out.1.cellAt a).1 = G.resistance a) ∧
      G.divergence (decodeFlow scale (cachedCellFlow out.1)) =
        G.divergence (decodeFlow scale (cachedCellFlow T)) ∧
      out.2 ≤ tapes.steps * (2 * tapes.scores.height + 1 + 2 * (h + 1) * B + 3) +
        tapes.steps * (tapes.cap + 1) + 1 := by
  by_cases empty : m = 0
  · simp only [CachedSolveTapes.run, ite_eq_left empty]
    exact ⟨hT, hRes, True.intro, by omega⟩
  · simp only [CachedSolveTapes.run, ite_eq_right empty]
    obtain ⟨hCons, hWeights, hFlow, hVisits, _⟩ :=
      executeWordCachedSolver_invariant G table tapes.scores T hT hNorm hRes hDir B tapes.cap
        hLen scale tapes.steps (fun i => (tapes.words i).val) (fun i => (tapes.words i).property)
    exact ⟨hCons, hWeights, hFlow, Nat.add_le_add_right (Nat.add_le_add_right hVisits _) _⟩

/-- Execute the same readout with capped finite-word corrections.
The terminal correction starts only after the two realized projections
have contributed to its flow; the zero-word and rejection paths are
part of the same execution. -/
def executeRandomThreeSolveReadout {h ml mr mt pl pr k w q n d a b : ℕ}
    (left : CachedSolveInput h ml pl) (right : CachedSolveInput h mr pr)
    (terminal : CachedSolveInput h mt k)
    (leftTapes : CachedSolveTapes ml b) (rightTapes : CachedSolveTapes mr b)
    (terminalTapes : CachedSolveTapes mt b)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n)
    (leftCross : List (CrossWordRow k pl w)) (rightCross : List (CrossWordRow k pr w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) : ℚ × ℕ :=
  executeThreeSolveReadoutWith (q := q) left right terminal
    (leftTapes.run left.cycles) (rightTapes.run right.cycles) (terminalTapes.run terminal.cycles)
    shorted units s t leftCross rightCross baseDemand retained active

/-- Geometry and consistency checks for a compiled solver table. -/
def CachedSolveInput.ready {h m p : ℕ} (input : CachedSolveInput h m p) (B : ℕ) : Prop :=
  input.start.consistent ∧ cycleTableMatches input.start input.cycles ∧
    (∀ i : Fin m, input.cycles[i].blocks.length ≤ B) ∧ (∀ i : Fin p, input.vertex[i].blocks.length ≤ B)

/-- The online visit bound is uniform over all three cached inputs,
their correction addresses, and the cross and energy rows. The bound
uses the executed terminal flow after both projections have updated it. -/
theorem executeThreeSolveReadout_bound {h m p k w q n d a : ℕ}
    (left right : CachedSolveInput h m p) (terminal : CachedSolveInput h m k) (B : ℕ)
    (hLeft : left.ready B) (hRight : right.ready B) (hTerminal : terminal.ready B)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n) (leftCross rightCross : List (CrossWordRow k p w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) :
    (executeThreeSolveReadout (q := q) left right terminal shorted units s t leftCross rightCross baseDemand retained active).2 ≤
      (2 * (h + 1) * B + 2) * (left.tickets.length + right.tickets.length + terminal.tickets.length) +
      (2 * p + 2 * k) * ((h + 1) * B + 2) + 6 * (leftCross.length + rightCross.length) +
      5 * (retained.length + active.length) + (2 * d + 10) := by
  by_cases hst : s = t
  · simp only [executeThreeSolveReadout, executeThreeSolveReadoutWith, ite_eq_left hst]
    omega
  unfold executeThreeSolveReadout executeThreeSolveReadoutWith
  rw [ite_eq_right hst]
  obtain ⟨hLC, hLM, hLN, hLP⟩ := hLeft
  obtain ⟨hRC, hRM, hRN, hRP⟩ := hRight
  obtain ⟨hTC, hTM, hTN, hTP⟩ := hTerminal
  let lSolve := solveCachedCycles left.cycles left.tickets left.start
  let rSolve := solveCachedCycles right.cycles right.tickets right.start
  obtain ⟨hLCons, _, hLCount⟩ := solveCachedCycles_spec left.cycles left.tickets left.start hLC hLM B hLN
  obtain ⟨hRCons, _, hRCount⟩ := solveCachedCycles_spec right.cycles right.tickets right.start hRC hRM B hRN
  let lRead := readTreeWords (q := q) lSolve.1 p (fun i => left.vertex[i].blocks)
  let rRead := readTreeWords (q := q) rSolve.1 p (fun i => right.vertex[i].blocks)
  have hLRead : lRead.2 ≤ _ := readTreeWords_bound lSolve.1 hLCons (fun i => left.vertex[i].blocks) B hLP
  have hRRead : rRead.2 ≤ _ := readTreeWords_bound rSolve.1 hRCons (fun i => right.vertex[i].blocks) B hRP
  let lScan := executeCrossProjection lRead.1 leftCross baseDemand
  let rScan := executeCrossProjection rRead.1 rightCross lScan.1
  have hLScan : lScan.2 = _ := (executeCrossProjection_refines lRead.1 leftCross baseDemand).2
  have hRScan : rScan.2 = _ := (executeCrossProjection_refines rRead.1 rightCross lScan.1).2
  let route := routeTerminalWords k (fun i => rScan.1[i]) (fun i => terminal.vertex[i].blocks) terminal.start
  obtain ⟨hTCons, hRes, hRoute⟩ := routeTerminalWords_spec terminal.start hTC
    (fun i => rScan.1[i]) (fun i => terminal.vertex[i].blocks) B hTP
  have hNorm : cycleTableMatches route.1 terminal.cycles := by
    intro i
    simpa only [show ∀ a, (route.1.cellAt a).1 = (terminal.start.cellAt a).1 from hRes] using hTM i
  let tSolve := solveCachedCycles terminal.cycles terminal.tickets route.1
  obtain ⟨hTSCons, _, hTCount⟩ := solveCachedCycles_spec terminal.cycles terminal.tickets route.1 hTCons hNorm B hTN
  let tRead := readTreeWords (q := q) tSolve.1 k (fun i => terminal.vertex[i].blocks)
  have hTRead : tRead.2 ≤ _ := readTreeWords_bound tSolve.1 hTSCons (fun i => terminal.vertex[i].blocks) B hTP
  let core := executeEdgeEnergy tRead.1 retained
  let extra := executeEdgeEnergy tRead.1 active
  have hCore : core.2 = _ := (executeEdgeEnergy_refines tRead.1 retained).2
  have hExtra : extra.2 = _ := (executeEdgeEnergy_refines tRead.1 active).2
  change lSolve.2 + rSolve.2 + lRead.2 + rRead.2 + lScan.2 + rScan.2 + route.2 +
    tSolve.2 + tRead.2 + core.2 + extra.2 + (2 * d + 10) ≤ _
  change lSolve.2 ≤ _ at hLCount
  change rSolve.2 ≤ _ at hRCount
  change tSolve.2 ≤ _ at hTCount
  change route.2 ≤ _ at hRoute
  rw [hLScan, hRScan, hCore, hExtra]
  calc
    _ ≤ (2 * (h + 1) * B + 2) * left.tickets.length + (2 * (h + 1) * B + 2) * right.tickets.length +
        p * ((h + 1) * B + 2) + p * ((h + 1) * B + 2) +
        (6 * leftCross.length + 6 * rightCross.length) + k * ((h + 1) * B + 2) +
        (2 * (h + 1) * B + 2) * terminal.tickets.length + k * ((h + 1) * B + 2) +
        (5 * retained.length + 5 * active.length) + (2 * d + 10) := by omega
    _ = _ := by ring

/-- Interval inputs for a solve before installing any cache words. -/
structure IntervalSolveInput (h m p : ℕ) where
  start : WeightedBlockTree h
  cycles : Vector (List SignedInterval) m
  tickets : List (Fin m)
  vertex : Vector (List SignedInterval) p

def IntervalSolveInput.valid {h m p : ℕ} (input : IntervalSolveInput h m p) (B : ℕ) : Prop :=
  input.start.consistent ∧ (∀ i : Fin m, input.cycles[i].length ≤ B) ∧
    (∀ i : Fin m, input.cycles[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j) ∧
    (∀ i : Fin p, input.vertex[i].length ≤ B) ∧
    (∀ i : Fin p, input.vertex[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)

def installSolveInput {h m p : ℕ} (input : IntervalSolveInput h m p) : CachedSolveInput h m p × ℕ :=
  let (cycles, c₁) := installCycleTable input.start m (fun i => input.cycles[i])
  let (paths, c₂) := installCycleTable input.start p (fun i => input.vertex[i])
  (⟨input.start, cycles, input.tickets, paths⟩, c₁ + c₂)

theorem installSolveInput_spec {h m p : ℕ} (input : IntervalSolveInput h m p) (B : ℕ)
    (hInput : input.valid B) :
    let out := installSolveInput input
    out.1.ready (2 * (h + 1) * B) ∧
    out.2 ≤ (m + p) * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) := by
  obtain ⟨hT, hCLen, hCDis, hVLen, hVDis⟩ := hInput
  obtain ⟨hMatch, hCycles⟩ := installedCycleTable_matches input.start hT (fun i => input.cycles[i]) B hCLen hCDis
  have hPaths := (installedCycleTable_matches input.start hT (fun i => input.vertex[i]) B hVLen hVDis).2
  refine ⟨⟨hT, hMatch, hCycles, hPaths⟩, ?_⟩
  have hC := (installCycleTable_spec input.start hT (fun i => input.cycles[i]) B hCLen hCDis).2
  have hV := (installCycleTable_spec input.start hT (fun i => input.vertex[i]) B hVLen hVDis).2
  rw [Nat.add_mul]
  exact Nat.add_le_add hC hV

/-- Execute cache construction and the actual three-solve readout in
the same program, retaining the charges from all three installations. -/
def installAndReadThree {h m p k w q n d a : ℕ}
    (left right : IntervalSolveInput h m p) (terminal : IntervalSolveInput h m k)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n) (leftCross rightCross : List (CrossWordRow k p w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) : ℚ × ℕ :=
  let (l, c₁) := installSolveInput left
  let (r, c₂) := installSolveInput right
  let (u, c₃) := installSolveInput terminal
  let (value, c₄) := executeThreeSolveReadout (q := q) l r u shorted units s t leftCross rightCross baseDemand retained active
  (value, c₁ + c₂ + c₃ + c₄)

/-- Bound the executed visits from cache construction onward for every
interval program satisfying the same size bound. -/
theorem installAndReadThree_bound {h m p k w q n d a : ℕ}
    (left right : IntervalSolveInput h m p) (terminal : IntervalSolveInput h m k) (B : ℕ)
    (hLeft : left.valid B) (hRight : right.valid B) (hTerminal : terminal.valid B)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n) (leftCross rightCross : List (CrossWordRow k p w)) (baseDemand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) :
    let D := 2 * (h + 1) * B
    (installAndReadThree (q := q) left right terminal shorted units s t leftCross rightCross baseDemand retained active).2 ≤
      (3 * m + 2 * p + k) * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) +
      (2 * (h + 1) * D + 2) * (left.tickets.length + right.tickets.length + terminal.tickets.length) +
      (2 * p + 2 * k) * ((h + 1) * D + 2) + 6 * (leftCross.length + rightCross.length) +
      5 * (retained.length + active.length) + (2 * d + 10) := by
  obtain ⟨hLR, hLC⟩ := installSolveInput_spec left B hLeft
  obtain ⟨hRR, hRC⟩ := installSolveInput_spec right B hRight
  obtain ⟨hTR, hTC⟩ := installSolveInput_spec terminal B hTerminal
  let l := installSolveInput left
  let r := installSolveInput right
  let u := installSolveInput terminal
  let E := (2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2
  let D := 2 * (h + 1) * B
  let online := executeThreeSolveReadout (q := q) l.1 r.1 u.1 shorted units s t leftCross rightCross baseDemand retained active
  have hVisits := executeThreeSolveReadout_bound (q := q) l.1 r.1 u.1 D hLR hRR hTR
    shorted units s t leftCross rightCross baseDemand retained active
  change online.2 ≤ (2 * (h + 1) * D + 2) *
    (left.tickets.length + right.tickets.length + terminal.tickets.length) +
    (2 * p + 2 * k) * ((h + 1) * D + 2) + 6 * (leftCross.length + rightCross.length) +
    5 * (retained.length + active.length) + (2 * d + 10) at hVisits
  change l.2 + r.2 + u.2 + online.2 ≤ _
  have hPrep : l.2 + r.2 + u.2 ≤ (3 * m + 2 * p + k) * E := by
    calc
      _ ≤ (m + p) * E + (m + p) * E + (m + k) * E := Nat.add_le_add (Nat.add_le_add hLC hRC) hTC
      _ = _ := by ring
  have hSum := Nat.add_le_add hPrep hVisits
  exact hSum.trans_eq (by dsimp only [D, E]; ring)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
