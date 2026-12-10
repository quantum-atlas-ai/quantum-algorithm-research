module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BreadthTree
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GreenWordRound
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.OnlineTableExecution
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordStarForest

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped BigOperators

example (n p m w : ℕ) (G : WordStarForest (Fin n) p m w)
    (hPos : ∀ i j, 0 < starWordWeight (G.incident i) j)
    (hDegree : ∀ i, 0 < (G.incident i).length)
    (hTotal : ∀ i, 0 < ((G.incident i).map BitVec.toNat).sum)
    (copies : ℕ) (hCopies : 0 < copies) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : G.Tape copies => ¬ ∀ x,
      (1 - ε) * G.exactEnergy x ≤ G.emittedEnergy copies seed x ∧
      G.emittedEnergy copies seed x ≤ (1 + ε) * G.exactEnergy x) ≤
      ∑ i, 2 * ((G.incident i).length : ℝ) * Real.exp (-(copies : ℝ) * ε ^ 2 / 4) :=
  G.partialElimination_failure hPos hDegree hTotal copies hCopies ε hε hε₁

example (n m w L : ℕ) (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (e₀ : Fin m) (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
    (r : Fin m → ℕ) (hr : ∀ e, 0 < r e)
    (scale : ℕ) (hScale : 0 < scale) (s t : Fin n) :
    let T := breadthTree edges g e₀ L paths
    let G := T.integerCycles r hr T.chordAddress T.chordAddress_range
    G.divergence (decodeFlow scale (T.initialTreeFlow scale s t)) = Pi.single s 1 - Pi.single t 1 ∧
      G.scores.sum ≤ T.collectChords.size * ((∑ e, r e) * (2 * L + 1) ^ 2 + 1) := by
  let T := breadthTree edges g e₀ L paths
  exact ⟨T.initialTreeFlow_feasible scale hScale s t,
    T.integerCycles_score_bound r hr T.chordAddress T.chordAddress_range⟩

example (n m w L d : ℕ) (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
    (p q scale : ℕ) (hScale : 0 < scale) (hWidth : (scale : ℝ) * (L : ℝ) ^ 2 + 1 ≤ 2 ^ q)
    (η : ℝ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hPrecision : 4 * (m : ℝ) * 2 ^ w ≤ η * scale)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Q : ℝ := 2 ^ p
    let observed (seed : Fin d → Fin m → Bool) (s t : Fin n) :=
      (∑ i, ((referenceGreenSketch edges g p q scale seed s i -
        referenceGreenSketch edges g p q scale seed t i : ℤ) : ℝ) ^ 2) / (Q * (scale : ℝ)) ^ 2
    seedChance (fun seed => ∃ s t : Fin n,
      observed seed s t < (1 - ε) * (d : ℝ) * ((1 - 1 / Q) ^ 2 * ((1 - η) ^ 2 * referenceResistance edges g s t)) ∨
        (1 + ε) * (d : ℝ) * ((1 + η) ^ 2 * referenceResistance edges g s t) < observed seed s t) ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) :=
  referenceGreenSketch_allPairs edges g L paths p q scale hScale hWidth η hη hη₁ hPrecision ε hε hε₁

example (n w k depth : ℕ) (core : List (Fin n)) (refs : List (Fin n × Fin n))
    (cache : CandidateWords w k) (cmds : List (CandidateCommand k))
    (hCore : core.length ≤ 2 * k) (hRefs : k ≤ 2 * refs.length) :
    let run := executeOnlineTables core depth refs cache cmds
    run.1 = refs.length ∧
    k * run.2.1.2.1 ≤ depth * (2 * refs.length) ∧
    run.2.1.2.2.1 ≤ depth * refs.length ∧
    run.2.1.2.2.2 ≤ depth * (6 * refs.length) ∧
    run.2.1.1.flatten.flatten.length = run.2.1.2.2.2 ∧
    (run.2.2.accesses.map candidateWordAccesses).sum ≤
      2 * (cmds.filter (fun c => !candidateIsQuery c)).length +
        7 * k * (cmds.filter candidateIsQuery).length :=
  executeOnlineTables_bounds core depth refs cache cmds hCore hRefs
