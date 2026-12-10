module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedSpectralSampling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PivotSpectralHistory

/-!

# Normalized history on the indexed elimination prefixes
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

namespace IndexedPivotGraph

variable {n p q b w k : ℕ}

/-- Read the same pivot address as the executable step before its
swap-and-pop update. -/
def selectedPivot (live : Array (Fin n)) (words : StepWords b) : Option (Fin n) :=
  (boundedModuloDraw live.size words.pivot).1.map fun i => live[i]

/-- Snapshot the exact edge array supplied to the leverage estimator
when resparsification starts at this prefix. Failure keeps its status. -/
def snapshot (state : EliminationState n p q) (grid : ℤ) :
    Option (Array (ConductanceEdge (Fin n) w)) :=
  state.1.bind fun state => state.1.quantize grid

/-- The spectral record of the actual fixed-tape prefixes. All
matrices use the same coordinate map and common conductance grid.
Its increments include the changes caused by grid quantization. -/
noncomputable def observedHistory (initial : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b)
    (grid : ℤ) (wordWidth : ℕ) (coords : Fin n → Fin k → ℝ) : SpectralPivotHistory k :=
  let state i := initial.runPrefix eligible allowance words i
  let edges i := snapshot (w := wordWidth) (state i) grid
  {
    graph := fun i => (edges i).elim 0 fun table =>
      complexify (normalizedGraphMatrix (fun e : Fin table.size => table[e]) coords)
    factor := fun i => if hi : i < eligible.size then
      ((state i).1.bind fun live => (selectedPivot live.2 (words ⟨i, hi⟩)).bind fun v =>
        (edges i).map fun table =>
          complexify (pivotFactorMatrix (fun e : Fin table.size => table[e]) coords v)).getD 0
      else 0
  }

/-- Every observed pivot factor is positive, including the zero-factor
branch after failure or the end of the elimination tape. -/
theorem observedHistory_factor_psd (initial : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b)
    (grid : ℤ) (wordWidth : ℕ) (coords : Fin n → Fin k → ℝ) (i : ℕ) :
    ((observedHistory initial eligible allowance words grid wordWidth coords).factor i).PosSemidef := by
  by_cases hi : i < eligible.size
  · simp only [observedHistory, dite_eq_left hi]
    cases hState : (initial.runPrefix eligible allowance words i).1 with
    | none => exact Matrix.PosSemidef.zero
    | some state =>
      cases hPivot : selectedPivot state.2 (words ⟨i, hi⟩) with
      | none =>
        simpa only [Option.bind_some, hPivot, Option.bind_none, Option.getD_none] using
          (Matrix.PosSemidef.zero : (0 : FinMatrix k).PosSemidef)
      | some v =>
        cases hTable : snapshot (w := wordWidth) (initial.runPrefix eligible allowance words i) grid with
        | none =>
          simpa only [Option.bind_some, hPivot, Option.map_none, Option.getD_none] using
            (Matrix.PosSemidef.zero : (0 : FinMatrix k).PosSemidef)
        | some table =>
          simpa only [hState, hPivot, hTable, Option.bind_some, Option.map_some, Option.getD_some] using
            pivotFactorMatrix_psd (fun e : Fin table.size => table[e]) coords v
  · simpa only [observedHistory, dite_eq_right hi] using (Matrix.PosSemidef.zero : (0 : FinMatrix k).PosSemidef)

/-- The deterministic prefix envelope now refers to the actual
remainder seen by the resampler, in the original coordinates. -/
theorem observedHistory_remainder_le (initial : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b) (grid : ℤ)
    (coords : Fin n → Fin k → ℝ) (table : Array (ConductanceEdge (Fin n) w))
    (matchesTable : snapshot (initial.run eligible allowance words) grid = some table)
    (ε : ℝ)
    (baseBound : (observedHistory initial eligible allowance words grid w coords).graph 0 ≤ 1)
    (errorBound : (observedHistory initial eligible allowance words grid w coords).error eligible.size ≤
      ε • (1 : FinMatrix k)) :
    complexify (normalizedGraphMatrix (fun e : Fin table.size => table[e]) coords) ≤
      (1 + ε) • (1 : FinMatrix k) := by
  let history := observedHistory initial eligible allowance words grid w coords
  have remainderBound := history.graph_le_of_prefix eligible.size baseBound ε errorBound
    (fun i _ => observedHistory_factor_psd initial eligible allowance words grid w coords i)
  change (snapshot (initial.runPrefix eligible allowance words eligible.size) grid).elim 0
    (fun rows => complexify (normalizedGraphMatrix (fun e : Fin rows.size => rows[e]) coords)) ≤ _ at remainderBound
  rw [runPrefix_final, matchesTable] at remainderBound
  exact remainderBound

/-- In a checked prefix, instantiate the stopped variance envelope
with the live graph and the eligible array at that prefix. The cap
and nonempty-star tests are local hypotheses on those exact rows. -/
theorem observedHistory_variance {m₀ w₀ : ℕ} (hk : 0 < k)
    (initial : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b) (grid : ℤ)
    (coords : Fin n → Fin k → ℝ) (table : Array (ConductanceEdge (Fin n) w))
    (i : ℕ) (live : IndexedPivotGraph n p q × Array (Fin n))
    (stateEq : (initial.runPrefix eligible allowance words i).1 = some live)
    (tableEq : live.1.quantize grid = some table)
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀) (ground : Fin n)
    (L : ℕ) (routes : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, coords u j * z j) ≤ ∑ j, z j ^ 2)
    (ε : ℝ)
    (baseBound : (observedHistory initial eligible allowance words grid w coords).graph 0 ≤ 1)
    (errorBound : (observedHistory initial eligible allowance words grid w coords).error i ≤
      ε • (1 : FinMatrix k)) :
    let edges := fun e : Fin table.size => table[e]
    let pivots := live.2.toList.toFinset
    (∀ v ∈ pivots, 0 < ((pivotWeights edges v).map BitVec.toNat).sum) →
    (∀ v ∈ pivots, ∀ e, starWordWeight (pivotWeights edges v) e *
      referenceResistance original ground (pivotNeighbor edges v e) v ≤ τ) →
    ((pivots.card : ℝ)⁻¹) • (∑ v ∈ pivots, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges coords v ω) - normalizedPivotMean edges coords v) ^ 2)) ≤
      ((2 * τ / (pivots.card : ℝ)) * (1 + ε)) • (1 : FinMatrix k) := by
  let edges := fun e : Fin table.size => table[e]
  let pivots := live.2.toList.toFinset
  let history := observedHistory initial eligible allowance words grid w coords
  have graphEq : history.graph i = complexify (normalizedGraphMatrix edges coords) := by
    simp only [history, observedHistory, snapshot, stateEq, Option.bind_some, tableEq, Option.elim_some, edges]
  dsimp only
  intro nonempty cap
  exact conditionalVariance_after_history hk original edges coords ground L routes pivots τ hτ hUnit
    nonempty cap history i baseBound graphEq ε errorBound
    (fun j _ => observedHistory_factor_psd initial eligible allowance words grid w coords j)

/-- Reduction supplies the leverage estimator and the ticket resampler
with exactly the final snapshot of the recorded history. -/
theorem reduce_snapshot (edges : Array (PivotEdge n p q)) (eligible : Array (Fin n))
    (allowance : ℕ) (pivotWords : Fin eligible.size → StepWords b) (grid : ℤ)
    (leverage : (table : Array (ConductanceEdge (Fin n) w)) → Option (Vector ℕ table.size))
    (draws : ℕ) (sampleWords : Fin draws → List (BitVec b)) :
    (reduce edges eligible allowance pivotWords grid leverage draws sampleWords).1 =
      (snapshot ((build edges).runPrefix eligible allowance pivotWords eligible.size) grid).bind
        (fun table => (leverage table).bind fun scores => resample table scores draws sampleWords) := by
  rw [runPrefix_final]
  unfold reduce snapshot
  obtain ⟨state, remaining⟩ := (build edges).run eligible allowance pivotWords
  rcases state with _ | ⟨remainder, _⟩
  · rfl
  · cases remainder.quantize (w := w) grid <;> rfl

/-- A normalized incidence contribution of an individual live occurrence. -/
noncomputable def occurrencePiece (coords : Fin n → Fin k → ℝ)
    (e : ConductanceEdge (Fin n) w) : FinMatrix k :=
  complexify (e.weight • vecMulVec (coords e.source - coords e.target)
    (coords e.source - coords e.target))

/-- The pieces sampled by the ticket tree sum to the terminal matrix
of this same elimination execution. -/
theorem observedHistory_sum_occurrences
    (edges : Array (PivotEdge n p q)) (eligible : Array (Fin n)) (allowance : ℕ)
    (words : Fin eligible.size → StepWords b) (grid : ℤ)
    (coords : Fin n → Fin k → ℝ) (table : Array (ConductanceEdge (Fin n) w))
    (tableEq : snapshot ((build edges).run eligible allowance words) grid = some table) :
    (∑ i : Fin table.size, occurrencePiece coords table[i]) =
      (observedHistory (build edges) eligible allowance words grid w coords).graph eligible.size := by
  simp only [observedHistory, runPrefix_final, tableEq, Option.elim_some,
    normalizedGraphMatrix, complexify_sum, occurrencePiece]

/-- Use the finite-word sampling theorem on the final normalized
remainder of the indexed run, with scores computed on that table.
The failure event describes the samples before output quantization. -/
theorem observedHistory_ticket_failure (hk : 0 < k)
    (edges : Array (PivotEdge n p q)) (eligible : Array (Fin n)) (allowance : ℕ)
    (words : Fin eligible.size → StepWords b) (grid : ℤ)
    (coords : Fin n → Fin k → ℝ) (table : Array (ConductanceEdge (Fin n) w))
    (tableEq : snapshot ((build edges).run eligible allowance words) grid = some table)
    (unit : (observedHistory (build edges) eligible allowance words grid w coords).graph eligible.size = 1)
    (scores : Vector ℕ table.size)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b)
    (positiveScores : ∀ i : Fin table.size, 0 < scores[i])
    (hPSD : ∀ i : Fin table.size, (occurrencePiece coords table[i]).PosSemidef)
    (bound : ℝ) (hb : 0 < bound)
    (envelope : ∀ i : Fin table.size,
      occurrencePiece coords table[i] ≤ (bound * (scores[i] : ℝ)) • (1 : FinMatrix k))
    (cap draws : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Ω := Fin cap → Fin (2 ^ b)
    let μ := (1 - sampleReject scores b ^ cap) / (bound * (resampleSampler scores).total)
    let X (seed : Ω) := resampleMatrix scores (fun i => occurrencePiece coords table[i]) bound
      (resampleIndex (resampleSampler scores) (sampleTape seed))
    seedChance (fun seed : Fin draws → Ω =>
      ¬ ((1 - ε) * (draws : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum X seed ∨
      ¬ sampledMatrixSum X seed ≤ ((1 + ε) * (draws : ℝ) * μ) • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (-(draws : ℝ) * μ * ε ^ 2 / 4) := by
  have sumUnit :=
    (observedHistory_sum_occurrences edges eligible allowance words grid coords table tableEq).trans unit
  exact resampleIndex_spectral_failure hk scores positive width _ positiveScores sumUnit hPSD
    bound hb envelope cap draws ε hε hε₁

end IndexedPivotGraph
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
