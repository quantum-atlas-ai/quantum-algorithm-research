module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotHistory
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp

/-!

# Graph output of finite-word resampling on the conductance grid
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

namespace IndexedPivotGraph

variable {n b w k : ℕ}

/-- Sum a statistic of the actual stored rows. Zero-weight draws do
not change any statistic that vanishes on zero-weight occurrences. -/
theorem sampleFold_sum {A : Type} [AddCommMonoid A]
    (statistic : ConductanceEdge (Fin n) w → A)
    (zeroRow : ∀ e, e.word.toNat = 0 → statistic e = 0)
    (d : ℕ) (sample : Fin d → Option (ConductanceEdge (Fin n) w))
    (rounded : Fin d → ConductanceEdge (Fin n) w)
    (success : ∀ i, sample i = some (rounded i)) (initial : Array (ConductanceEdge (Fin n) w)) :
    ∃ out, Fin.foldl d (fun state i => state.bind fun rows => appendSample rows (sample i)) (some initial) =
      some out ∧ (out.toList.map statistic).sum = (initial.toList.map statistic).sum + ∑ i, statistic (rounded i) := by
  induction d with
  | zero => exact ⟨initial, rfl, by simp⟩
  | succ d ih =>
    obtain ⟨prior, prefixEq, sumEq⟩ := ih (fun i => sample i.castSucc) (fun i => rounded i.castSucc)
      (fun i => success i.castSucc)
    rw [Fin.foldl_succ_last, prefixEq, Option.bind_some, success]
    by_cases zero : (rounded (Fin.last d)).word.toNat = 0
    · refine ⟨prior, ?_, ?_⟩
      · simp [appendSample, zero]
      · rw [sumEq, Fin.sum_univ_castSucc, zeroRow _ zero, add_zero]
    · refine ⟨prior.push (rounded (Fin.last d)), ?_, ?_⟩
      · simp [appendSample, zero]
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero, sumEq, Fin.sum_univ_castSucc, add_assoc]

/-- The statistic of the actual output array is also the sum of its
incidence contributions in the requested coordinates. -/
theorem occurrencePiece_array_sum (coords : Fin n → Fin k → ℝ) (out : Array (ConductanceEdge (Fin n) w)) :
    (out.toList.map (occurrencePiece coords)).sum = ∑ i : Fin out.size, occurrencePiece coords out[i] := by
  rw [← List.sum_ofFn]
  change _ = (List.ofFn fun i : Fin out.toList.length => occurrencePiece coords out.toList[i]).sum
  exact (congrArg List.sum (List.ofFn_getElem_eq_map out.toList (occurrencePiece coords))).symm

/-- Run the exact producer on accepted addresses, retaining its
rounded weight and dropping only zero contributions. -/
theorem resample_sum_of_choices (coords : Fin n → Fin k → ℝ)
    (edges : Array (ConductanceEdge (Fin n) w)) (scores : Vector ℕ edges.size)
    (draws : ℕ) (tapes : Fin draws → List (BitVec b))
    (chosen : Fin draws → Fin edges.size)
    (pick : ∀ j, resampleIndex (resampleSampler scores) (tapes j) = some (chosen j))
    (positiveScores : ∀ i : Fin edges.size, 0 < scores[i]) (positiveDraws : 0 < draws)
    (fits : ∀ i : Fin edges.size,
      edges[i].word.toNat * (resampleSampler scores).total / (draws * scores[i]) < 2 ^ w) :
    ∃ (out : Array (ConductanceEdge (Fin n) w)) (rounded : Fin draws → ConductanceEdge (Fin n) w),
      resample edges scores draws tapes = some out ∧
      (∀ j, reweightOccurrence edges[chosen j] (resampleSampler scores).total scores[chosen j] draws =
        some (rounded j)) ∧
      (∑ i : Fin out.size, occurrencePiece coords out[i]) = ∑ j, occurrencePiece coords (rounded j) := by
  classical
  choose rounded hRound using fun j : Fin draws =>
    reweightOccurrence_some edges[chosen j] (resampleSampler scores).total scores[chosen j] draws
      (positiveScores (chosen j)) positiveDraws (fits (chosen j))
  have sampleEq (j : Fin draws) :
      sampleOccurrence edges scores (resampleSampler scores) draws (tapes j) = some (rounded j) := by
    change (resampleIndex (resampleSampler scores) (tapes j)).bind _ = _
    rw [pick j, Option.bind_some]
    exact hRound j
  obtain ⟨out, outEq, sumEq⟩ := sampleFold_sum (occurrencePiece coords)
    (fun e zero => by rw [occurrencePiece, complexify_smul]; simp [ConductanceEdge.weight, zero]) draws
    (fun j => sampleOccurrence edges scores (resampleSampler scores) draws (tapes j))
    rounded sampleEq (Array.mkEmpty draws)
  refine ⟨out, rounded, outEq, hRound, ?_⟩
  rw [← occurrencePiece_array_sum, sumEq]
  simp

/-- A matrix contribution of unit conductance at two endpoints. -/
noncomputable def unitIncidence (coords : Fin n → Fin k → ℝ) (s t : Fin n) : FinMatrix k :=
  complexify (vecMulVec (coords s - coords t) (coords s - coords t))

theorem occurrencePiece_eq_smul (coords : Fin n → Fin k → ℝ) (e : ConductanceEdge (Fin n) w) :
    occurrencePiece coords e = e.weight • unitIncidence coords e.source e.target :=
  complexify_smul _ _

/-- Rounding down gives a positive semidefinite loss of at most one
grid-unit incidence contribution. -/
theorem roundedPiece_error (coords : Fin n → Fin k → ℝ) (edge out : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) (chosen : reweightOccurrence edge total score draws = some out)
    (psd : (unitIncidence coords edge.source edge.target).PosSemidef) :
    let exactPiece := ((total : ℝ) / ((draws : ℝ) * score)) • occurrencePiece coords edge
    occurrencePiece coords out ≤ exactPiece ∧
      exactPiece ≤ occurrencePiece coords out + unitIncidence coords edge.source edge.target := by
  let H := unitIncidence coords edge.source edge.target
  obtain ⟨hSource, hTarget⟩ := reweightOccurrence_endpoints edge out total score draws chosen
  obtain ⟨lower, upper⟩ := reweightOccurrence_rounding edge out total score draws chosen
  have mono {a c : ℝ} (h : a ≤ c) : a • H ≤ c • H := by
    rw [Matrix.le_iff, ← sub_smul]
    exact psd.rsmul (sub_nonneg.mpr h)
  dsimp only
  simp only [occurrencePiece_eq_smul, hSource, hTarget, smul_smul]
  change _ ≤ _ ∧ _ ≤ _ + H
  have eqn : (total : ℝ) / ((draws : ℝ) * score) * edge.weight =
      edge.weight * total / ((draws : ℝ) * score) := by ring
  rw [eqn]
  constructor
  · exact mono lower
  · calc
      _ ≤ (out.weight + 1) • H := mono upper.le
      _ = _ := by simp only [add_smul, one_smul, H]

/-- The probability that the producer rejects at some draw, with
independent finite words per draw. -/
theorem resample_any_reject {m : ℕ} (scores : Vector ℕ m)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b) (cap draws : ℕ) :
    seedChance (fun seed : Fin draws → (Fin cap → Fin (2 ^ b)) =>
      ¬ ∀ j, resampleIndex (resampleSampler scores) (sampleTape (seed j)) ≠ none) =
      1 - (1 - sampleReject scores b ^ cap) ^ draws := by
  let Ω := Fin cap → Fin (2 ^ b)
  let : Nonempty Ω := ⟨fun _ => ⟨0, by positivity⟩⟩
  rw [seedChance_not, seedChance_forall_pi (fun (_ : Fin draws) (s : Ω) =>
    resampleIndex (resampleSampler scores) (sampleTape s) ≠ none)]
  have hOne :
      seedChance (fun s : Ω => resampleIndex (resampleSampler scores) (sampleTape s) ≠ none) =
        1 - sampleReject scores b ^ cap :=
    (seedChance_not (fun s : Ω => resampleIndex (resampleSampler scores) (sampleTape s) = none)).trans
      (congrArg (fun r : ℝ => 1 - r) (resampleIndex_reject scores positive width cap))
  simp only [hOne, prod_const, card_univ, Fintype.card_fin]

/-- Sum the output rounding bounds over the actual accepted addresses.
The additive grid error uses a unit-incidence envelope, independently
of the number of stored occurrences after dropping zeros. -/
theorem resample_matrix_of_choices (coords : Fin n → Fin k → ℝ)
    (edges : Array (ConductanceEdge (Fin n) w)) (scores : Vector ℕ edges.size)
    (draws : ℕ) (tapes : Fin draws → List (BitVec b))
    (chosen : Fin draws → Fin edges.size)
    (pick : ∀ j, resampleIndex (resampleSampler scores) (tapes j) = some (chosen j))
    (positiveScores : ∀ i : Fin edges.size, 0 < scores[i]) (positiveDraws : 0 < draws)
    (fits : ∀ i : Fin edges.size,
      edges[i].word.toNat * (resampleSampler scores).total / (draws * scores[i]) < 2 ^ w)
    (psd : ∀ i : Fin edges.size, (unitIncidence coords edges[i].source edges[i].target).PosSemidef)
    (γ : ℝ) (gridEnvelope : ∀ i : Fin edges.size,
      unitIncidence coords edges[i].source edges[i].target ≤ γ • (1 : FinMatrix k))
    (bound : ℝ) (hb : 0 < bound) :
    let pre := ∑ j : Fin draws, resampleMatrix scores (fun i => occurrencePiece coords edges[i]) bound
      (resampleIndex (resampleSampler scores) (tapes j))
    let scaled := (bound * ((resampleSampler scores).total : ℝ) / draws) • pre
    ∃ out, resample edges scores draws tapes = some out ∧
      (∑ i : Fin out.size, occurrencePiece coords out[i]) ≤ scaled ∧
      scaled ≤ (∑ i : Fin out.size, occurrencePiece coords out[i]) + ((draws : ℝ) * γ) • (1 : FinMatrix k) := by
  let Piece := fun i : Fin edges.size => occurrencePiece coords edges[i]
  let factor : ℝ := bound * (resampleSampler scores).total / draws
  let pre := fun j : Fin draws => resampleMatrix scores Piece bound
    (resampleIndex (resampleSampler scores) (tapes j))
  obtain ⟨out, rounded, hOut, hRounded, hSum⟩ := resample_sum_of_choices coords edges scores draws tapes
    chosen pick positiveScores positiveDraws fits
  let P := fun j : Fin draws => occurrencePiece coords (rounded j)
  have scaled (j : Fin draws) :
      factor • pre j = ((resampleSampler scores).total / ((draws : ℝ) * scores[chosen j])) • Piece (chosen j) := by
    simp only [pre, pick, resampleMatrix, Option.elim_some, smul_smul]
    congr 1
    have drawPos : (0 : ℝ) < draws := by exact_mod_cast positiveDraws
    have scorePos : (0 : ℝ) < scores[chosen j] := by exact_mod_cast positiveScores (chosen j)
    dsimp only [factor]
    field_simp [hb.ne', drawPos.ne', scorePos.ne']
  have addMono {A B D : FinMatrix k} (h : A ≤ B) : D + A ≤ D + B := by
    rw [Matrix.le_iff] at h ⊢
    convert h using 1
    abel
  have sumMono {A B : Fin draws → FinMatrix k} (h : ∀ j, A j ≤ B j) :
      (∑ j, A j) ≤ ∑ j, B j := by
    rw [Matrix.le_iff, ← sum_sub_distrib]
    exact Matrix.posSemidef_sum _ (fun j _ => Matrix.le_iff.mp (h j))
  refine ⟨out, hOut, ?_⟩
  change _ ≤ factor • (∑ j, pre j) ∧ factor • (∑ j, pre j) ≤ _
  rw [hSum, Finset.smul_sum]
  change (∑ j, P j) ≤ _ ∧ _ ≤ (∑ j, P j) + _
  constructor
  · exact sumMono fun j => by
      rw [scaled]
      exact (roundedPiece_error coords _ _ _ _ _ (hRounded j) (psd (chosen j))).1
  · calc
      _ ≤ ∑ j, (P j + γ • (1 : FinMatrix k)) := sumMono fun j => by
        rw [scaled]
        exact (roundedPiece_error coords _ _ _ _ _ (hRounded j) (psd (chosen j))).2.trans
          (addMono (gridEnvelope (chosen j)))
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
                      smul_smul]

/-- A rejected tape is a failed transition. Every other output is the
stored graph, with additive grid error in its lower spectral bound. -/
def roundedSpectralSuccess (coords : Fin n → Fin k → ℝ) (output : Option (Array (ConductanceEdge (Fin n) w)))
    (accept ε gridError : ℝ) : Prop :=
  ∃ out, output = some out ∧
    ((1 - ε) * accept) • (1 : FinMatrix k) ≤
      (∑ i : Fin out.size, occurrencePiece coords out[i]) + gridError • (1 : FinMatrix k) ∧
    (∑ i : Fin out.size, occurrencePiece coords out[i]) ≤ ((1 + ε) * accept) • (1 : FinMatrix k)

/-- Conditional failure of the actual sparse output after rounding.
Rejected word tapes are charged explicitly, including their effect on
the mean. The word-width and leverage premises are on the input rows. -/
theorem resample_output_failure (hk : 0 < k) (coords : Fin n → Fin k → ℝ)
    (edges : Array (ConductanceEdge (Fin n) w)) (scores : Vector ℕ edges.size)
    (positive : 0 < (resampleSampler scores).total) (width : (resampleSampler scores).total ≤ 2 ^ b)
    (positiveScores : ∀ i : Fin edges.size, 0 < scores[i])
    (unit : (∑ i : Fin edges.size, occurrencePiece coords edges[i]) = 1)
    (psd : ∀ i : Fin edges.size, (unitIncidence coords edges[i].source edges[i].target).PosSemidef)
    (bound γ : ℝ) (hb : 0 < bound)
    (envelope : ∀ i : Fin edges.size,
      occurrencePiece coords edges[i] ≤ (bound * (scores[i] : ℝ)) • (1 : FinMatrix k))
    (gridEnvelope : ∀ i : Fin edges.size,
      unitIncidence coords edges[i].source edges[i].target ≤ γ • (1 : FinMatrix k))
    (cap draws : ℕ) (positiveDraws : 0 < draws)
    (fits : ∀ i : Fin edges.size,
      edges[i].word.toNat * (resampleSampler scores).total / (draws * scores[i]) < 2 ^ w)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Ω := Fin cap → Fin (2 ^ b)
    let accept := 1 - sampleReject scores b ^ cap
    let μ := accept / (bound * (resampleSampler scores).total)
    seedChance (fun seed : Fin draws → Ω =>
      ¬ roundedSpectralSuccess coords (resample edges scores draws (sampleTape ∘ seed))
        accept ε ((draws : ℝ) * γ)) ≤
      (1 - accept ^ draws) + 2 * (k : ℝ) * Real.exp (-(draws : ℝ) * μ * ε ^ 2 / 4) := by
  classical
  let Ω := Fin cap → Fin (2 ^ b)
  let accept := 1 - sampleReject scores b ^ cap
  let μ := accept / (bound * (resampleSampler scores).total)
  let factor : ℝ := bound * (resampleSampler scores).total / draws
  let draw (seed : Ω) := resampleIndex (resampleSampler scores) (sampleTape seed)
  let X (seed : Ω) := resampleMatrix scores (fun i => occurrencePiece coords edges[i]) bound (draw seed)
  let rejected (seed : Fin draws → Ω) := ¬ ∀ j, draw (seed j) ≠ none
  let tail (seed : Fin draws → Ω) :=
    ¬ ((1 - ε) * (draws : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum X seed ∨
    ¬ sampledMatrixSum X seed ≤ ((1 + ε) * (draws : ℝ) * μ) • (1 : FinMatrix k)
  have factorPositive : 0 ≤ factor := by dsimp [factor]; positivity
  have adjust (x : ℝ) : factor * (x * draws * μ) = x * accept := by
    have hTotal : (0 : ℝ) < (resampleSampler scores).total := by exact_mod_cast positive
    have hDraw : (0 : ℝ) < draws := by exact_mod_cast positiveDraws
    dsimp only [factor, μ]
    field_simp [hTotal.ne', hDraw.ne', hb.ne']
  have scaleMono {A B : FinMatrix k} (h : A ≤ B) : factor • A ≤ factor • B := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp h).rsmul factorPositive
  have accepted (seed : Fin draws → Ω) (pass : ¬ rejected seed) (spec : ¬ tail seed) :
      roundedSpectralSuccess coords (resample edges scores draws (sampleTape ∘ seed))
        accept ε ((draws : ℝ) * γ) := by
    have hDraws : ∀ j, draw (seed j) ≠ none := Classical.byContradiction pass
    have hChoice (j : Fin draws) : ∃ i, draw (seed j) = some i := by
      cases h : draw (seed j) with
      | none => exact False.elim (hDraws j h)
      | some i => exact ⟨i, rfl⟩
    choose chosen hChosen using hChoice
    obtain ⟨out, outEq, below, above⟩ :=
      resample_matrix_of_choices coords edges scores draws (sampleTape ∘ seed) chosen hChosen
        positiveScores positiveDraws fits psd γ gridEnvelope bound hb
    have hLow : ((1 - ε) * (draws : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum X seed :=
      Classical.byContradiction fun h => spec (Or.inl h)
    have hHigh : sampledMatrixSum X seed ≤ ((1 + ε) * (draws : ℝ) * μ) • (1 : FinMatrix k) :=
      Classical.byContradiction fun h => spec (Or.inr h)
    have lower := scaleMono hLow
    have upper := scaleMono hHigh
    rw [smul_smul, adjust] at lower upper
    exact ⟨out, outEq, lower.trans above, below.trans upper⟩
  have included (seed : Fin draws → Ω)
      (bad : ¬ roundedSpectralSuccess coords (resample edges scores draws (sampleTape ∘ seed))
        accept ε ((draws : ℝ) * γ)) : rejected seed ∨ tail seed := by
    by_cases hr : rejected seed
    · exact Or.inl hr
    · by_cases ht : tail seed
      · exact Or.inr ht
      · exact (bad (accepted seed hr ht)).elim
  refine (seedChance_mono included).trans ((seedChance_or rejected tail).trans (add_le_add ?_ ?_))
  · exact (resample_any_reject scores positive width cap draws).le
  · exact resampleIndex_spectral_failure hk scores positive width _ positiveScores unit
      (fun i => by
        rw [occurrencePiece_eq_smul]
        exact (psd i).rsmul (by unfold ConductanceEdge.weight; positivity))
      bound hb envelope cap draws ε hε hε₁

/-- Conditional on the realized elimination prefix and successful
leverage estimation, the finite-word budget applies to the output of
the complete indexed reduction on this same table. -/
theorem reduce_rounded_output_failure {p q : ℕ} (hk : 0 < k)
    (edges : Array (PivotEdge n p q)) (eligible : Array (Fin n)) (allowance : ℕ)
    (pivotWords : Fin eligible.size → StepWords b) (grid : ℤ)
    (coords : Fin n → Fin k → ℝ) (table : Array (ConductanceEdge (Fin n) w))
    (tableEq : snapshot ((build edges).run eligible allowance pivotWords) grid = some table)
    (unit : (observedHistory (build edges) eligible allowance pivotWords grid w coords).graph eligible.size = 1)
    (leverage : (rows : Array (ConductanceEdge (Fin n) w)) → Option (Vector ℕ rows.size))
    (scores : Vector ℕ table.size) (scoreEq : leverage table = some scores)
    (positive : 0 < (resampleSampler scores).total) (width : (resampleSampler scores).total ≤ 2 ^ b)
    (positiveScores : ∀ i : Fin table.size, 0 < scores[i])
    (psd : ∀ i : Fin table.size, (unitIncidence coords table[i].source table[i].target).PosSemidef)
    (bound γ : ℝ) (hb : 0 < bound)
    (envelope : ∀ i : Fin table.size,
      occurrencePiece coords table[i] ≤ (bound * (scores[i] : ℝ)) • (1 : FinMatrix k))
    (gridEnvelope : ∀ i : Fin table.size,
      unitIncidence coords table[i].source table[i].target ≤ γ • (1 : FinMatrix k))
    (cap draws : ℕ) (positiveDraws : 0 < draws)
    (fits : ∀ i : Fin table.size,
      table[i].word.toNat * (resampleSampler scores).total / (draws * scores[i]) < 2 ^ w)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Ω := Fin cap → Fin (2 ^ b)
    let accept := 1 - sampleReject scores b ^ cap
    let μ := accept / (bound * (resampleSampler scores).total)
    seedChance (fun seed : Fin draws → Ω =>
      ¬ roundedSpectralSuccess coords
        (reduce edges eligible allowance pivotWords grid leverage draws (sampleTape ∘ seed)).1
        accept ε ((draws : ℝ) * γ)) ≤
      (1 - accept ^ draws) + 2 * (k : ℝ) * Real.exp (-(draws : ℝ) * μ * ε ^ 2 / 4) := by
  have hRun (seed : Fin draws → (Fin cap → Fin (2 ^ b))) :
      (reduce edges eligible allowance pivotWords grid leverage draws (sampleTape ∘ seed)).1 =
        resample table scores draws (sampleTape ∘ seed) := by
    simp only [reduce_snapshot, runPrefix_final, tableEq, Option.bind_some, scoreEq]
  have sumUnit :=
    (observedHistory_sum_occurrences edges eligible allowance pivotWords grid coords table tableEq).trans unit
  simpa only [hRun] using
    resample_output_failure hk coords table scores positive width positiveScores sumUnit psd bound γ hb
      envelope gridEnvelope cap draws positiveDraws fits ε hε hε₁

end IndexedPivotGraph
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
