module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotGraph
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TicketSpectralSampling
import Mathlib.Tactic.FieldSimp

/-!

# Spectral samples from the production ticket tree
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

namespace IndexedPivotGraph

variable {m b k : ℕ}

/-- The proof distribution for one capped tape used by the resampler. -/
def sampleTape {d : ℕ} (seed : Fin d → Fin (2 ^ b)) : List (BitVec b) :=
  List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i)

/-- Per-word rejection probability for the tree used by the resampler. -/
noncomputable def sampleReject (scores : Vector ℕ m) (b : ℕ) : ℝ :=
  let total := (resampleSampler scores).total
  ((2 ^ b - (2 ^ b / total) * total : ℕ) : ℝ) / (2 ^ b : ℝ)

/-- Compute the expectation of the actual finite resampling draw.
The score of an occurrence contributes separately even when another
occurrence has the same endpoints and conductance. -/
theorem resampleIndex_mean (scores : Vector ℕ m)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b) (cap : ℕ)
    (f : Option (Fin m) → ℝ) :
    seedMean (fun seed : Fin cap → Fin (2 ^ b) =>
      f (resampleIndex (resampleSampler scores) (sampleTape seed))) =
      (1 - sampleReject scores b ^ cap) *
        (∑ i : Fin m, (scores[i] : ℝ) * f (some i)) / (resampleSampler scores).total +
      sampleReject scores b ^ cap * f none := by
  let height := Nat.log2 m + 1
  have hCap : m ≤ 2 ^ height := Nat.lt_log2_self.le
  have hCons := (ScoreTree.install_shape scores height).1
  unfold sampleReject resampleIndex sampleTape
  rw [← show (resampleSampler scores).weighted f = _ from ScoreTree.install_weighted scores height hCap f]
  exact drawScoreTree_mean (resampleSampler scores) hCons positive width cap f

/-- The rejected branch of the actual sampler has its literal
finite-tape probability. This event is charged separately from
the matrix tail bound. -/
theorem resampleIndex_reject (scores : Vector ℕ m)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b) (cap : ℕ) :
    seedChance (fun seed : Fin cap → Fin (2 ^ b) =>
      resampleIndex (resampleSampler scores) (sampleTape seed) = none) =
      sampleReject scores b ^ cap := by
  classical
  let indicator (choice : Option (Fin m)) : ℝ :=
    @ite ℝ (choice = none) (Classical.propDecidable _) 1 0
  have law := resampleIndex_mean scores positive width cap indicator
  simpa [indicator, seedChance] using law

/-- The pre-quantization matrix determined by an actual resampling
address. A rejected tape contributes zero to the spectral proof. -/
noncomputable def resampleMatrix (scores : Vector ℕ m) (piece : Fin m → FinMatrix k)
    (bound : ℝ) (choice : Option (Fin m)) : FinMatrix k :=
  choice.elim 0 fun i => (bound * (scores[i] : ℝ))⁻¹ • piece i

/-- A finite tape draws a bounded matrix. Its importance denominator
uses the score of the occurrence actually returned by the sampler. -/
theorem resampleMatrix_bounds (scores : Vector ℕ m) (piece : Fin m → FinMatrix k)
    (positiveScores : ∀ i : Fin m, 0 < scores[i]) (hPSD : ∀ i, (piece i).PosSemidef)
    (bound : ℝ) (hb : 0 < bound)
    (envelope : ∀ i, piece i ≤ (bound * (scores[i] : ℝ)) • (1 : FinMatrix k))
    (choice : Option (Fin m)) :
    (resampleMatrix scores piece bound choice).PosSemidef ∧
      resampleMatrix scores piece bound choice ≤ 1 := by
  cases choice with
  | none => exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one.nonneg⟩
  | some i =>
    let a := bound * (scores[i] : ℝ)
    have ha : 0 < a := mul_pos hb (by exact_mod_cast positiveScores i)
    refine ⟨(hPSD i).rsmul (inv_nonneg.mpr ha.le), ?_⟩
    have h := (Matrix.le_iff.mp (envelope i)).rsmul (inv_nonneg.mpr ha.le)
    rw [Matrix.le_iff]
    change (1 - a⁻¹ • piece i).PosSemidef
    change (a⁻¹ • (a • (1 : FinMatrix k) - piece i)).PosSemidef at h
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using h

private theorem resampleMatrix_weighted (scores : Vector ℕ m) (piece : Fin m → FinMatrix k)
    (positiveScores : ∀ i : Fin m, 0 < scores[i]) (normalized : (∑ i, piece i) = 1)
    (bound : ℝ) (hb : 0 < bound) :
    (∑ i : Fin m, (scores[i] : ℝ) • resampleMatrix scores piece bound (some i)) =
      bound⁻¹ • (1 : FinMatrix k) := by
  rw [← normalized, smul_sum]
  apply sum_congr rfl
  intro i _
  change (scores[i] : ℝ) • ((bound * (scores[i] : ℝ))⁻¹ • piece i) = _
  rw [smul_smul]
  have hscore : (scores[i] : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast positiveScores i)
  congr 1
  field_simp

/-- The accepted mass multiplies the isotropic mean. This statement
uses the physical word tape and the production score-tree descent. -/
theorem resampleMatrix_mean (scores : Vector ℕ m) (piece : Fin m → FinMatrix k)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b)
    (positiveScores : ∀ i : Fin m, 0 < scores[i]) (normalized : (∑ i, piece i) = 1)
    (bound : ℝ) (hb : 0 < bound) (cap : ℕ) :
    let Ω := Fin cap → Fin (2 ^ b)
    let μ := (1 - sampleReject scores b ^ cap) / (bound * (resampleSampler scores).total)
    (∑ seed : Ω, resampleMatrix scores piece bound
      (resampleIndex (resampleSampler scores) (sampleTape seed))) =
      ((Fintype.card Ω : ℝ) * μ) • (1 : FinMatrix k) := by
  let Ω := Fin cap → Fin (2 ^ b)
  let X (seed : Ω) := resampleMatrix scores piece bound
    (resampleIndex (resampleSampler scores) (sampleTape seed))
  let W (choice : Option (Fin m)) := resampleMatrix scores piece bound choice
  let N : ℝ := Fintype.card Ω
  let S : ℝ := (resampleSampler scores).total
  let accepted := 1 - sampleReject scores b ^ cap
  let μ := accepted / (bound * S)
  have hN : 0 < N := by dsimp [N, Ω]; positivity
  have hS : 0 < S := by
    dsimp only [S]
    exact_mod_cast positive
  have hW := resampleMatrix_weighted scores piece positiveScores normalized bound hb
  change (∑ seed : Ω, X seed) = (N * μ) • (1 : FinMatrix k)
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have law := resampleIndex_mean scores positive width cap (fun c => (W c i j).re)
    have weighted : (∑ a : Fin m, (scores[a] : ℝ) * (W (some a) i j).re) =
        ((bound⁻¹ • (1 : FinMatrix k)) i j).re := by
      simpa only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Complex.smul_re,
        smul_eq_mul, W] using congrArg (fun (M : FinMatrix k) => (M i j).re) hW
    change seedMean (fun seed : Ω => (X seed i j).re) = _ at law
    rw [weighted] at law
    simp only [seedMean, W, resampleMatrix, Option.elim_none, Matrix.zero_apply, Complex.zero_re,
      mul_zero, add_zero, Matrix.smul_apply, Complex.smul_re, smul_eq_mul] at law
    simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
    have eqn := (div_eq_iff hN.ne').mp law
    change (∑ x : Ω, (X x i j).re) = _ at eqn
    rw [eqn]
    dsimp only [μ, accepted]
    field_simp [hb.ne', hS.ne']
    ring
  · have law := resampleIndex_mean scores positive width cap (fun c => (W c i j).im)
    have weighted : (∑ a : Fin m, (scores[a] : ℝ) * (W (some a) i j).im) =
        ((bound⁻¹ • (1 : FinMatrix k)) i j).im := by
      simpa only [Matrix.sum_apply, Complex.im_sum, Matrix.smul_apply, Complex.smul_im,
        smul_eq_mul, W] using congrArg (fun (M : FinMatrix k) => (M i j).im) hW
    change seedMean (fun seed : Ω => (X seed i j).im) = _ at law
    rw [weighted] at law
    simp only [seedMean, W, resampleMatrix, Option.elim_none, Matrix.zero_apply, Complex.zero_im,
      mul_zero, add_zero, Matrix.smul_apply, Complex.smul_im, smul_eq_mul] at law
    simp only [Matrix.sum_apply, Complex.im_sum, Matrix.smul_apply, Complex.smul_im, smul_eq_mul]
    have eqn := (div_eq_iff hN.ne').mp law
    change (∑ x : Ω, (X x i j).im) = _ at eqn
    rw [eqn]
    dsimp only [μ, accepted]
    field_simp [hb.ne', hS.ne']
    ring

/-- Concentration for the literal independently addressed word tapes,
with rejection mass included in the mean. This is the spectral event
before the output weights are rounded onto the conductance grid. -/
theorem resampleIndex_spectral_failure (hk : 0 < k) (scores : Vector ℕ m)
    (positive : 0 < (resampleSampler scores).total)
    (width : (resampleSampler scores).total ≤ 2 ^ b)
    (piece : Fin m → FinMatrix k) (positiveScores : ∀ i : Fin m, 0 < scores[i])
    (normalized : (∑ i, piece i) = 1) (hPSD : ∀ i, (piece i).PosSemidef)
    (bound : ℝ) (hb : 0 < bound)
    (envelope : ∀ i, piece i ≤ (bound * (scores[i] : ℝ)) • (1 : FinMatrix k))
    (cap draws : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Ω := Fin cap → Fin (2 ^ b)
    let μ := (1 - sampleReject scores b ^ cap) / (bound * (resampleSampler scores).total)
    let X (seed : Ω) := resampleMatrix scores piece bound
      (resampleIndex (resampleSampler scores) (sampleTape seed))
    seedChance (fun seed : Fin draws → Ω =>
      ¬ ((1 - ε) * (draws : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum X seed ∨
      ¬ sampledMatrixSum X seed ≤ ((1 + ε) * (draws : ℝ) * μ) • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (-(draws : ℝ) * μ * ε ^ 2 / 4) := by
  let Ω := Fin cap → Fin (2 ^ b)
  let : Nonempty Ω := ⟨fun _ => ⟨0, by positivity⟩⟩
  have rejectBound : sampleReject scores b ≤ 1 := by
    unfold sampleReject
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le _ _)
  have rejectNonnegative : 0 ≤ sampleReject scores b := by unfold sampleReject; positivity
  have hMean := resampleMatrix_mean scores piece positive width positiveScores normalized bound hb cap
  apply finite_matrix_spectral_failure hk _
    (fun _ => resampleMatrix_bounds scores piece positiveScores hPSD bound hb envelope _) _
    (div_nonneg (sub_nonneg.mpr (pow_le_one₀ rejectNonnegative rejectBound)) (by positivity))
    hMean draws ε hε hε₁

end IndexedPivotGraph
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
