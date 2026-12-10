module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SketchConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!

# One seed for all pairs
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {n d w : ℕ} {V : Type} [Fintype V]

/-- An endpoint's stored sketch coordinates are computed using the shared sign matrix. -/
def wordSketch (seed : Fin d → Fin n → Bool) (z : V → Fin n → BitVec w) (v : V) :
    Fin d → ℤ :=
  fun i => signedWordRow (seed i) (z v)

omit [Fintype V] in
/-- No signed subtraction wraps, and the distance between stored rows uses the actual
word computations for both endpoints. -/
theorem wordSketch_dist (seed : Fin d → Fin n → Bool) (z : V → Fin n → BitVec w) (s t : V) :
    (∑ i, ((wordSketch seed z s i - wordSketch seed z t i : ℤ) : ℝ) ^ 2) =
      sketchEnergy seed (fun e => ((z s e).toInt : ℝ) - ((z t e).toInt : ℝ)) := by
  simp only [wordSketch, Int.cast_sub, signedWordRow_refines, sketchEnergy, signedRow, mul_sub, sum_sub_distrib]

/-- A failure means that a realized distance lies outside the two allowed inequalities.
Strict inequalities make exact zero distances succeed automatically. -/
def sketchPairFails (d : ℕ) (ε target observed : ℝ) : Prop :=
  observed < (1 - ε) * (d : ℝ) * target ∨ (1 + ε) * (d : ℝ) * target < observed

/-- The same finite sign matrix simultaneously controls every endpoint pair in a
literal table of signed words, with a failure bound exponential in its row count. -/
theorem wordSketch_allPairs (z : V → Fin n → BitVec w) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin d → Fin n → Bool => ∃ s t : V,
      sketchPairFails d ε (∑ e, (((z s e).toInt : ℝ) - ((z t e).toInt : ℝ)) ^ 2)
        (∑ i, ((wordSketch seed z s i - wordSketch seed z t i : ℤ) : ℝ) ^ 2)) ≤
      (Fintype.card V : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) := by
  let fail (p : V × V) (seed : Fin d → Fin n → Bool) :=
    sketchPairFails d ε (∑ e, (((z p.1 e).toInt : ℝ) - ((z p.2 e).toInt : ℝ)) ^ 2)
      (∑ i, ((wordSketch seed z p.1 i - wordSketch seed z p.2 i : ℤ) : ℝ) ^ 2)
  have hEach (p : V × V) :
      seedChance (fail p) ≤ 2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by
    simp only [fail, wordSketch_dist, sketchPairFails]
    exact sketchEnergy_failure _ ε hε hε₁
  calc
    _ ≤ seedChance (fun seed => ∃ p, fail p seed) :=
      seedChance_mono fun _ ⟨s, t, h⟩ => ⟨(s, t), h⟩
    _ ≤ ∑ p, seedChance (fail p) := seedChance_exists _
    _ ≤ ∑ _ : V × V, 2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := sum_le_sum fun p _ => hEach p
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← pow_two]

/-- Applying the same projection to the exact edge-space Green embedding controls
all grounded pair resistances on one event. -/
theorem greenSketch_allPairs {w : ℕ} (edges : Fin n → ConductanceEdge V w) (g : V)
    (green : V → V → ℝ) (hGround : ∀ v, green v g = 0)
    (hSolve : ∀ v f, f g = 0 → edgeBilinear edges (green v) f = f v)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin d → Fin n → Bool => ∃ s t : V,
      sketchPairFails d ε ((green s s - green t s) - (green s t - green t t))
        (sketchEnergy seed (fun i =>
          edgeEmbedding edges (green s) i - edgeEmbedding edges (green t) i))) ≤
      (Fintype.card V : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) := by
  let fail (p : V × V) (seed : Fin d → Fin n → Bool) :=
    sketchPairFails d ε ((green p.1 p.1 - green p.2 p.1) - (green p.1 p.2 - green p.2 p.2))
      (sketchEnergy seed (fun i =>
        edgeEmbedding edges (green p.1) i - edgeEmbedding edges (green p.2) i))
  have hEach (p : V × V) :
      seedChance (fail p) ≤ 2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by
    have hr := grounded_green_embedding edges g green hGround hSolve p.1 p.2
    rw [EuclideanSpace.norm_sq_eq] at hr
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hr
    dsimp only [fail]
    rw [← hr]
    exact sketchEnergy_failure _ ε hε hε₁
  calc
    _ ≤ seedChance (fun seed => ∃ p, fail p seed) :=
      seedChance_mono fun _ ⟨s, t, h⟩ => ⟨(s, t), h⟩
    _ ≤ ∑ p, seedChance (fail p) := seedChance_exists _
    _ ≤ ∑ _ : V × V, 2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := sum_le_sum fun p _ => hEach p
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← pow_two]

/-- The row count for simultaneous accuracy depends only on vertex count,
distortion and failure budget. The dimension of the input vectors is absent. -/
theorem sketchRows_enough [Nonempty V] (d : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (hRows : Real.log (2 * (Fintype.card V : ℝ) ^ 2 / δ) ≤ (d : ℝ) * ε ^ 2 / 16) :
    (Fintype.card V : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) ≤ δ := by
  let C := 2 * (Fintype.card V : ℝ) ^ 2
  have hCard : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hC : 0 < C := by dsimp [C]; positivity
  have he : Real.exp (-(d : ℝ) * ε ^ 2 / 16) ≤ Real.exp (-Real.log (C / δ)) := by
    apply Real.exp_le_exp.mpr
    dsimp [C]
    linarith only [hRows]
  calc
    _ = C * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by dsimp [C]; ring
    _ ≤ C * Real.exp (-Real.log (C / δ)) := mul_le_mul_of_nonneg_left he hC.le
    _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hδ)]; field_simp

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
