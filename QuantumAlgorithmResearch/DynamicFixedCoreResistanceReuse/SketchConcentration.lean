module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SignedSketch
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteSeedProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp

/-!

# Two-sided concentration of independent signed projection rows
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

private theorem seedMean_bool (f : Bool → ℝ) :
    seedMean f = (f false + f true) / 2 := by
  simp [seedMean, Fintype.univ_bool, add_comm]

private theorem split_signedRow {n : ℕ} (x : Fin (n + 1) → ℝ) (b : Bool)
    (tail : Fin n → Bool) :
    signedRow (Fin.cons b tail) x = realSign b * x 0 + signedRow tail (fun i => x i.succ) := by
  simp [signedRow, Fin.sum_univ_succ]

/-- Averaging the square-exponential over a single sign produces a cosh factor.
The bound applies to both positive and negative tilts. -/
private theorem oneSign_squareExp (a u t : ℝ) :
    (Real.exp (t * (-a + u) ^ 2) + Real.exp (t * (a + u) ^ 2)) / 2 ≤
      Real.exp (t * a ^ 2) * Real.exp ((t + 2 * t ^ 2 * a ^ 2) * u ^ 2) := by
  have hn : t * (-a + u) ^ 2 = t * (a ^ 2 + u ^ 2) + -(2 * t * a * u) := by ring
  have hp : t * (a + u) ^ 2 = t * (a ^ 2 + u ^ 2) + 2 * t * a * u := by ring
  calc
    _ = Real.exp (t * (a ^ 2 + u ^ 2)) * Real.cosh (2 * t * a * u) := by
      rw [hn, hp, Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ Real.exp (t * (a ^ 2 + u ^ 2)) * Real.exp ((2 * t * a * u) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The elementary induction keeps the squared-tilt error bounded uniformly over all
dimensions. Its coefficient gives usable Chernoff rates on either side. -/
private theorem squareTilt_step (A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hWidth : |t| * (A + B) ≤ 1 / 4) :
    let tilted := t + 2 * t ^ 2 * A
    |tilted| * B ≤ 1 / 4 ∧
      t * A + (tilted * B + 4 * tilted ^ 2 * B ^ 2) ≤
        t * (A + B) + 4 * t ^ 2 * (A + B) ^ 2 := by
  dsimp only
  let tilted := t + 2 * t ^ 2 * A
  have hBWidth : |t| * B ≤ 1 / 4 := by
    have := mul_nonneg (abs_nonneg t) hA
    linarith only [hWidth, this]
  have hAWidth := mul_le_mul_of_nonneg_left (show 2 * (|t| * B) ≤ 1 / 2 by linarith)
    (show 0 ≤ |t| * A by positivity)
  have hStep : |tilted| * B ≤ |t| * (B + A / 2) := by
    have h := mul_le_mul_of_nonneg_right (abs_add_le t (2 * t ^ 2 * A)) hB
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2 * A)] at h
    rw [← sq_abs t] at h
    dsimp [tilted]
    rw [← sq_abs t]
    nlinarith only [h, hAWidth]
  constructor
  · exact hStep.trans ((mul_le_mul_of_nonneg_left
      (show B + A / 2 ≤ A + B by linarith) (abs_nonneg t)).trans hWidth)
  · have hSquared := pow_le_pow_left₀ (show 0 ≤ |tilted| * B by positivity) hStep 2
    simp only [mul_pow, sq_abs] at hSquared
    change t * A + (tilted * B + 4 * tilted ^ 2 * B ^ 2) ≤
      t * (A + B) + 4 * t ^ 2 * (A + B) ^ 2
    have hAB : 0 ≤ t ^ 2 * A * B := by positivity
    have hAA : 0 ≤ t ^ 2 * A ^ 2 := by positivity
    dsimp only [tilted] at hSquared ⊢
    nlinarith only [hSquared, hAB, hAA]

/-- For one literal row of finite random bits, the MGF of the squared signed
projection is bounded in a neighborhood independent of the edge count. -/
theorem signedSquare_mgf (n : ℕ) (x : Fin n → ℝ) (t : ℝ)
    (hWidth : |t| * (∑ i, x i ^ 2) ≤ 1 / 4) :
    seedMean (fun b : Fin n → Bool => Real.exp (t * signedRow b x ^ 2)) ≤
      Real.exp (t * (∑ i, x i ^ 2) + 4 * t ^ 2 * (∑ i, x i ^ 2) ^ 2) := by
  induction n generalizing t with
  | zero =>
    simp [seedMean, signedRow]
  | succ n ih =>
    let y (i : Fin n) := x i.succ
    let a := x 0
    let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))
    let B := ∑ i, y i ^ 2
    let t' := t + 2 * t ^ 2 * a ^ 2
    have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
    have hSplit : (∑ i, x i ^ 2) = a ^ 2 + B := Fin.sum_univ_succ _
    obtain ⟨hSmall, hStep⟩ := squareTilt_step (a ^ 2) B t (sq_nonneg _) hB (hSplit ▸ hWidth)
    rw [← seedMean_equiv e,
      seedMean_prod (fun b tag => Real.exp (t * signedRow (e (b, tag)) x ^ 2)), hSplit]
    calc
      _ ≤ seedMean (fun b : Fin n → Bool =>
          Real.exp (t * a ^ 2) * Real.exp (t' * (signedRow b y) ^ 2)) := by
        apply seedMean_mono
        intro b
        change seedMean (fun tag : Bool => Real.exp (t * signedRow (Fin.cons tag b) x ^ 2)) ≤ _
        rw [seedMean_bool]
        simpa only [split_signedRow, realSign, Bool.false_eq_true, ↓reduceIte,
          neg_one_mul, one_mul] using oneSign_squareExp a (signedRow b y) t
      _ ≤ Real.exp (t * a ^ 2) * Real.exp (t' * B + 4 * t' ^ 2 * B ^ 2) := by
        rw [seedMean_mul]
        exact mul_le_mul_of_nonneg_left (ih y t' hSmall) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        exact hStep

/-- The squared row scores actually computed from the matrix of random sign bits. -/
noncomputable def sketchEnergy {n d : ℕ} (seed : Fin d → Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i, signedRow (seed i) x ^ 2

private theorem sketchEnergy_mgf {n d : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (hWidth : |t| * (∑ i, x i ^ 2) ≤ 1 / 4) :
    seedMean (fun seed : Fin d → Fin n → Bool => Real.exp (t * sketchEnergy seed x)) ≤
      Real.exp ((d : ℝ) * (t * (∑ i, x i ^ 2) + 4 * t ^ 2 * (∑ i, x i ^ 2) ^ 2)) := by
  have hFactor :
      seedMean (fun seed : Fin d → Fin n → Bool => Real.exp (t * sketchEnergy seed x)) =
        seedMean (fun b : Fin n → Bool => Real.exp (t * signedRow b x ^ 2)) ^ d := by
    simp only [sketchEnergy, mul_sum, Real.exp_sum]
    rw [seedMean_pi (fun (_ : Fin d) (r : Fin n → Bool) => Real.exp (t * signedRow r x ^ 2))]
    simp
  rw [hFactor, Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · unfold seedMean
    positivity
  · exact signedSquare_mgf n x t hWidth

/-- A single execution fails a pairwise squared-distance test with probability at
most `2 exp (-d ε²/16)`, uniformly over all input dimensions and vectors. -/
theorem sketchEnergy_failure {n d : ℕ} (x : Fin n → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin d → Fin n → Bool =>
      sketchEnergy seed x < (1 - ε) * (d : ℝ) * (∑ i, x i ^ 2) ∨
      (1 + ε) * (d : ℝ) * (∑ i, x i ^ 2) < sketchEnergy seed x) ≤
      2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by
  let W := ∑ i, x i ^ 2
  have hW₀ : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hW : 0 < W
  · let t := ε / (8 * W)
    have ht : 0 < t := by dsimp [t]; positivity
    have htw : t * W = ε / 8 := by dsimp [t]; field_simp
    have hSmall : |t| * W ≤ 1 / 4 := by rw [abs_of_pos ht, htw]; linarith
    have hSmallNeg : |-t| * W ≤ 1 / 4 := by rwa [abs_neg]
    have hSq : t ^ 2 * W ^ 2 = ε ^ 2 / 64 := by
      rw [← mul_pow, htw]
      ring
    have hUpper :
        seedChance (fun seed : Fin d → Fin n → Bool =>
          (1 + ε) * (d : ℝ) * W < sketchEnergy seed x) ≤
          Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by
      calc
        _ ≤ seedChance (fun seed : Fin d → Fin n → Bool =>
            t * ((1 + ε) * (d : ℝ) * W) ≤ t * sketchEnergy seed x) :=
          seedChance_mono fun _ h => mul_le_mul_of_nonneg_left h.le ht.le
        _ ≤ _ := (seedChance_exp_ge _ _).trans ?_
      have hM := sketchEnergy_mgf (d := d) x t hSmall
      refine (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      change -(t * ((1 + ε) * (d : ℝ) * W)) +
        (d : ℝ) * (t * W + 4 * t ^ 2 * W ^ 2) ≤ _
      nlinarith only [htw, hSq, congrArg (fun a : ℝ => (d : ℝ) * a) htw,
        congrArg (fun a : ℝ => (d : ℝ) * ε * a) htw,
        congrArg (fun a : ℝ => (d : ℝ) * a) hSq]
    have hLower :
        seedChance (fun seed : Fin d → Fin n → Bool =>
          sketchEnergy seed x < (1 - ε) * (d : ℝ) * W) ≤
          Real.exp (-(d : ℝ) * ε ^ 2 / 16) := by
      calc
        _ ≤ seedChance (fun seed : Fin d → Fin n → Bool =>
            -t * ((1 - ε) * (d : ℝ) * W) ≤ -t * sketchEnergy seed x) :=
          seedChance_mono fun _ h => mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr ht.le)
        _ ≤ _ := (seedChance_exp_ge _ _).trans ?_
      have hM := sketchEnergy_mgf (d := d) x (-t) hSmallNeg
      refine (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      change -(-t * ((1 - ε) * (d : ℝ) * W)) +
        (d : ℝ) * (-t * W + 4 * (-t) ^ 2 * W ^ 2) ≤ _
      nlinarith only [htw, hSq, congrArg (fun a : ℝ => (d : ℝ) * a) htw,
        congrArg (fun a : ℝ => (d : ℝ) * ε * a) htw,
        congrArg (fun a : ℝ => (d : ℝ) * a) hSq]
    exact (seedChance_or _ _).trans ((add_le_add hLower hUpper).trans_eq (by ring))
  · have hZero : W = 0 := le_antisymm (le_of_not_gt hW) hW₀
    have hx (i : Fin n) : x i = 0 := by
      have hi : x i ^ 2 ≤ W := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
      rw [hZero] at hi
      exact eq_zero_of_pow_eq_zero (le_antisymm hi (sq_nonneg _))
    change seedChance (fun seed : Fin d → Fin n → Bool =>
      sketchEnergy seed x < (1 - ε) * (d : ℝ) * W ∨
      (1 + ε) * (d : ℝ) * W < sketchEnergy seed x) ≤ _
    simp [seedChance, seedMean, sketchEnergy, signedRow, hx, hZero, Real.exp_nonneg]

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
