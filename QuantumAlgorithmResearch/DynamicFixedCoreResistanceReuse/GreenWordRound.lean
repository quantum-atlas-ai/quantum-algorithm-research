module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.DyadicWordEmbedding
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RationalGreen
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!

# Uniform finite-word precision for the reference solver
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {n m w : ℕ}

/-- Store the scaled rational Green value by integer flooring. The width and
scale are common parameters of the whole graph class. -/
def rationalGreenWord (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n) (q scale : ℕ)
    (v i : Fin n) : BitVec (q + 1) :=
  BitVec.ofInt _ ⌊(scale : ℚ) * rationalGreen edges g v i⌋

theorem rationalGreen_abs_le (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (v i : Fin n) :
    |(rationalGreen edges g v i : ℝ)| ≤ (L : ℝ) ^ 2 := by
  let f (j : Fin n) := (rationalGreen edges g v j : ℝ)
  obtain ⟨hGround, hSolve⟩ := rationalGreen_correct edges g L routes
  have hE : edgeEnergy edges f = f v := by
    rw [← hSolve v f (hGround v)]
    unfold edgeBilinear edgeEnergy
    exact sum_congr rfl fun e _ => by ring
  have hVoltage (j : Fin n) : |f j| ≤ (L : ℝ) * Real.sqrt (edgeEnergy edges f) := by
    obtain ⟨l, hl, route⟩ := routes j
    have h := route.voltage_le f
    rw [show f g = 0 from hGround v, zero_sub, abs_neg] at h
    have hcast : (l : ℝ) ≤ L := by exact_mod_cast hl
    exact h.trans (mul_le_mul_of_nonneg_right hcast (Real.sqrt_nonneg _))
  have hNonneg := edgeEnergy_nonneg edges f
  have hSqrt : Real.sqrt (edgeEnergy edges f) ≤ L := by
    by_contra! hL
    have hSq := Real.sq_sqrt hNonneg
    have hPos : 0 < Real.sqrt (edgeEnergy edges f) := (Nat.cast_nonneg _).trans_lt hL
    have hh := mul_lt_mul_of_pos_right hL hPos
    nlinarith only [hSq, hh, le_abs_self (f v), hVoltage v, hE]
  calc
    _ ≤ (L : ℝ) * Real.sqrt (edgeEnergy edges f) := hVoltage i
    _ ≤ (L : ℝ) ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hSqrt (Nat.cast_nonneg _)

theorem rationalGreenWord_error (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (q scale : ℕ) (hScale : 0 < scale)
    (hWidth : (scale : ℝ) * (L : ℝ) ^ 2 + 1 ≤ 2 ^ q) (v i : Fin n) :
    |decodedPotential scale (rationalGreenWord edges g q scale v) i - (rationalGreen edges g v i : ℝ)| ≤
      1 / (scale : ℝ) := by
  let y : ℝ := (rationalGreen edges g v i : ℝ)
  let x : ℚ := (scale : ℚ) * rationalGreen edges g v i
  let z := Int.floor x
  have hx : (x : ℝ) = (scale : ℝ) * y := by simp [x, y]
  have hz : Int.floor (x : ℝ) = z := Rat.floor_cast x
  have hFloor := Int.floor_le (x : ℝ)
  have hNext := Int.lt_floor_add_one (x : ℝ)
  rw [hz, hx] at hFloor hNext
  have hBound := abs_le.mp (rationalGreen_abs_le edges g L routes v i)
  have hScale' : (0 : ℝ) < scale := by exact_mod_cast hScale
  have hLow : -((2 : ℤ) ^ q) ≤ z := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    have hh := mul_le_mul_of_nonneg_left hBound.1 hScale'.le
    linarith only [hh, hWidth, hNext]
  have hHigh : z < (2 : ℤ) ^ q := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    have hh := mul_le_mul_of_nonneg_left hBound.2 hScale'.le
    linarith only [hh, hWidth, hFloor]
  have hWord : (rationalGreenWord edges g q scale v i).toInt = z := by
    unfold rationalGreenWord
    exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) hLow hHigh
  rw [decodedPotential, hWord]
  change |(z : ℝ) / (scale : ℝ) - y| ≤ 1 / (scale : ℝ)
  have hl : y - 1 / (scale : ℝ) ≤ (z : ℝ) / (scale : ℝ) := by
    apply (le_div_iff₀ hScale').mpr
    rw [sub_mul, div_mul_cancel₀ _ hScale'.ne', mul_comm y]
    linarith only [hNext]
  have hu : (z : ℝ) / (scale : ℝ) ≤ y := (div_le_iff₀ hScale').mpr (by rwa [mul_comm y])
  exact abs_le.mpr ⟨by linarith only [hl], (sub_nonpos.mpr hu).trans (by positivity)⟩

/-- The physical energy of the exact dipole is the target of the finite
embedder. It is the Green readout, with no supplied nonlinear solver. -/
noncomputable def referenceResistance (edges : Fin m → ConductanceEdge (Fin n) w)
    (g s t : Fin n) : ℝ :=
  edgeEnergy edges ((fun i => (rationalGreen edges g s i : ℝ)) -
    (fun i => (rationalGreen edges g t i : ℝ)))

theorem referenceResistance_readout (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s t : Fin n) :
    referenceResistance edges g s t =
      ((rationalGreen edges g s s : ℝ) - (rationalGreen edges g t s : ℝ)) -
      ((rationalGreen edges g s t : ℝ) - (rationalGreen edges g t t : ℝ)) := by
  obtain ⟨hg, hsolve⟩ := rationalGreen_correct edges g L routes
  exact (edgeEmbedding_dist_sq edges _ _).symm.trans (grounded_green_embedding edges g _ hg hsolve s t)

private theorem embedding_norm_sq (edges : Fin m → ConductanceEdge (Fin n) w) (x : Fin n → ℝ) :
    ‖edgeEmbedding edges x‖ ^ 2 = edgeEnergy edges x := by
  have hZero : edgeEmbedding edges 0 = 0 := by
    ext i
    simp [edgeEmbedding]
  simpa only [hZero, sub_zero] using edgeEmbedding_dist_sq edges x 0

/-- A grounded test potential with a unit endpoint gap gives a lower bound
from the total stored conductance. -/
theorem referenceResistance_lower (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (s t : Fin n) (hst : s ≠ t) :
    1 ≤ (∑ e, (edges e).weight) * referenceResistance edges g s t := by
  obtain ⟨_, hsolve⟩ := rationalGreen_correct edges g L routes
  let u (i : Fin n) : ℝ := if i = s then 1 else 0
  let y (i : Fin n) := u i - u g
  let f := (fun i => (rationalGreen edges g s i : ℝ)) - (fun i => (rationalGreen edges g t i : ℝ))
  have hy : y g = 0 := sub_self _
  have hb : edgeBilinear edges f y = 1 := by
    have h : edgeBilinear edges f y =
        edgeBilinear edges (fun i => (rationalGreen edges g s i : ℝ)) y -
        edgeBilinear edges (fun i => (rationalGreen edges g t i : ℝ)) y := by
      unfold edgeBilinear
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      simp only [f, Pi.sub_apply]
      ring
    rw [h, hsolve s y hy, hsolve t y hy]
    simp [y, u, Ne.symm hst]
  have hY : edgeEnergy edges y ≤ ∑ e, (edges e).weight := by
    unfold edgeEnergy
    refine sum_le_sum fun e _ => ?_
    have hDiff : (y (edges e).source - y (edges e).target) ^ 2 ≤ 1 := by
      rw [show y (edges e).source - y (edges e).target = u (edges e).source - u (edges e).target by
        dsimp only [y]
        ring]
      by_cases h1 : (edges e).source = s <;> by_cases h2 : (edges e).target = s <;> norm_num [u, h1, h2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hDiff (edges e).weight_nonneg
  let a (e : Fin m) := Real.sqrt (edges e).weight * (f (edges e).source - f (edges e).target)
  let b (e : Fin m) := Real.sqrt (edges e).weight * (y (edges e).source - y (edges e).target)
  have hProd : (∑ e, a e * b e) = edgeBilinear edges f y := by
    unfold edgeBilinear
    refine sum_congr rfl fun e _ => ?_
    dsimp [a, b]
    rw [show ∀ A B C : ℝ, A * B * (A * C) = A ^ 2 * B * C by intros; ring,
      Real.sq_sqrt (edges e).weight_nonneg]
  have hSquares (x : Fin n → ℝ) :
      (∑ e, (Real.sqrt (edges e).weight * (x (edges e).source - x (edges e).target)) ^ 2) =
        edgeEnergy edges x := by
    simp only [mul_pow, Real.sq_sqrt (ConductanceEdge.weight_nonneg _), edgeEnergy]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m)) a b
  rw [hProd, hb] at hC
  change (1 : ℝ) ^ 2 ≤ (∑ e, a e ^ 2) * (∑ e, b e ^ 2) at hC
  rw [show (∑ e, a e ^ 2) = _ from hSquares f, show (∑ e, b e ^ 2) = _ from hSquares y, one_pow] at hC
  rw [mul_comm]
  exact hC.trans (mul_le_mul_of_nonneg_left hY (edgeEnergy_nonneg edges f))

/-- Finite-word Green rounding preserves every pair energy when the scale is
chosen before seeing the edge table. The scale uses only (m), (w), and the
requested error. -/
theorem roundedGreenEnergy (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l) (q scale : ℕ) (hScale : 0 < scale)
    (hWidth : (scale : ℝ) * (L : ℝ) ^ 2 + 1 ≤ 2 ^ q)
    (η : ℝ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hPrecision : 4 * (m : ℝ) * 2 ^ w ≤ η * scale)
    (s t : Fin n) :
    let x := decodedPotential scale (rationalGreenWord edges g q scale s) -
      decodedPotential scale (rationalGreenWord edges g q scale t)
    (1 - η) ^ 2 * referenceResistance edges g s t ≤ edgeEnergy edges x ∧
      edgeEnergy edges x ≤ (1 + η) ^ 2 * referenceResistance edges g s t := by
  by_cases hst : s = t
  · subst t
    simp [referenceResistance, edgeEnergy]
  let W := ∑ e, (edges e).weight
  let R := referenceResistance edges g s t
  let y := (fun i => (rationalGreen edges g s i : ℝ)) - (fun i => (rationalGreen edges g t i : ℝ))
  let x := decodedPotential scale (rationalGreenWord edges g q scale s) -
    decodedPotential scale (rationalGreenWord edges g q scale t)
  have hScale' : (0 : ℝ) < scale := by exact_mod_cast hScale
  have hR : 0 ≤ R := edgeEnergy_nonneg edges y
  have hWR : 1 ≤ W * R := referenceResistance_lower edges g L routes s t hst
  have hW : 0 < W := by
    by_contra! h
    exact (not_le.mpr (by norm_num : (0 : ℝ) < 1)) (hWR.trans (mul_nonpos_of_nonpos_of_nonneg h hR))
  have hWmax : W ≤ (m : ℝ) * 2 ^ w := by
    calc
      _ ≤ ∑ _ : Fin m, (2 : ℝ) ^ w := sum_le_sum fun e _ => by
        unfold ConductanceEdge.weight
        exact_mod_cast (edges e).word.isLt.le
      _ = _ := by simp
  let Δ := 4 / (scale : ℝ)
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hPrecision' : Δ * W ≤ η := by
    rw [show Δ * W = 4 * W / (scale : ℝ) by dsimp [Δ]; ring]
    apply (div_le_iff₀ hScale').mpr
    exact (mul_le_mul_of_nonneg_left hWmax (by norm_num)).trans (by simpa only [mul_assoc] using hPrecision)
  have hAbs (i : Fin n) : |x i - y i| ≤ 2 / (scale : ℝ) := by
    have hh (v : Fin n) := rationalGreenWord_error edges g L routes q scale hScale hWidth v i
    have he :
        x i - y i =
          (decodedPotential scale (rationalGreenWord edges g q scale s) i - (rationalGreen edges g s i : ℝ)) -
            (decodedPotential scale (rationalGreenWord edges g q scale t) i - (rationalGreen edges g t i : ℝ)) := by
      dsimp only [x, y, Pi.sub_apply]
      ring
    rw [he]
    refine (abs_sub_le _ 0 _).trans ?_
    simpa only [sub_zero, zero_sub, abs_neg] using (add_le_add (hh s) (hh t)).trans_eq (by ring :
      1 / (scale : ℝ) + 1 / (scale : ℝ) = 2 / (scale : ℝ))
  have hPerturb : edgeEnergy edges (x - y) ≤ W * Δ ^ 2 := by
    unfold edgeEnergy W
    rw [sum_mul]
    refine sum_le_sum fun e _ => ?_
    have hDiff : |(x - y) (edges e).source - (x - y) (edges e).target| ≤ Δ := by
      refine (abs_sub_le _ 0 _).trans ?_
      simp only [sub_zero, zero_sub, abs_neg, Pi.sub_apply]
      exact (add_le_add (hAbs (edges e).source) (hAbs (edges e).target)).trans_eq (by dsimp [Δ]; ring)
    rw [← sq_abs ((x - y) (edges e).source - (x - y) (edges e).target)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hDiff 2) (edges e).weight_nonneg
  have hScaled : W * Δ ^ 2 ≤ η ^ 2 * R := by
    apply le_of_mul_le_mul_right _ hW
    have hs := pow_le_pow_left₀ (mul_nonneg hΔ hW.le) hPrecision' 2
    calc
      _ = (Δ * W) ^ 2 := by ring
      _ ≤ η ^ 2 := hs
      _ ≤ (η ^ 2 * R) * W := by
        rw [mul_assoc, mul_comm R]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hWR (sq_nonneg η)
  have hY : ‖edgeEmbedding edges y‖ ^ 2 = R := embedding_norm_sq edges y
  have hDistance : ‖edgeEmbedding edges x - edgeEmbedding edges y‖ ≤ η * ‖edgeEmbedding edges y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).mp
    rw [edgeEmbedding_dist_sq, mul_pow, hY]
    exact hPerturb.trans hScaled
  have hNormDiff := (abs_norm_sub_norm_le (edgeEmbedding edges x) (edgeEmbedding edges y)).trans hDistance
  obtain ⟨hLow, hUp⟩ := abs_le.mp hNormDiff
  have hL : (1 - η) * ‖edgeEmbedding edges y‖ ≤ ‖edgeEmbedding edges x‖ := by linarith only [hLow]
  have hU : ‖edgeEmbedding edges x‖ ≤ (1 + η) * ‖edgeEmbedding edges y‖ := by linarith only [hUp]
  have hLeft := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hη₁) (norm_nonneg _)) hL 2
  have hRight := pow_le_pow_left₀ (norm_nonneg _) hU 2
  change (1 - η) ^ 2 * R ≤ edgeEnergy edges x ∧ edgeEnergy edges x ≤ (1 + η) ^ 2 * R
  simpa only [mul_pow, hY, embedding_norm_sq edges x] using And.intro hLeft hRight

/-- The returned coordinates come from the rational reference solve, the
fixed-width encoding, and the actual sign tape. -/
def referenceGreenSketch {d : ℕ} (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (p q scale : ℕ) (seed : Fin d → Fin m → Bool) (v : Fin n) : Fin d → ℤ :=
  wordSketch seed (dyadicEmbeddingTable p edges (rationalGreenWord edges g q scale)) v

/-- One random sign tape controls the executed reference embedding for all
vertex pairs of every connected graph with the advertised dimensions and
route bound. The theorem's constants include both rounding operations. -/
theorem referenceGreenSketch_allPairs {d : ℕ} (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (L : ℕ) (routes : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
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
      (n : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) := by
  let u := rationalGreenWord edges g q scale
  have h := dyadicEmbedding_allPairs (d := d) p edges u scale hScale ε hε hε₁
  rw [Fintype.card_fin] at h
  refine (seedChance_mono ?_).trans h
  intro seed
  rintro ⟨s, t, hf⟩
  have he := roundedGreenEnergy edges g L routes q scale hScale hWidth η hη hη₁ hPrecision s t
  dsimp only at he
  refine ⟨s, t, ?_⟩
  rcases hf with hl | hu
  · exact Or.inl (hl.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he.1 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hε₁) (Nat.cast_nonneg _))))
  · exact Or.inr ((mul_le_mul_of_nonneg_left he.2
      (mul_nonneg (by positivity : 0 ≤ 1 + ε) (Nat.cast_nonneg _))).trans_lt hu)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
