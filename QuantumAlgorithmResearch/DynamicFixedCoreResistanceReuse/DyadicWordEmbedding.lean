module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.AllPairsSketch
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp

/-!

# Fixed-width square-root incidence embedding
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Take a square root at a dyadic scale by integer arithmetic, keeping the
literal floor in a finite word. -/
def sqrtWord {w : ℕ} (p : ℕ) (a : BitVec w) : BitVec (p + w) :=
  BitVec.ofNat _ (Nat.sqrt (a.toNat * (2 ^ p) ^ 2))

theorem sqrtWord_exact {w : ℕ} (p : ℕ) (a : BitVec w) :
    (sqrtWord p a).toNat = Nat.sqrt (a.toNat * (2 ^ p) ^ 2) := by
  have ha : a.toNat < 2 ^ w := a.isLt
  have hPow : 0 < (2 : ℕ) ^ p := by positivity
  have hPow' : 0 < (2 : ℕ) ^ w := by positivity
  have hSmall : a.toNat < ((2 : ℕ) ^ w) ^ 2 :=
    ha.trans_le (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hPow')
  have h : Nat.sqrt (a.toNat * (2 ^ p) ^ 2) < 2 ^ (p + w) := by
    rw [Nat.sqrt_lt', pow_add, mul_pow, mul_comm (a.toNat)]
    exact Nat.mul_lt_mul_of_pos_left hSmall (pow_pos hPow 2)
  rw [sqrtWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The represented square root falls below the exact root by less than one
unit in the last place. -/
theorem sqrtWord_bounds {w : ℕ} (p : ℕ) (a : BitVec w) :
    let Q : ℝ := 2 ^ p
    let z : ℝ := (sqrtWord p a).toNat / Q
    z ≤ Real.sqrt (a.toNat : ℝ) ∧ Real.sqrt (a.toNat : ℝ) < z + 1 / Q := by
  let N : ℕ := a.toNat * (2 ^ p) ^ 2
  let Q : ℝ := 2 ^ p
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hBelow := Nat.sqrt_le' N
  have hAbove : N < (N.sqrt + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hNat : (N : ℝ) = (a.toNat : ℝ) * Q ^ 2 := by
    push_cast [N, Q]
    rfl
  have ha : (0 : ℝ) ≤ a.toNat := Nat.cast_nonneg _
  have hSq : (Real.sqrt (a.toNat : ℝ) * Q) ^ 2 = N := by
    rw [mul_pow, Real.sq_sqrt ha, hNat]
  have hA : ((N.sqrt : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hBelow
  have hB : (N : ℝ) < ((N.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast hAbove
  change (↑(sqrtWord p a).toNat : ℝ) / Q ≤ _ ∧ Real.sqrt (a.toNat : ℝ) < _
  rw [sqrtWord_exact, show a.toNat * (2 ^ p) ^ 2 = N from rfl]
  constructor
  · rw [div_le_iff₀ hQ]
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hQ.le)).mp (hA.trans_eq hSq.symm)
  · rw [← add_div, lt_div_iff₀ hQ]
    exact (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hQ.le) (by positivity)).mp (hSq.trans_lt hB)

/-- The integer numerator is formed from one decoded conductance and the two
signed potential words. The extra bit keeps the signed product in range. -/
def dyadicIncidenceWord {V : Type} {w q : ℕ} (p : ℕ) (edge : ConductanceEdge V w)
    (u : V → BitVec q) : BitVec (p + w + q + 1) :=
  BitVec.ofInt _ ((sqrtWord p edge.word).toNat * ((u edge.source).toInt - (u edge.target).toInt))

theorem dyadicIncidenceWord_exact {V : Type} {w q : ℕ} (p : ℕ) (edge : ConductanceEdge V w)
    (u : V → BitVec q) :
    (dyadicIncidenceWord p edge u).toInt =
      (sqrtWord p edge.word).toNat * ((u edge.source).toInt - (u edge.target).toInt) := by
  let r := ((sqrtWord p edge.word).toNat : ℤ)
  let A : ℤ := 2 ^ (p + w)
  let B : ℤ := 2 ^ q
  let x := (u edge.source).toInt
  let y := (u edge.target).toInt
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hA : r < A := by
    dsimp [A, r]
    exact_mod_cast (sqrtWord p edge.word).isLt
  have hB : 0 < B := by dsimp [B]; positivity
  have hBound (z : BitVec q) :
      -(2 : ℤ) ^ (q - 1) ≤ z.toInt ∧ z.toInt < (2 : ℤ) ^ (q - 1) :=
    ⟨BitVec.le_toInt z, BitVec.toInt_lt⟩
  have hx := hBound (u edge.source)
  have hy := hBound (u edge.target)
  have hb : -B ≤ x - y ∧ x - y ≤ B := by
    cases q with
    | zero => dsimp [B, x, y] at *; simp at *; omega
    | succ q =>
      dsimp [B, x, y] at *
      simp only [pow_succ] at hx hy ⊢
      omega
  have hMul : A * B = 2 ^ (p + w + q) := (pow_add _ _ _).symm
  have hHi : r * (x - y) < A * B :=
    (mul_le_mul_of_nonneg_left hb.2 hr).trans_lt (mul_lt_mul_of_pos_right hA hB)
  have hLo : -(A * B) ≤ r * (x - y) := calc
    _ ≤ -(r * B) := neg_le_neg (mul_le_mul_of_nonneg_right hA.le hB.le)
    _ = r * (-B) := (mul_neg _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 hr
  unfold dyadicIncidenceWord
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
  · change -(2 : ℤ) ^ (p + w + q) ≤ r * (x - y)
    rwa [← hMul]
  · change r * (x - y) < (2 : ℤ) ^ (p + w + q)
    rwa [← hMul]

/-- Form the concrete endpoint embedding table. Only the output of integer
arithmetic enters the signed projection. -/
def dyadicEmbeddingTable {V : Type} {n w q : ℕ} (p : ℕ)
    (edges : Fin n → ConductanceEdge V w) (u : V → V → BitVec q) :
    V → Fin n → BitVec (p + w + q + 1) :=
  fun v e => dyadicIncidenceWord p (edges e) (u v)

noncomputable def decodedPotential {V : Type} {q : ℕ} (scale : ℕ) (u : V → BitVec q) (v : V) : ℝ :=
  ((u v).toInt : ℝ) / scale

/-- Quantizing the square roots preserves the energy of every pair of represented
potentials, with the same relative factor on every edge. -/
theorem dyadicEmbedding_energy {V : Type} {n w q : ℕ} (p : ℕ)
    (edges : Fin n → ConductanceEdge V w) (u : V → V → BitVec q) (s t : V)
    (scale : ℕ) (hScale : 0 < scale) :
    let Q : ℝ := 2 ^ p
    let table := dyadicEmbeddingTable p edges u
    let f := decodedPotential scale (u s) - decodedPotential scale (u t)
    let exactEnergy := edgeEnergy edges f
    let wordEnergy := (∑ i, (((table s i).toInt : ℝ) - ((table t i).toInt : ℝ)) ^ 2) /
      (Q * (scale : ℝ)) ^ 2
    (1 - 1 / Q) ^ 2 * exactEnergy ≤ wordEnergy ∧ wordEnergy ≤ exactEnergy := by
  dsimp only
  let Q : ℝ := 2 ^ p
  let f := decodedPotential scale (u s) - decodedPotential scale (u t)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ₁ : 1 ≤ Q := by
    dsimp [Q]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hScale' : (0 : ℝ) < scale := by exact_mod_cast hScale
  have hv (i : Fin n) :
      ((((dyadicEmbeddingTable p edges u s i).toInt : ℝ) -
        ((dyadicEmbeddingTable p edges u t i).toInt : ℝ)) / (Q * (scale : ℝ))) ^ 2 =
      (((sqrtWord p (edges i).word).toNat : ℝ) / Q) ^ 2 *
        (f (edges i).source - f (edges i).target) ^ 2 := by
    simp only [dyadicEmbeddingTable, dyadicIncidenceWord_exact, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, f, Pi.sub_apply, decodedPotential]
    field_simp
    ring
  let obs (i : Fin n) :=
    ((dyadicEmbeddingTable p edges u s i).toInt : ℝ) - ((dyadicEmbeddingTable p edges u t i).toInt : ℝ)
  have hObs : (∑ i, obs i ^ 2) / (Q * (scale : ℝ)) ^ 2 =
      ∑ i, (((sqrtWord p (edges i).word).toNat : ℝ) / Q) ^ 2 *
        (f (edges i).source - f (edges i).target) ^ 2 := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by rw [← div_eq_mul_inv, ← div_pow, hv]
  change (1 - 1 / Q) ^ 2 * edgeEnergy edges f ≤ (∑ i, obs i ^ 2) / (Q * ↑scale) ^ 2 ∧
    (∑ i, obs i ^ 2) / (Q * ↑scale) ^ 2 ≤ edgeEnergy edges f
  rw [hObs]
  have hCoeff (i : Fin n) :
      (1 - 1 / Q) * Real.sqrt (edges i).weight ≤ ((sqrtWord p (edges i).word).toNat : ℝ) / Q ∧
      ((sqrtWord p (edges i).word).toNat : ℝ) / Q ≤ Real.sqrt (edges i).weight := by
    have h := sqrtWord_bounds p (edges i).word
    have he : (edges i).weight = ((edges i).word.toNat : ℝ) := rfl
    rw [he]
    refine ⟨?_, h.1⟩
    by_cases hz : (edges i).word.toNat = 0
    · rw [hz, Nat.cast_zero, Real.sqrt_zero, mul_zero]
      positivity
    · have ha : (1 : ℝ) ≤ (edges i).word.toNat := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      have hroot : 1 ≤ Real.sqrt ((edges i).word.toNat : ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
      have hμ := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 1 / Q)
      dsimp only at h
      nlinarith only [h.2, hμ]
  have hFactor : 0 ≤ 1 - 1 / Q := by
    exact sub_nonneg.mpr ((div_le_iff₀ hQ).mpr (by simpa only [one_mul] using hQ₁))
  unfold edgeEnergy
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hh := pow_le_pow_left₀ (mul_nonneg hFactor (Real.sqrt_nonneg _)) (hCoeff i).1 2
    rw [mul_pow, Real.sq_sqrt (edges i).weight_nonneg] at hh
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · refine sum_le_sum fun i _ => ?_
    have hh := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hQ.le) (hCoeff i).2 2
    rw [Real.sq_sqrt (edges i).weight_nonneg] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- A single finite sign tape estimates the energy between every pair of the
supplied integer potentials. This event includes finite-word square-root
rounding and uses the integer coordinates actually emitted by the encoder. -/
theorem dyadicEmbedding_allPairs {V : Type} [Fintype V] {n w q d : ℕ} (p : ℕ)
    (edges : Fin n → ConductanceEdge V w) (u : V → V → BitVec q)
    (scale : ℕ) (hScale : 0 < scale) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Q : ℝ := 2 ^ p
    let table := dyadicEmbeddingTable p edges u
    let energy (s t : V) := edgeEnergy edges (decodedPotential scale (u s) - decodedPotential scale (u t))
    let observed (seed : Fin d → Fin n → Bool) (s t : V) :=
      (∑ i, ((wordSketch seed table s i - wordSketch seed table t i : ℤ) : ℝ) ^ 2) /
        (Q * (scale : ℝ)) ^ 2
    seedChance (fun seed => ∃ s t : V,
      observed seed s t < (1 - ε) * (d : ℝ) * ((1 - 1 / Q) ^ 2 * energy s t) ∨
        (1 + ε) * (d : ℝ) * energy s t < observed seed s t) ≤
      (Fintype.card V : ℝ) ^ 2 * (2 * Real.exp (-(d : ℝ) * ε ^ 2 / 16)) := by
  dsimp only
  let table := dyadicEmbeddingTable p edges u
  let Q : ℝ := 2 ^ p
  let C := (Q * (scale : ℝ)) ^ 2
  have hScale' : (0 : ℝ) < scale := by exact_mod_cast hScale
  have hC : 0 < C := by dsimp [C, Q]; positivity
  refine (seedChance_mono ?_).trans (wordSketch_allPairs (d := d) table ε hε hε₁)
  intro seed
  rintro ⟨s, t, hbad⟩
  let N := ∑ e, (((table s e).toInt : ℝ) - ((table t e).toInt : ℝ)) ^ 2
  let M := ∑ i, ((wordSketch seed table s i - wordSketch seed table t i : ℤ) : ℝ) ^ 2
  let F := edgeEnergy edges (decodedPotential scale (u s) - decodedPotential scale (u t))
  have hComparison : (1 - 1 / Q) ^ 2 * F ≤ N / C ∧ N / C ≤ F :=
    dyadicEmbedding_energy p edges u s t scale hScale
  refine ⟨s, t, ?_⟩
  change M < (1 - ε) * (d : ℝ) * N ∨ (1 + ε) * (d : ℝ) * N < M
  rcases hbad with hL | hU
  · left
    have hL' : M / C < (1 - ε) * (d : ℝ) * ((1 - 1 / Q) ^ 2 * F) := hL
    have h := hL'.trans_le (mul_le_mul_of_nonneg_left hComparison.1
      (mul_nonneg (sub_nonneg.mpr hε₁) (Nat.cast_nonneg _)))
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hC] at h
    exact h
  · right
    have hU' : (1 + ε) * (d : ℝ) * F < M / C := hU
    have h := (mul_le_mul_of_nonneg_left hComparison.2
      (mul_nonneg (by positivity : 0 ≤ 1 + ε) (Nat.cast_nonneg _))).trans_lt hU'
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hC] at h
    exact h

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
