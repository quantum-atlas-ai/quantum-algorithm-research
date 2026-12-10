module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RealMatrixForms
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarSamplingConcentration
import Mathlib.Tactic.FieldSimp

/-!

# All-potential spectral bound for the actual word star sampler
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder

@[expose] public section

variable {w : ℕ}

/-- The literal seed consists of one uniform incident occurrence and one weighted ticket. -/
abbrev StarSeed (edges : List (BitVec w)) :=
  Fin edges.length × Fin (edges.map BitVec.toNat).sum

/-- Normalized coordinates divide by the square root of the stored conductance. -/
noncomputable def starCoordinates (edges : List (BitVec w)) (z : Fin edges.length → ℝ) :
    Fin edges.length → ℝ := fun i => z i / Real.sqrt (starWordWeight edges i)

noncomputable def starDipole (edges : List (BitVec w)) (i j : Fin edges.length) :
    Fin edges.length → ℝ :=
  Pi.single i (Real.sqrt (starWordWeight edges i))⁻¹ -
    Pi.single j (Real.sqrt (starWordWeight edges j))⁻¹

/-- Interpret the actual returned word edge in normalized coordinates. -/
noncomputable def starSampleForm (edges : List (BitVec w)) (p : StarSeed edges) :
    Matrix (Fin edges.length) (Fin edges.length) ℝ :=
  (sampleStar edges p.1 p.2.val).elim 0 fun q =>
    let v := starDipole edges q.1 q.2.1
    ((q.2.2.1.toNat : ℝ) / (q.2.2.2.toNat : ℝ)) • vecMulVec v v

/-- Add the deterministic constant direction with mass one over the number of incident
edge occurrences. This direction is orthogonal to the eliminated, centered energy. -/
noncomputable def starConstantForm (edges : List (BitVec w)) :
    Matrix (Fin edges.length) (Fin edges.length) ℝ :=
  let v i := Real.sqrt (starWordWeight edges i)
  (((edges.length : ℝ) * ∑ i, starWordWeight edges i)⁻¹) • vecMulVec v v

noncomputable def starIsotropicForm (edges : List (BitVec w)) (p : StarSeed edges) :
    Matrix (Fin edges.length) (Fin edges.length) ℝ :=
  starSampleForm edges p + starConstantForm edges

private theorem starSampleForm_symm (edges : List (BitVec w)) (p : StarSeed edges)
    (i j : Fin edges.length) : starSampleForm edges p i j = starSampleForm edges p j i := by
  unfold starSampleForm
  cases sampleStar edges p.1 p.2.val with
  | none => rfl
  | some q => simp only [Option.elim_some, Matrix.smul_apply, vecMulVec_apply, mul_comm]

private theorem starConstantForm_symm (edges : List (BitVec w)) (i j : Fin edges.length) :
    starConstantForm edges i j = starConstantForm edges j i := by
  simp only [starConstantForm, Matrix.smul_apply, vecMulVec_apply, mul_comm]

private theorem starIsotropicForm_symm (edges : List (BitVec w)) (p : StarSeed edges)
    (i j : Fin edges.length) : starIsotropicForm edges p i j = starIsotropicForm edges p j i := by
  rw [starIsotropicForm, Matrix.add_apply, Matrix.add_apply, starSampleForm_symm edges p i j,
    starConstantForm_symm edges i j]

theorem starSampleForm_energy (edges : List (BitVec w)) (p : StarSeed edges) (z : Fin edges.length → ℝ) :
    realForm (starSampleForm edges p) z =
      sampledStarEnergy edges (starCoordinates edges z) p.1 p.2.val := by
  unfold starSampleForm sampledStarEnergy
  cases sampleStar edges p.1 p.2.val with
  | none => simp [realForm, realPair]
  | some q =>
    simp only [Option.elim_some, realForm_smul, realForm_outer, starDipole, Pi.sub_apply,
      sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, starCoordinates, div_eq_mul_inv]
    ring

private theorem star_weightedSum (edges : List (BitVec w))
    (hPos : ∀ i, 0 < starWordWeight edges i) (z : Fin edges.length → ℝ) :
    (∑ i, Real.sqrt (starWordWeight edges i) * z i) =
      ∑ i, starWordWeight edges i * starCoordinates edges z i := by
  refine sum_congr rfl fun i _ => ?_
  unfold starCoordinates
  have h := Real.sq_sqrt (hPos i).le
  have hn := (Real.sqrt_pos.mpr (hPos i)).ne'
  field_simp
  nlinarith only [congrArg (fun a : ℝ => a * z i) h]

private theorem star_weightedNorm (edges : List (BitVec w))
    (hPos : ∀ i, 0 < starWordWeight edges i) (z : Fin edges.length → ℝ) :
    (∑ i, starWordWeight edges i * (starCoordinates edges z i) ^ 2) = ∑ i, z i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [starCoordinates, div_pow, Real.sq_sqrt (hPos i).le]
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (hPos i).ne'

theorem starConstantForm_energy (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (z : Fin edges.length → ℝ) :
    realForm (starConstantForm edges) z =
      (∑ i, starWordWeight edges i * starCoordinates edges z i) ^ 2 /
        ((edges.length : ℝ) * ∑ i, starWordWeight edges i) := by
  rw [starConstantForm, realForm_smul, realForm_outer, star_weightedSum edges hPos]
  rw [div_eq_mul_inv, mul_comm]

private theorem starMinimum_eq (edges : List (BitVec w)) (x : Fin edges.length → ℝ)
    (hTotal : 0 < ∑ i, starWordWeight edges i) :
    wordStarMinimum edges x = (∑ i, starWordWeight edges i * x i ^ 2) -
      (∑ i, starWordWeight edges i * x i) ^ 2 / (∑ i, starWordWeight edges i) := by
  unfold wordStarMinimum wordStarEnergy
  rw [star_complete_square (starWordWeight edges) x hTotal, sub_self]
  simp

private theorem starTotal_pos (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (hm : 0 < edges.length) : 0 < ∑ i, starWordWeight edges i :=
  (hPos ⟨0, hm⟩).trans_le (single_le_sum (fun i _ => (hPos i).le) (mem_univ _))

private theorem starSample_psd_bounds (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (hm : 0 < edges.length) (p : StarSeed edges) :
    (complexify (starIsotropicForm edges p)).PosSemidef ∧ complexify (starIsotropicForm edges p) ≤ 1 := by
  have hm' : (1 : ℝ) ≤ edges.length := by exact_mod_cast hm
  have hTotal := starTotal_pos edges hPos hm
  constructor
  · apply complexify_posSemidef _ (starIsotropicForm_symm edges p)
    intro z
    obtain ⟨hlo, _⟩ := sampledStarEnergy_range edges (starCoordinates edges z) p.1 p.2.val 0
    rw [starIsotropicForm, realForm_add, starSampleForm_energy, starConstantForm_energy edges hPos]
    exact add_nonneg hlo (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hTotal.le))
  · rw [← complexify_one, Matrix.le_iff, ← complexify_sub]
    apply complexify_posSemidef
    · intro i j
      simp only [Matrix.sub_apply, Matrix.one_apply, eq_comm (a := j) (b := i),
        starIsotropicForm_symm edges p j i]
    · intro z
      rw [realForm_sub, realForm_one, starIsotropicForm, realForm_add, starSampleForm_energy,
        starConstantForm_energy edges hPos, sub_nonneg]
      let x := starCoordinates edges z
      obtain ⟨_, hUpper⟩ := sampledStarEnergy_range edges x p.1 p.2.val
        ((∑ i, starWordWeight edges i * x i) / (∑ i, starWordWeight edges i))
      change sampledStarEnergy edges x p.1 p.2.val ≤ wordStarMinimum edges x at hUpper
      have hc : (∑ i, starWordWeight edges i * x i) ^ 2 /
          ((edges.length : ℝ) * ∑ i, starWordWeight edges i) ≤
          (∑ i, starWordWeight edges i * x i) ^ 2 / (∑ i, starWordWeight edges i) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hTotal
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm' hTotal.le)
      have hh := add_le_add hUpper hc
      rw [starMinimum_eq edges x hTotal, sub_add_cancel, star_weightedNorm edges hPos z] at hh
      exact hh

/-- The exact word seed distribution satisfies the isotropy hypothesis. -/
theorem starIsotropicForm_mean (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (hm : 0 < edges.length) (hTicket : 0 < (edges.map BitVec.toNat).sum) :
    (∑ p : StarSeed edges, complexify (starIsotropicForm edges p)) =
      ((Fintype.card (StarSeed edges) : ℝ) * (1 / (edges.length : ℝ))) • (1 : FinMatrix edges.length) := by
  let M : ℝ := edges.length
  let N : ℝ := Fintype.card (StarSeed edges)
  let : Nonempty (StarSeed edges) := ⟨(⟨0, hm⟩, ⟨0, hTicket⟩)⟩
  rw [← complexify_sum, ← complexify_one (I := Fin edges.length), ← complexify_smul]
  apply congrArg complexify
  apply realForm_ext
  · intro i j
    simp only [Matrix.sum_apply, starIsotropicForm_symm edges _ i j]
  · intro i j
    simp only [Matrix.smul_apply, Matrix.one_apply, eq_comm (a := j) (b := i)]
  · intro z
    let x := starCoordinates edges z
    have hm' : 0 < M := by dsimp [M]; exact_mod_cast hm
    have hTotal := starTotal_pos edges hPos hm
    have hMean :
        seedMean (fun p : StarSeed edges => realForm (starIsotropicForm edges p) z) =
          (∑ i, z i ^ 2) / M := by
      simp only [starIsotropicForm, realForm_add, starSampleForm_energy,
        starConstantForm_energy edges hPos]
      rw [seedMean_add, seedMean_const, sampledStarEnergy_mean edges x hTicket, starMinimum_eq edges x hTotal]
      change ((∑ i, starWordWeight edges i * x i ^ 2) -
          (∑ i, starWordWeight edges i * x i) ^ 2 / (∑ i, starWordWeight edges i)) / M +
          (∑ i, starWordWeight edges i * x i) ^ 2 / (M * ∑ i, starWordWeight edges i) = _
      rw [star_weightedNorm edges hPos z]
      field_simp
      ring
    have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := StarSeed edges)
    unfold seedMean at hMean
    rw [realForm_sum, realForm_smul, realForm_one]
    exact ((div_eq_iff hN.ne').mp hMean).trans (by dsimp [M, N]; ring)

/-- The normalized matrices induced by the literal word samples concentrate
simultaneously across directions. There are no supplied covariance or leverage fields. -/
theorem wordStar_normalized_failure (edges : List (BitVec w))
    (hPos : ∀ i, 0 < starWordWeight edges i) (hm : 0 < edges.length)
    (hTicket : 0 < (edges.map BitVec.toNat).sum) (d : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let run (seed : Fin d → StarSeed edges) := sampledMatrixSum (fun p => complexify (starIsotropicForm edges p)) seed
    let μ := 1 / (edges.length : ℝ)
    seedChance (fun seed => ¬ ((1 - ε) * (d : ℝ) * μ) • (1 : FinMatrix edges.length) ≤ run seed ∨
      ¬ run seed ≤ ((1 + ε) * (d : ℝ) * μ) • (1 : FinMatrix edges.length)) ≤
        2 * (edges.length : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
  let : Nonempty (StarSeed edges) := ⟨(⟨0, hm⟩, ⟨0, hTicket⟩)⟩
  exact finite_matrix_spectral_failure hm _ (starSample_psd_bounds edges hPos hm) _
    (by positivity) (starIsotropicForm_mean edges hPos hm hTicket) d ε hε hε₁

private theorem sampledStarEnergy_shift (edges : List (BitVec w)) (p : StarSeed edges)
    (x : Fin edges.length → ℝ) (v : ℝ) :
    sampledStarEnergy edges (fun i => x i - v) p.1 p.2.val =
      sampledStarEnergy edges x p.1 p.2.val := by
  unfold sampledStarEnergy
  cases sampleStar edges p.1 p.2.val with
  | none => rfl
  | some q =>
    simp only [Option.elim_some]
    ring

/-- Undo the analytic normalization on the actual emitted word graph. The added
constant direction contributes zero to the centered boundary potentials. -/
theorem wordStar_matrix_to_energy (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (hm : 0 < edges.length) {d : ℕ} (seed : Fin d → StarSeed edges) (l u : ℝ)
    (hl : l • (1 : FinMatrix edges.length) ≤
      sampledMatrixSum (fun p => complexify (starIsotropicForm edges p)) seed)
    (hu : sampledMatrixSum (fun p => complexify (starIsotropicForm edges p)) seed ≤
      u • (1 : FinMatrix edges.length)) :
    ∀ x, l * wordStarMinimum edges x ≤
      (∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val) ∧
      (∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val) ≤ u * wordStarMinimum edges x := by
  intro x
  let a := starWordWeight edges
  let v := (∑ i, a i * x i) / (∑ i, a i)
  let z (i : Fin edges.length) := Real.sqrt (a i) * (x i - v)
  let A := ∑ i, starIsotropicForm edges (seed i)
  have hTotal : 0 < ∑ i, a i := starTotal_pos edges hPos hm
  have hNorm : realForm (1 : Matrix (Fin edges.length) (Fin edges.length) ℝ) z =
      wordStarMinimum edges x := by
    rw [realForm_one]
    unfold wordStarMinimum wordStarEnergy
    refine sum_congr rfl fun i _ => ?_
    change (Real.sqrt (a i) * (x i - v)) ^ 2 = a i * (v - x i) ^ 2
    rw [mul_pow, Real.sq_sqrt (hPos i).le]
    ring
  have hCoord : starCoordinates edges z = fun i => x i - v := by
    funext i
    change (Real.sqrt (starWordWeight edges i) * (x i - v)) / Real.sqrt (starWordWeight edges i) = _
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hPos i)).ne'
  have hMean : (∑ i, a i * starCoordinates edges z i) = 0 := by
    rw [hCoord]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp only [v]
    field_simp
    ring
  have hSample : realForm A z = ∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val := by
    unfold A
    rw [realForm_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [starIsotropicForm, realForm_add, starSampleForm_energy, starConstantForm_energy edges hPos]
    rw [hMean, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, hCoord]
    exact sampledStarEnergy_shift edges (seed i) x v
  have hSymm (i j : Fin edges.length) : A i j = A j i := by
    simp only [A, Matrix.sum_apply, starIsotropicForm_symm edges _ i j]
  have hLo : complexify (l • (1 : Matrix (Fin edges.length) (Fin edges.length) ℝ)) ≤ complexify A := by
    simpa only [complexify_smul, complexify_one, A, complexify_sum, sampledMatrixSum] using hl
  have hHi : complexify A ≤ complexify (u • (1 : Matrix (Fin edges.length) (Fin edges.length) ℝ)) := by
    simpa only [complexify_smul, complexify_one, A, complexify_sum, sampledMatrixSum] using hu
  have hLoSymm (i j : Fin edges.length) : (A - l • 1) i j = (A - l • 1) j i := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hSymm i j, eq_comm (a := j) (b := i)]
  have hHiSymm (i j : Fin edges.length) : (u • 1 - A) i j = (u • 1 - A) j i := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hSymm i j, eq_comm (a := j) (b := i)]
  have hLo' := realForm_le_of_complexify_le hLoSymm hLo z
  have hHi' := realForm_le_of_complexify_le hHiSymm hHi z
  simpa only [realForm_smul, hNorm, hSample] using And.intro hLo' hHi'

/-- The finite-word star sampler satisfies the local spectral comparison for all
boundary potentials at once. The mean and domination are proved from the incident
word list and do not occur as data fields of the model. -/
theorem wordStar_spectral_failure (edges : List (BitVec w)) (hPos : ∀ i, 0 < starWordWeight edges i)
    (hm : 0 < edges.length) (hTicket : 0 < (edges.map BitVec.toNat).sum)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let μ := 1 / (edges.length : ℝ)
    seedChance (fun seed : Fin d → StarSeed edges => ¬ ∀ x,
      ((1 - ε) * (d : ℝ) * μ) * wordStarMinimum edges x ≤
        (∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val) ∧
      (∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val) ≤
        ((1 + ε) * (d : ℝ) * μ) * wordStarMinimum edges x) ≤
        2 * (edges.length : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) := by
  classical
  refine (seedChance_mono ?_).trans (wordStar_normalized_failure edges hPos hm hTicket d ε hε hε₁)
  intro seed hBad
  by_contra! h
  exact hBad (wordStar_matrix_to_energy edges hPos hm seed _ _ h.1 h.2)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
