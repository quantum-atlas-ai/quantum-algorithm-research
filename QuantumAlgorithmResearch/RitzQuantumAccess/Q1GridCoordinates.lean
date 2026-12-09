import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridCoordinatesData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# From assembled Q1 matrices to physical alias coordinates

The identities use the actual raw mass/stiffness/interpolation columns. Thus the
normalization and rotation refer to a real grid mode, not a free cosine parameter.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The actual raw columns have Euclidean Gram matrix `8 I`. -/
theorem q1_grid8_raw_gram :
    q1Grid8RawFrameᴴ * q1Grid8RawFrame = (8 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hp := q1_grid_wave8_gram.1
  have hm := q1_grid_wave8_gram.2.1
  have hc := q1_grid_wave8_gram.2.2
  have hc' : dotProduct (star q1Wave8Minus) q1Wave8Plus = 0 := by
    rw [star_dotProduct, hc, star_zero]
  ext i j
  dsimp only [q1Grid8RawFrame, Matrix.transpose]
  fin_cases i <;> fin_cases j
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Complex.star_def] using hp
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Complex.star_def] using hc
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Complex.star_def] using hc'
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Complex.star_def] using hm

/-- Assembled mass applied to both Fourier columns. -/
theorem q1_grid8_mass_columns :
    q1GridMass 8 * q1Grid8RawFrame = q1Grid8RawFrame *
      Matrix.diagonal ![(2 + (q1GridGamma : ℂ))/24, (2 - (q1GridGamma : ℂ))/24] := by
  ext i j
  dsimp only [q1Grid8RawFrame, Matrix.transpose]
  fin_cases j
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      using congrFun q1_grid_mass8_plus i
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      using congrFun q1_grid_mass8_minus i

/-- Assembled stiffness applied to both Fourier columns. -/
theorem q1_grid8_stiffness_columns :
    q1GridStiffness 8 * q1Grid8RawFrame = q1Grid8RawFrame *
      Matrix.diagonal ![16 * (1 - (q1GridGamma : ℂ)), 16 * (1 + (q1GridGamma : ℂ))] := by
  ext i j
  dsimp only [q1Grid8RawFrame, Matrix.transpose]
  fin_cases j
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      using congrFun q1_grid_stiffness8_plus i
  · simpa [q1Grid8RawFrame, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      using congrFun q1_grid_stiffness8_minus i

/-- Both original Fourier columns have strictly positive physical mass norm. -/
theorem q1_grid8_mass_weight_pos (j : Fin 2) : 0 < q1Grid8MassWeight j := by
  fin_cases j <;> simp [q1Grid8MassWeight] <;>
    linarith [q1_grid_gamma_nonneg, q1_grid_gamma_le_one]

private theorem q1_grid8_normalizer_adjoint :
    q1Grid8Normalizerᴴ = q1Grid8Normalizer := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q1Grid8Normalizer]

private theorem q1_grid8_compression
    (A : Matrix (Fin 8) (Fin 8) ℂ) (e : Fin 2 → ℂ)
    (he : A * q1Grid8RawFrame = q1Grid8RawFrame * Matrix.diagonal e) :
    q1Grid8Frameᴴ * A * q1Grid8Frame =
      Matrix.diagonal fun j => (8 : ℂ) * e j / (q1Grid8MassWeight j : ℂ) := by
  calc
    q1Grid8Frameᴴ * A * q1Grid8Frame =
        q1Grid8Normalizerᴴ *
          (q1Grid8RawFrameᴴ * (A * q1Grid8RawFrame)) * q1Grid8Normalizer := by
      simp only [q1Grid8Frame, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = q1Grid8Normalizerᴴ *
        ((q1Grid8RawFrameᴴ * q1Grid8RawFrame) * Matrix.diagonal e) *
          q1Grid8Normalizer := by
      rw [he]
      simp only [Matrix.mul_assoc]
    _ = q1Grid8Normalizerᴴ * ((8 : ℂ) • Matrix.diagonal e) *
        q1Grid8Normalizer := by
      rw [q1_grid8_raw_gram, Matrix.smul_mul, Matrix.one_mul]
    _ = Matrix.diagonal fun j => (8 : ℂ) * e j / (q1Grid8MassWeight j : ℂ) := by
      rw [q1_grid8_normalizer_adjoint]
      simp only [q1Grid8Normalizer, ← Matrix.diagonal_smul,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have hs : (Real.sqrt (q1Grid8MassWeight j) : ℂ) ^ 2 =
          (q1Grid8MassWeight j : ℂ) := by
        exact_mod_cast Real.sq_sqrt (q1_grid8_mass_weight_pos j).le
      calc
        (Real.sqrt (q1Grid8MassWeight j) : ℂ)⁻¹ * (8 * e j) *
            (Real.sqrt (q1Grid8MassWeight j) : ℂ)⁻¹ =
          (8 * e j) / ((Real.sqrt (q1Grid8MassWeight j) : ℂ) *
            (Real.sqrt (q1Grid8MassWeight j) : ℂ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = (8 * e j) / (q1Grid8MassWeight j : ℂ) := by rw [← sq, hs]

private theorem q1_grid8_mass_denominators :
    (2 + (q1GridGamma : ℂ)) ≠ 0 ∧ (2 - (q1GridGamma : ℂ)) ≠ 0 := by
  constructor
  · exact_mod_cast (show (2 : ℝ) + q1GridGamma ≠ 0 by
      linarith [q1_grid_gamma_nonneg])
  · exact_mod_cast (show (2 : ℝ) - q1GridGamma ≠ 0 by
      linarith [q1_grid_gamma_le_one])

/-- The actual raw-grid frame is orthonormal for the physical mass matrix. -/
theorem q1_grid8_mass :
    q1Grid8Frameᴴ * q1GridMass 8 * q1Grid8Frame = 1 := by
  rw [q1_grid8_compression _ _ q1_grid8_mass_columns]
  obtain ⟨hp, hm⟩ := q1_grid8_mass_denominators
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1Grid8MassWeight] <;> field_simp [hp, hm] <;> ring

/-- The actual assembled stiffness has the expected symbol in physical mass
coordinates; the factor `64` is the inverse square of the eight-node mesh size. -/
theorem q1_grid8_stiffness :
    q1Grid8Frameᴴ * q1GridStiffness 8 * q1Grid8Frame =
      (64 : ℂ) • Matrix.diagonal
        ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)] := by
  rw [q1_grid8_compression _ _ q1_grid8_stiffness_columns]
  obtain ⟨hp, hm⟩ := q1_grid8_mass_denominators
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1Grid8MassWeight, q1Lambda, ← sub_eq_add_neg] <;>
    field_simp [hp, hm] <;> ring

/-- The explicit real rotation remains unitary when embedded in complex
coordinates. -/
theorem q1_grid8_rotation_orthogonal :
    q1Grid8Rotationᴴ * q1Grid8Rotation = 1 ∧
      q1Grid8Rotation * q1Grid8Rotationᴴ = 1 := by
  obtain ⟨hl, hr⟩ := q1_rotation_orthogonal q1GridGamma
    q1_grid_gamma_nonneg q1_grid_gamma_le_one
  constructor
  · ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (A i j : ℂ)) hl
    fin_cases i <;> fin_cases j <;>
      simpa [q1Grid8Rotation, Matrix.mul_apply, Fin.sum_univ_two] using hij
  · ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (A i j : ℂ)) hr
    fin_cases i <;> fin_cases j <;>
      simpa [q1Grid8Rotation, Matrix.mul_apply, Fin.sum_univ_two] using hij

private theorem q1_grid8_rotation_symbol :
    q1Grid8Rotationᴴ *
        Matrix.diagonal ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)] *
      q1Grid8Rotation = (q1RotatedSymbol q1GridGamma).map Complex.ofReal := by
  have h := q1_rotation_symbol q1GridGamma q1_grid_gamma_nonneg q1_grid_gamma_le_one
  ext i j
  have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (A i j : ℂ)) h
  fin_cases i <;> fin_cases j <;>
    simpa [q1Grid8Rotation, Matrix.mul_apply, Fin.sum_univ_two] using hij

private theorem q1_grid8_normalizer_interpolation :
    (Real.sqrt ((2 + q1GridGamma) / 3) : ℂ)⁻¹ * (q1PPlus q1GridGamma : ℂ) =
      (Real.sqrt (2 / 3 : ℝ) : ℂ)⁻¹ * ((1 + (q1GridGamma : ℂ)) / 2) ∧
    (Real.sqrt ((2 - q1GridGamma) / 3) : ℂ)⁻¹ * (q1PMinus q1GridGamma : ℂ) =
      (Real.sqrt (2 / 3 : ℝ) : ℂ)⁻¹ * ((1 - (q1GridGamma : ℂ)) / 2) := by
  have hD : (1 + 2 * q1GridGamma ^ 2) / 3 = (2 / 3 : ℝ) := by
    rw [q1_grid_gamma_sq]
    norm_num
  obtain ⟨hp, hm⟩ := q1_mass_ratio q1GridGamma q1_grid_gamma_nonneg q1_grid_gamma_le_one
  rw [hD] at hp hm
  have hsp : Real.sqrt ((2 + q1GridGamma) / 3) ≠ 0 :=
    (Real.sqrt_pos.2 (q1_grid8_mass_weight_pos 0)).ne'
  have hsm : Real.sqrt ((2 - q1GridGamma) / 3) ≠ 0 :=
    (Real.sqrt_pos.2 (q1_grid8_mass_weight_pos 1)).ne'
  have hsc : Real.sqrt (2 / 3 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hp' : (Real.sqrt ((2 + q1GridGamma) / 3))⁻¹ * q1PPlus q1GridGamma =
      (Real.sqrt (2 / 3 : ℝ))⁻¹ * ((1 + q1GridGamma) / 2) := by
    rw [← hp]
    field_simp [hsp, hsc]
  have hm' : (Real.sqrt ((2 - q1GridGamma) / 3))⁻¹ * q1PMinus q1GridGamma =
      (Real.sqrt (2 / 3 : ℝ))⁻¹ * ((1 - q1GridGamma) / 2) := by
    rw [← hm]
    field_simp [hsm, hsc]
  constructor
  · exact_mod_cast hp'
  · exact_mod_cast hm'

/-- The first coarse/detail column is the actual interpolation of the
mass-normalized coarse wave, not a postulated coarse-space vector. -/
theorem q1_grid8_interpolation_coarse :
    q1GridInterpolation 4 *ᵥ q1Grid4CoarseWave = fun i => q1Grid8CoarseDetail i 0 := by
  obtain ⟨hp, hm⟩ := q1_grid8_normalizer_interpolation
  rw [q1Grid4CoarseWave, Matrix.mulVec_smul, q1_grid_interpolation8_alias]
  funext i
  change _ = ((q1Grid8RawFrame * q1Grid8Normalizer) * q1Grid8Rotation) i 0
  rw [Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [q1Grid8Normalizer, Matrix.diagonal_mul]
  change (Real.sqrt (2 / 3 : ℝ) : ℂ)⁻¹ *
      (((1 + (q1GridGamma : ℂ)) / 2) * q1Wave8Plus i +
        ((1 - (q1GridGamma : ℂ)) / 2) * q1Wave8Minus i) =
    q1Wave8Plus i *
        ((Real.sqrt ((2 + q1GridGamma) / 3) : ℂ)⁻¹ * (q1PPlus q1GridGamma : ℂ)) +
      q1Wave8Minus i *
        ((Real.sqrt ((2 - q1GridGamma) / 3) : ℂ)⁻¹ * (q1PMinus q1GridGamma : ℂ))
  rw [hp, hm]
  ring

/-- The rotated coarse/detail frame remains physically mass-orthonormal. -/
theorem q1_grid8_coarse_detail_mass :
    q1Grid8CoarseDetailᴴ * q1GridMass 8 * q1Grid8CoarseDetail = 1 := by
  calc
    q1Grid8CoarseDetailᴴ * q1GridMass 8 * q1Grid8CoarseDetail =
        q1Grid8Rotationᴴ * (q1Grid8Frameᴴ * q1GridMass 8 * q1Grid8Frame) *
          q1Grid8Rotation := by
      simp only [q1Grid8CoarseDetail, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [q1_grid8_mass, Matrix.mul_one]
      exact q1_grid8_rotation_orthogonal.1

/-- The coarse/detail stiffness block follows from the real-grid symbol and
proved explicit rotation, rather than an assumed block form. -/
theorem q1_grid8_coarse_detail_stiffness :
    q1Grid8CoarseDetailᴴ * q1GridStiffness 8 * q1Grid8CoarseDetail =
      (64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal := by
  calc
    q1Grid8CoarseDetailᴴ * q1GridStiffness 8 * q1Grid8CoarseDetail =
        q1Grid8Rotationᴴ * (q1Grid8Frameᴴ * q1GridStiffness 8 * q1Grid8Frame) *
          q1Grid8Rotation := by
      simp only [q1Grid8CoarseDetail, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal := by
      rw [q1_grid8_stiffness, Matrix.mul_smul, Matrix.smul_mul,
        q1_grid8_rotation_symbol]

/-- The physical alias frame is an actual invariant subspace of the generalized
stiffness/mass operator. This is stronger than a compressed-matrix identity. -/
theorem q1_grid8_frame_invariant :
    q1GridStiffness 8 * q1Grid8Frame =
      q1GridMass 8 * q1Grid8Frame *
        ((64 : ℂ) • Matrix.diagonal
          ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)]) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := (64 : ℂ) • Matrix.diagonal
    ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)]
  let Em : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal
    ![(2 + (q1GridGamma : ℂ)) / 24, (2 - (q1GridGamma : ℂ)) / 24]
  let Ek : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal
    ![16 * (1 - (q1GridGamma : ℂ)), 16 * (1 + (q1GridGamma : ℂ))]
  have hfactor : Ek = Em * L := by
    obtain ⟨hp, hm⟩ := q1_grid8_mass_denominators
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ek, Em, L, q1Lambda, Matrix.mul_apply, Fin.sum_univ_two,
        ← sub_eq_add_neg] <;> field_simp [hp, hm] <;> ring
  have hcomm : L * q1Grid8Normalizer = q1Grid8Normalizer * L := by
    dsimp only [L, q1Grid8Normalizer]
    rw [← Matrix.diagonal_smul]
    exact (Matrix.commute_diagonal _ _).eq
  change q1GridStiffness 8 * q1Grid8Frame = q1GridMass 8 * q1Grid8Frame * L
  calc
    q1GridStiffness 8 * q1Grid8Frame =
        (q1GridStiffness 8 * q1Grid8RawFrame) * q1Grid8Normalizer := by
      simp only [q1Grid8Frame, Matrix.mul_assoc]
    _ = (q1Grid8RawFrame * Ek) * q1Grid8Normalizer := by
      rw [q1_grid8_stiffness_columns]
    _ = q1Grid8RawFrame * (Em * (L * q1Grid8Normalizer)) := by
      rw [hfactor]
      simp only [Matrix.mul_assoc]
    _ = ((q1Grid8RawFrame * Em) * q1Grid8Normalizer) * L := by
      rw [hcomm]
      simp only [Matrix.mul_assoc]
    _ = q1GridMass 8 * q1Grid8Frame * L := by
      rw [← q1_grid8_mass_columns]
      simp only [q1Grid8Frame, Matrix.mul_assoc]

/-- Actual generalized invariance also holds in the coarse/detail coordinates,
so the rotated symbol describes the grid action, not only a compression. -/
theorem q1_grid8_coarse_detail_invariant :
    q1GridStiffness 8 * q1Grid8CoarseDetail =
      q1GridMass 8 * q1Grid8CoarseDetail *
        ((64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := (64 : ℂ) • Matrix.diagonal
    ![(q1Lambda q1GridGamma : ℂ), (q1Lambda (-q1GridGamma) : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    (64 : ℂ) • (q1RotatedSymbol q1GridGamma).map Complex.ofReal
  have hb : q1Grid8Rotationᴴ * L * q1Grid8Rotation = B := by
    dsimp only [L, B]
    rw [Matrix.mul_smul, Matrix.smul_mul, q1_grid8_rotation_symbol]
  have hconj : L * q1Grid8Rotation = q1Grid8Rotation * B := by
    rw [← hb]
    simp only [← Matrix.mul_assoc]
    rw [q1_grid8_rotation_orthogonal.2, Matrix.one_mul]
  change q1GridStiffness 8 * q1Grid8CoarseDetail =
    q1GridMass 8 * q1Grid8CoarseDetail * B
  calc
    q1GridStiffness 8 * q1Grid8CoarseDetail =
        (q1GridStiffness 8 * q1Grid8Frame) * q1Grid8Rotation := by
      simp only [q1Grid8CoarseDetail, Matrix.mul_assoc]
    _ = (q1GridMass 8 * q1Grid8Frame) * (L * q1Grid8Rotation) := by
      rw [q1_grid8_frame_invariant]
      simp only [L, Matrix.mul_assoc]
    _ = q1GridMass 8 * q1Grid8CoarseDetail * B := by
      rw [hconj]
      simp only [q1Grid8CoarseDetail, Matrix.mul_assoc]

end QuantumAlgorithmResearch.RitzQuantumAccess
