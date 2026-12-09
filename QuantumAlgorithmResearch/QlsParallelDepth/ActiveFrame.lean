module

public import QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!

The active frame of the shifted walk consists of two orthonormal
columns for each eigenvector of its Hermitian signal compression.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ActiveFrame

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- The same shifted walk expressed in terms of a signal isometry and
its Hermitian involution. -/
noncomputable def walk (S : Matrix W I ℂ) (U : Matrix W W ℂ) : Matrix W W ℂ :=
  -(((2 : ℂ) • (S * Sᴴ) - 1) * U) ^ 2

/-- The sine of the complementary angle is positive for all eigenvalues
strictly between the two endpoints. -/
private theorem cos_pos (r : ℝ) (hl : -1 < r) (hu : r < 1) :
    0 < Real.cos (Real.arcsin r) := by
  rw [Real.cos_arcsin]
  exact Real.sqrt_pos.2 (by nlinarith : 0 < 1 - r ^ 2)

/-- Build the complementary frame by normalizing the orthogonal component
of the involution image of each signal eigenvector. -/
noncomputable def complement (X : Matrix W I ℂ) (U : Matrix W W ℂ) (eigen : I → ℝ) :
    Matrix W I ℂ :=
  (U * X - X * diagonal (fun i => (eigen i : ℂ))) *
    diagonal (fun i => Complex.ofReal ((Real.cos (Real.arcsin (eigen i)))⁻¹))

/-- The complementary columns are orthonormal and orthogonal to the
original signal columns. -/
theorem complement_gram (X : Matrix W I ℂ) (U : Matrix W W ℂ) (eigen : I → ℝ)
    (hX : Xᴴ * X = 1) (hU : Uᴴ = U) (hUU : U * U = 1)
    (hM : Xᴴ * (U * X) = diagonal (fun i => (eigen i : ℂ)))
    (hl : ∀ i, -1 < eigen i) (hu : ∀ i, eigen i < 1) :
    let T := complement X U eigen
    Xᴴ * T = 0 ∧ Tᴴ * X = 0 ∧ Tᴴ * T = 1 := by
  let D := diagonal (fun i => (eigen i : ℂ))
  let G := diagonal (fun i => Complex.ofReal ((Real.cos (Real.arcsin (eigen i)))⁻¹))
  let Y := U * X
  let Z := Y - X * D
  have hD : Dᴴ = D := by simp [D]
  have hG : Gᴴ = G := by
    dsimp only [G]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hxy : Xᴴ * Y = D := hM
  have hyx : Yᴴ * X = D := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hD] using congrArg (·ᴴ) hxy
  have hyy : Yᴴ * Y = 1 := by
    rw [show Yᴴ * Y = Xᴴ * ((Uᴴ * U) * X) by simp only [Y, conjTranspose_mul, Matrix.mul_assoc],
      hU, hUU, Matrix.one_mul, hX]
  have hz : Xᴴ * Z = 0 := by
    simp [Z, Matrix.mul_sub, ← Matrix.mul_assoc Xᴴ X D, hX, hxy]
  have hzz : Zᴴ * Z = 1 - D * D := by
    rw [show Zᴴ = Yᴴ - D * Xᴴ by simp [Z, hD]]
    simp only [Z, Matrix.sub_mul, Matrix.mul_sub, hyy, Matrix.mul_assoc, hxy]
    rw [← Matrix.mul_assoc Yᴴ X D, hyx, ← Matrix.mul_assoc Xᴴ X D, hX, Matrix.one_mul]
    abel
  have ht : Xᴴ * (Z * G) = 0 := by rw [← Matrix.mul_assoc, hz, Matrix.zero_mul]
  have ht' : (Z * G)ᴴ * X = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using congrArg (·ᴴ) ht
  refine ⟨ht, ht', ?_⟩
  change (Z * G)ᴴ * (Z * G) = 1
  rw [show (Z * G)ᴴ * (Z * G) = Gᴴ * (Zᴴ * Z) * G by
    simp only [conjTranspose_mul, Matrix.mul_assoc], hG, hzz]
  ext i j
  by_cases hij : i = j
  · subst j
    have hcos : Real.cos (Real.arcsin (eigen i)) ≠ 0 := (cos_pos _ (hl i) (hu i)).ne'
    have hcs : Complex.ofReal (Real.cos (Real.arcsin (eigen i))) ≠ 0 := Complex.ofReal_ne_zero.2 hcos
    have hid := Real.cos_sq_add_sin_sq (Real.arcsin (eigen i))
    rw [Real.sin_arcsin (hl i).le (hu i).le] at hid
    simp only [D, G, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Complex.ofReal_inv]
    field_simp
    exact_mod_cast (show 1 - eigen i ^ 2 = Real.cos (Real.arcsin (eigen i)) ^ 2 by nlinarith)
  · simp [D, G, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply_ne hij, hij]

local instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The plus and minus combinations fix the canonical phase labeling of
the two branches. -/
noncomputable def branch (X T : Matrix W I ℂ) (sign : ℝ) : Matrix W I ℂ :=
  X + ((sign : ℂ) * Complex.I) • T

private theorem phase_root (eigen sign : ℝ) (hl : -1 ≤ eigen) (hu : eigen ≤ 1)
    (hs : sign = 1 ∨ sign = -1) :
    let c := (Real.cos (Real.arcsin eigen) : ℂ)
    let z := (eigen : ℂ) + ((sign : ℂ) * Complex.I) * c
    z * (2 * (eigen : ℂ)) - 1 = z * z ∧
      -(z * z) = fourier 1 (WindowOnWalk.phase (-sign) eigen) := by
  let c := (Real.cos (Real.arcsin eigen) : ℂ)
  let t := (sign : ℂ) * Complex.I
  let z := (eigen : ℂ) + t * c
  have ht : t * t = -1 := by
    rcases hs with rfl | rfl <;> simp [t, Complex.I_mul_I]
  have hsumReal := Real.cos_sq_add_sin_sq (Real.arcsin eigen)
  rw [Real.sin_arcsin hl hu] at hsumReal
  have hsum : c ^ 2 + (eigen : ℂ) ^ 2 = 1 := by
    dsimp only [c]
    exact_mod_cast hsumReal
  have hroot : z * (2 * (eigen : ℂ)) - 1 = z * z := by
    dsimp only [z]
    linear_combination hsum - c ^ 2 * ht
  change _ ∧ -(z * z) = _
  refine ⟨hroot, ?_⟩
  let angle := Real.arcsin eigen
  have hz : z = t * Complex.exp (((-sign * angle : ℝ) : ℂ) * Complex.I) := by
    rcases hs with rfl | rfl
    · simp only [z, t, Complex.ofReal_one, neg_one_mul, one_mul]
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        show Real.sin angle = eigen from Real.sin_arcsin hl hu, Complex.ofReal_neg]
      change (eigen : ℂ) + Complex.I * c = Complex.I * (c + -(eigen : ℂ) * Complex.I)
      linear_combination (eigen : ℂ) * Complex.I_mul_I
    · simp only [z, c, t, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        neg_neg, one_mul, Complex.exp_ofReal_mul_I,
        angle, Real.sin_arcsin hl hu]
      linear_combination (eigen : ℂ) * Complex.I_mul_I
  rw [WindowOnWalk.phase_character, hz, mul_mul_mul_comm, ht, neg_one_mul, neg_neg, ← Complex.exp_add]
  congr 1
  push_cast
  dsimp only [angle]
  ring

omit [DecidableEq I] in
private theorem walk_mulVec (S : Matrix W I ℂ) (U : Matrix W W ℂ) (e : W → ℂ) :
    walk S U *ᵥ e = WalkSpectrum.shiftedWalk (S * Sᴴ).mulVecLin U.mulVecLin e := by
  let H := ((2 : ℂ) • (S * Sᴴ) - 1) * U
  have h (v : W → ℂ) : H *ᵥ v = WalkSpectrum.reflectedWalk (S * Sᴴ).mulVecLin U.mulVecLin v := by
    simp only [H, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      WalkSpectrum.reflectedWalk, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Matrix.mulVecLin_apply]
  change (-(H ^ 2)) *ᵥ e = -WalkSpectrum.reflectedWalk (S * Sᴴ).mulVecLin U.mulVecLin
    (WalkSpectrum.reflectedWalk (S * Sᴴ).mulVecLin U.mulVecLin e)
  rw [Matrix.neg_mulVec, pow_two, ← Matrix.mulVec_mulVec, h, h]

/-- All columns in each branch have the walk's signed arcsine phase. No
spectral assumption on the part of the workspace outside the frame is needed. -/
theorem branch_phase (S X : Matrix W I ℂ) (U : Matrix W W ℂ) (eigen : I → ℝ) (sign : ℝ)
    (hPX : (S * Sᴴ) * X = X)
    (hPUX : (S * Sᴴ) * (U * X) = X * diagonal (fun i => (eigen i : ℂ)))
    (hUU : U * U = 1) (hl : ∀ i, -1 < eigen i) (hu : ∀ i, eigen i < 1)
    (hs : sign = 1 ∨ sign = -1) :
    let B := branch X (complement X U eigen) sign
    walk S U * B = B * diagonal (fun i => fourier 1 (WindowOnWalk.phase (-sign) (eigen i))) := by
  let P := (S * Sᴴ).mulVecLin
  let F := U.mulVecLin
  ext w j
  let e := X.col j
  let c := (Real.cos (Real.arcsin (eigen j)) : ℂ)
  let t := (sign : ℂ) * Complex.I
  let z := (eigen j : ℂ) + t * c
  let v := (branch X (complement X U eigen) sign).col j
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (cos_pos _ (hl j) (hu j)).ne'
  have ht : t ≠ 0 := by rcases hs with rfl | rfl <;> simp [t, Complex.I_ne_zero]
  have htt : t * t = -1 := by rcases hs with rfl | rfl <;> simp [t, Complex.I_mul_I]
  have hp : P e = e := by
    change (S * Sᴴ) *ᵥ X.col j = X.col j
    rw [← Matrix.col_mul_eq_mulVec_col, hPX]
  have hu2 : F (F e) = e := by change U *ᵥ (U *ᵥ e) = e; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have heig : P (F e) = (eigen j : ℂ) • e := by
    change (S * Sᴴ) *ᵥ (U *ᵥ X.col j) = (eigen j : ℂ) • X.col j
    rw [← Matrix.col_mul_eq_mulVec_col, ← Matrix.col_mul_eq_mulVec_col, hPUX]
    funext w'
    change (X * diagonal (fun i => (eigen i : ℂ))) w' j = (eigen j : ℂ) * X w' j
    rw [Matrix.mul_diagonal, mul_comm]
  have hv : v = e + t • (c⁻¹ • (F e - (eigen j : ℂ) • e)) := by
    funext w'
    change (branch X (complement X U eigen) sign) w' j =
      X w' j + t * (c⁻¹ * ((U *ᵥ X.col j) w' - (eigen j : ℂ) * X w' j))
    rw [← Matrix.col_mul_eq_mulVec_col]
    change (branch X (complement X U eigen) sign) w' j =
      X w' j + t * (c⁻¹ * ((U * X) w' j - (eigen j : ℂ) * X w' j))
    simp only [branch, complement, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.sub_apply, Complex.ofReal_inv]
    ring
  have hscale : t * c * t * c⁻¹ = -1 := by
    calc
      _ = (t * t) * (c * c⁻¹) := by ring
      _ = -1 := by rw [htt, mul_inv_cancel₀ hc, mul_one]
  have hvz : z • e - F e = (t * c) • v := by
    rw [hv, smul_add, smul_smul, smul_smul, hscale, neg_one_smul]
    dsimp only [z]
    rw [add_smul]
    abel
  obtain ⟨hroot, hphase⟩ := phase_root (eigen j) sign (hl j).le (hu j).le hs
  have hmode := WalkSpectrum.shiftedWalk_root P F e (eigen j : ℂ) z hp hu2 heig hroot
  rw [hvz, map_smul, hphase, smul_comm (fourier _ _) (t * c)] at hmode
  have hmode' := smul_right_injective (W → ℂ) (mul_ne_zero ht hc) hmode
  change (walk S U *ᵥ v) w = (branch X (complement X U eigen) sign *
    diagonal (fun i => fourier 1 (WindowOnWalk.phase (-sign) (eigen i)))) w j
  rw [walk_mulVec, Matrix.mul_diagonal]
  simpa [P, F, v, Matrix.col, mul_comm] using congrFun hmode' w

omit [DecidableEq W] [Fintype I] in
private theorem branch_gram (X T : Matrix W I ℂ) (s t : ℝ)
    (hx : Xᴴ * X = 1) (hxt : Xᴴ * T = 0) (htx : Tᴴ * X = 0) (ht : Tᴴ * T = 1) :
    (branch X T s)ᴴ * branch X T t = (1 + (s : ℂ) * (t : ℂ)) • (1 : Matrix I I ℂ) := by
  have hs : star ((s : ℂ) * Complex.I) = -(s : ℂ) * Complex.I := by
    change (starRingEnd ℂ) ((s : ℂ) * Complex.I) = _
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  unfold branch
  rw [conjTranspose_add, conjTranspose_smul, hs]
  have hprod : ((t : ℂ) * Complex.I) * (-(s : ℂ) * Complex.I) = (s : ℂ) * (t : ℂ) := by
    linear_combination -((s : ℂ) * (t : ℂ)) * Complex.I_mul_I
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hx, hxt, htx, ht,
    smul_zero, add_zero, zero_add, smul_smul, hprod]
  rw [add_smul, one_smul]

/-- Normalization shared by the two copies of each signal axis. -/
noncomputable def inverseSqrtTwo : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹

private theorem half_sq : inverseSqrtTwo * inverseSqrtTwo = (1 / 2 : ℂ) := by
  unfold inverseSqrtTwo
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem half_real : star inverseSqrtTwo = inverseSqrtTwo := Complex.conj_ofReal _

/-- Concatenate the two signed branches with their common normalization. -/
noncomputable def frame (X T : Matrix W I ℂ) : Matrix W (I ⊕ I) ℂ :=
  inverseSqrtTwo • fromCols (branch X T 1) (branch X T (-1))

/-- Coordinates of the original signal in the paired walk frame. -/
noncomputable def coordinates (Z : Matrix I I ℂ) : Matrix (I ⊕ I) I ℂ :=
  inverseSqrtTwo • fromRows Zᴴ Zᴴ

/-- The two copies of each compressed eigenvalue have opposite walk phases. -/
noncomputable def labels (eigen : I → ℝ) (i : I ⊕ I) : ℂ :=
  Sum.elim (fun j => fourier 1 (WindowOnWalk.phase (-1) (eigen j)))
    (fun j => fourier 1 (WindowOnWalk.phase 1 (eigen j))) i

omit [DecidableEq W] [Fintype I] in
private theorem frame_gram (X T : Matrix W I ℂ)
    (hx : Xᴴ * X = 1) (hxt : Xᴴ * T = 0) (htx : Tᴴ * X = 0) (ht : Tᴴ * T = 1) :
    (frame X T)ᴴ * frame X T = 1 := by
  unfold frame
  rw [conjTranspose_smul, half_real, Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sq,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols]
  simp only [branch_gram _ _ _ _ hx hxt htx ht, Complex.ofReal_one, Complex.ofReal_neg,
    mul_neg, mul_one, add_neg_cancel, zero_smul, neg_neg]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases e : i = j <;>
    norm_num [Matrix.one_apply, Matrix.smul_apply, e]

omit [Fintype W] [DecidableEq W] in
private theorem frame_coordinates (S : Matrix W I ℂ) (Z : Matrix I I ℂ) (T : Matrix W I ℂ)
    (hZ : Z * Zᴴ = 1) : frame (S * Z) T * coordinates Z = S := by
  unfold frame coordinates
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sq, Matrix.fromCols_mul_fromRows,
    ← Matrix.add_mul]
  have hsum : branch (S * Z) T 1 + branch (S * Z) T (-1) = (2 : ℂ) • (S * Z) := by
    simp only [branch, Complex.ofReal_one, Complex.ofReal_neg, neg_mul, one_mul, neg_smul, two_smul]
    abel
  rw [hsum, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hZ, Matrix.mul_one]
  norm_num

/-- Construct the invariant active frame from any strict contraction
compression. The same walk supplies the forward and inverse phases, and
the entire original signal is recovered from the returned coordinates. -/
theorem spectral_frame (S : Matrix W I ℂ) (U : Matrix W W ℂ)
    (hS : Sᴴ * S = 1) (hU : Uᴴ = U) (hUU : U * U = 1)
    (hV : walk S U ∈ Matrix.unitaryGroup W ℂ)
    (hH : (Sᴴ * U * S).IsHermitian)
    (hl : ∀ i, -1 < hH.eigenvalues i) (hu : ∀ i, hH.eigenvalues i < 1) :
    let Z := (hH.eigenvectorUnitary : Matrix I I ℂ)
    let X := S * Z
    let B := frame X (complement X U hH.eigenvalues)
    let E := coordinates Z
    Bᴴ * B = 1 ∧ B * E = S ∧ Eᴴ * E = 1 ∧
      walk S U * B = B * diagonal (labels hH.eigenvalues) ∧
      (walk S U)ᴴ * B = B * diagonal (fun i => star (labels hH.eigenvalues i)) := by
  let H := Sᴴ * U * S
  let Z := (hH.eigenvectorUnitary : Matrix I I ℂ)
  let X := S * Z
  let D := diagonal (fun i => (hH.eigenvalues i : ℂ))
  let T := complement X U hH.eigenvalues
  let B := frame X T
  let E := coordinates Z
  have hZ : Zᴴ * Z = 1 := by exact Matrix.mem_unitaryGroup_iff'.mp (SetLike.coe_mem hH.eigenvectorUnitary)
  have hZ' : Z * Zᴴ = 1 := by exact Matrix.mem_unitaryGroup_iff.mp (SetLike.coe_mem hH.eigenvectorUnitary)
  have hHD : H * Z = Z * D := by
    have hs := hH.spectral_theorem
    change H = _ at hs
    rw [Unitary.conjStarAlgAut_apply] at hs
    change H = Z * D * Zᴴ at hs
    calc
      H * Z = (Z * D) * (Zᴴ * Z) := by rw [← Matrix.mul_assoc, ← hs]
      _ = Z * D := by rw [hZ, Matrix.mul_one]
  have hX : Xᴴ * X = 1 := by
    calc
      Xᴴ * X = Zᴴ * (Sᴴ * S) * Z := by simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [hS, hZ]
  have hPX : (S * Sᴴ) * X = X := by
    calc
      (S * Sᴴ) * X = S * (Sᴴ * S) * Z := by simp only [X, Matrix.mul_assoc]
      _ = X := by simp [hS, X]
  have hPUX : (S * Sᴴ) * (U * X) = X * D := by
    calc
      (S * Sᴴ) * (U * X) = S * (H * Z) := by simp only [X, H, Matrix.mul_assoc]
      _ = X * D := by rw [hHD, ← Matrix.mul_assoc]
  have hM : Xᴴ * (U * X) = D := by
    calc
      Xᴴ * (U * X) = Zᴴ * (H * Z) := by simp only [X, H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D := by rw [hHD, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  obtain ⟨htx, hxt, ht⟩ := complement_gram X U hH.eigenvalues hX hU hUU hM hl hu
  have hB : Bᴴ * B = 1 := frame_gram X T hX htx hxt ht
  have hBE : B * E = S := frame_coordinates S Z T hZ'
  have hE : Eᴴ * E = 1 := by
    calc
      Eᴴ * E = Eᴴ * (Bᴴ * B) * E := by rw [hB, Matrix.mul_one]
      _ = Sᴴ * S := by rw [← hBE]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := hS
  have hplus := branch_phase S X U hH.eigenvalues 1 hPX hPUX hUU hl hu (Or.inl rfl)
  have hminus := branch_phase S X U hH.eigenvalues (-1) hPX hPUX hUU hl hu (Or.inr rfl)
  have hdiag : diagonal (labels hH.eigenvalues) =
      fromBlocks (diagonal (fun i => fourier 1 (WindowOnWalk.phase (-1) (hH.eigenvalues i))))
        0 0 (diagonal (fun i => fourier 1 (WindowOnWalk.phase 1 (hH.eigenvalues i)))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [labels, Matrix.diagonal_apply]
  have hforward : walk S U * B = B * diagonal (labels hH.eigenvalues) := by
    change walk S U * (inverseSqrtTwo • fromCols (branch X T 1) (branch X T (-1))) = _
    rw [show B = inverseSqrtTwo • fromCols (branch X T 1) (branch X T (-1)) by rfl, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_fromCols, hdiag, Matrix.fromCols_mul_fromBlocks]
    simp only [zero_add, add_zero, Matrix.mul_zero]
    exact congrArg (inverseSqrtTwo • ·) (congrArg₂ fromCols hplus (by simpa only [neg_neg] using hminus))
  have hv : (walk S U)ᴴ * walk S U = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hunit : diagonal (labels hH.eigenvalues) *
      diagonal (fun i => star (labels hH.eigenvalues i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hnorm (i : I ⊕ I) : ‖labels hH.eigenvalues i‖ = 1 := by
      rcases i with i | i <;> exact Circle.norm_coe _
    ext i j
    by_cases hi : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hh := Complex.mul_conj (labels hH.eigenvalues i)
      rwa [← Complex.sq_norm, hnorm, one_pow, Complex.ofReal_one] at hh
    · simp [Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]
  have hback : (walk S U)ᴴ * B = B * diagonal (fun i => star (labels hH.eigenvalues i)) := by
    have heq := congrArg (fun M : Matrix W (I ⊕ I) ℂ =>
      (walk S U)ᴴ * M * diagonal (fun i => star (labels hH.eigenvalues i))) hforward
    rw [← Matrix.mul_assoc (walk S U)ᴴ (walk S U), hv, Matrix.one_mul,
      ← Matrix.mul_assoc (walk S U)ᴴ B, Matrix.mul_assoc ((walk S U)ᴴ * B), hunit, Matrix.mul_one] at heq
    exact heq.symm
  exact ⟨hB, hBE, hE, hforward, hback⟩

end QuantumAlgorithmResearch.QlsParallelDepth.ActiveFrame
