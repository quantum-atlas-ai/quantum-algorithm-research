import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootNormalizer
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Exact inverse target on an original nonzero transverse fibre.
The inverse is derived from actual positive material, the original Schur
matrix and the already proved reference normalizer. No inverse promise,
new oracle, joint-fibre circuit or zero-shift interpretation is supplied. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurInverseTarget
open Matrix
open ShiftedSchurReferenceRootNormalizer (A D X)
open scoped Classical
set_option autoImplicit false

abbrev Transverse (n : ℕ) := ShiftedSchurOriginalEnergy.Transverse n

noncomputable def S (n J : ℕ) (a b : ℚ) (v : Transverse n) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  q1PairedCellSchur (2^n)
    (fun c => (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℂ))
    (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 : ℂ)

noncomputable def Ginv (n J : ℕ) (a b : ℚ) (v : Transverse n) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  A n v * (QFTMatrix (2^n))ᴴ * (S n J a b v)⁻¹ * QFTMatrix (2^n) * A n v

theorem schur_inverse (n J : ℕ) (ell a b : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a) (hb : ell ≤ b) (v : Transverse n) :
    S n J a b v * (S n J a b v)⁻¹ = 1 ∧
      (S n J a b v)⁻¹ * S n J a b v = 1 := by
  have ht := ShiftedSchurEnergyEmbedding.transverseTau_pos n v.val.1 v.val.2 v.property
  have hm (c : Fin (2^n)) :
      (ell : ℝ) ≤ (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℝ) := by
    have hq : ell ≤ ShiftedSchurOriginalEnergy.cellMaterial n J a b c := by
      unfold ShiftedSchurOriginalEnergy.cellMaterial
      split_ifs <;> first | exact ha | exact hb
    exact_mod_cast hq
  have hi := q1_paired_cell_schur_inverse (2^n)
    (fun c => (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℝ))
    (ell : ℝ) (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2)
    (by exact_mod_cast hell) ht hm
  simpa only [S, Complex.ofReal_ratCast] using hi

theorem G_eq (n J : ℕ) (a b : ℚ) (v : Transverse n) :
    ShiftedSchurOriginalEnergy.G n J a b v =
      D n v * (QFTMatrix (2^n))ᴴ * S n J a b v * QFTMatrix (2^n) * D n v := by
  change (D n v)ᴴ * (QFTMatrix (2^n))ᴴ * S n J a b v * QFTMatrix (2^n) * D n v = _
  rw [ShiftedSchurReferenceRootNormalizer.D_adjoint]

theorem Ginv_left (n J : ℕ) (ell a b : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a) (hb : ell ≤ b) (v : Transverse n) :
    Ginv n J a b v * ShiftedSchurOriginalEnergy.G n J a b v = 1 := by
  let A0 := A n v
  let D0 := D n v
  let F := QFTMatrix (2^n)
  let S0 := S n J a b v
  have hAD : A0 * D0 = 1 := ShiftedSchurReferenceRootNormalizer.A_mul_D n v
  have hF : F * Fᴴ = 1 := (q1_grid_fourier_unitary (2^n)).2
  have hFH : Fᴴ * F = 1 := (q1_grid_fourier_unitary (2^n)).1
  have hS : S0⁻¹ * S0 = 1 := (schur_inverse n J ell a b hell ha hb v).2
  rw [G_eq]
  change (A0 * Fᴴ * S0⁻¹ * F * A0) * (D0 * Fᴴ * S0 * F * D0) = 1
  calc
    _ = A0 * Fᴴ * S0⁻¹ * F * (A0 * D0) * Fᴴ * S0 * F * D0 := by
      simp only [Matrix.mul_assoc]
    _ = A0 * Fᴴ * S0⁻¹ * (F * Fᴴ) * S0 * F * D0 := by
      rw [hAD]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = A0 * Fᴴ * (S0⁻¹ * S0) * F * D0 := by
      rw [hF]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = A0 * (Fᴴ * F) * D0 := by
      rw [hS]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hFH, Matrix.mul_one, hAD]

theorem G_inverse (n J : ℕ) (ell a b : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a) (hb : ell ≤ b) (v : Transverse n) :
    (ShiftedSchurOriginalEnergy.G n J a b v)⁻¹ = Ginv n J a b v :=
  Matrix.inv_eq_left_inv (Ginv_left n J ell a b hell ha hb v)

theorem normalizer_inverse_sandwich (n J : ℕ) (a b : ℚ) (v : Transverse n) :
    D n v * Ginv n J a b v * D n v =
      (QFTMatrix (2^n))ᴴ * (S n J a b v)⁻¹ * QFTMatrix (2^n) := by
  calc
    _ = (D n v * A n v) * (QFTMatrix (2^n))ᴴ * (S n J a b v)⁻¹ *
        QFTMatrix (2^n) * (A n v * D n v) := by
      simp only [Ginv, Matrix.mul_assoc]
    _ = _ := by
      rw [ShiftedSchurReferenceRootNormalizer.D_mul_A,
        ShiftedSchurReferenceRootNormalizer.A_mul_D, Matrix.one_mul, Matrix.mul_one]

theorem resolvent_inverse (n J : ℕ) (ell a b sigma : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (v : Transverse n) :
    ((1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) -
      (1 - (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v))⁻¹ =
        (sigma : ℂ) • Ginv n J a b v := by
  have hsigma : (sigma : ℂ) ≠ 0 := by
    exact_mod_cast (hell.trans_le (ha.1.trans ha.2)).ne'
  have hsub : (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) -
      (1 - (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v) =
        (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v := by abel
  apply Matrix.inv_eq_left_inv
  rw [hsub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Ginv_left n J ell a b hell ha.1 hb.1 v, mul_inv_cancel₀ hsigma, one_smul]

/-- The physical reference roots undo BOTH original energy normalizers.
B is local here: OriginalEnergy.B names a different rectangular factor. -/
theorem inverse_target (n J : ℕ) (_hJ : 1 ≤ J) (_hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma) (v : Transverse n) :
    let B := (1 : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) -
      (sigma : ℂ)⁻¹ • ShiftedSchurOriginalEnergy.G n J a b v
    (4 / (sigma : ℂ)) • (X n v * (1-B)⁻¹ * X n v) =
      (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 : ℂ) •
        ((QFTMatrix (2^n))ᴴ * (S n J a b v)⁻¹ * QFTMatrix (2^n)) := by
  dsimp only
  rw [resolvent_inverse n J ell a b sigma hell ha hb v]
  let tau := ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2
  let c : ℂ := ((Real.sqrt tau / 2 : ℝ) : ℂ)
  have ht : 0 < tau :=
    ShiftedSchurEnergyEmbedding.transverseTau_pos n v.val.1 v.val.2 v.property
  have hsigma : (sigma : ℂ) ≠ 0 := by
    exact_mod_cast (hell.trans_le (ha.1.trans ha.2)).ne'
  have hsqrt : (Real.sqrt tau : ℂ)^2 = (tau : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht.le
  have hc : (4 / (sigma : ℂ)) * ((c * (sigma : ℂ)) * c) = (tau : ℂ) := by
    calc
      _ = (Real.sqrt tau : ℂ)^2 := by
        dsimp only [c]
        push_cast
        field_simp [hsigma]
        ring
      _ = (tau : ℂ) := hsqrt
  calc
    _ = ((4 / (sigma : ℂ)) * ((c * (sigma : ℂ)) * c)) •
        (D n v * Ginv n J a b v * D n v) := by
      simp only [ShiftedSchurReferenceRootNormalizer.X_eq_scaled_D,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, c, tau, mul_assoc]
    _ = _ := by rw [hc, normalizer_inverse_sandwich]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurInverseTarget
