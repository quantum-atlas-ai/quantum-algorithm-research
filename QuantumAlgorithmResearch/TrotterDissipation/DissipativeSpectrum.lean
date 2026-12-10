module

public import QuantumAlgorithmResearch.TrotterDissipation.DarkStateModel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Dissipative eigenvalues and the exact imaginary-axis dark-state criterion -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
namespace QuantumAlgorithmResearch.TrotterDissipation
variable {n : Type*} [Fintype n]

theorem imaginary_eigenvector_iff
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef)
    (v : n → ℂ) (ω : ℝ) :
    ((Complex.I • H - L) *ᵥ v = (Complex.I * (ω : ℂ)) • v) ↔
      (L *ᵥ v = 0 ∧ H *ᵥ v = (ω : ℂ) • v) := by
  constructor
  · intro heig
    have hq := congrArg (fun w : n → ℂ => star v ⬝ᵥ w) heig
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hq
    have hs : (star v ⬝ᵥ v).im = 0 :=
      (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
    have hh : (star v ⬝ᵥ H *ᵥ v).im = 0 :=
      hH.im_star_dotProduct_mulVec_self v
    have hl : (star v ⬝ᵥ L *ᵥ v).im = 0 :=
      hL.isHermitian.im_star_dotProduct_mulVec_self v
    have hr : (star v ⬝ᵥ L *ᵥ v).re = 0 := by
      have hre := congrArg Complex.re hq
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, one_mul, sub_zero, zero_sub,
        hs, hh] at hre
      linarith
    have hqzero : star v ⬝ᵥ L *ᵥ v = 0 := Complex.ext hr hl
    have hLv : L *ᵥ v = 0 := hL.dotProduct_mulVec_zero_iff.mp hqzero
    refine ⟨hLv, ?_⟩
    have hi : Complex.I • (H *ᵥ v) = (Complex.I * (ω : ℂ)) • v := by
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, hLv, sub_zero] using heig
    have hmul := congrArg (fun w : n → ℂ => (-Complex.I) • w) hi
    simpa only [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, one_mul, one_smul] using hmul
  · rintro ⟨hLv, hHv⟩
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hLv, hHv, sub_zero,
      smul_smul]

theorem dissipative_eigenvalue_re_nonpos
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef)
    (v : n → ℂ) (z : ℂ) (hv : v ≠ 0)
    (heig : (Complex.I • H - L) *ᵥ v = z • v) : z.re ≤ 0 := by
  have hq := congrArg (fun w : n → ℂ => star v ⬝ᵥ w) heig
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hq
  have hs : 0 < (star v ⬝ᵥ v).re ∧ (star v ⬝ᵥ v).im = 0 :=
    RCLike.pos_iff.mp ((dotProduct_star_self_pos_iff (v := v)).mpr hv)
  have hh : (star v ⬝ᵥ H *ᵥ v).im = 0 :=
    hH.im_star_dotProduct_mulVec_self v
  have hl : 0 ≤ (star v ⬝ᵥ L *ᵥ v).re := hL.re_dotProduct_nonneg v
  have hre := congrArg Complex.re hq
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, hh, hs.2, mul_zero, sub_zero] at hre
  nlinarith [hs.1]

theorem spectrum_re_neg_of_no_darkState [DecidableEq n]
    (H L : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.PosSemidef)
    (hno : ¬ HasDarkState H L) :
    ∀ z ∈ spectrum ℂ (Complex.I • H - L), z.re < 0 := by
  intro z hz
  have hz' : z ∈ spectrum ℂ (Complex.I • H - L).toLin' := by
    simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz').exists_hasEigenvector
  have heig : (Complex.I • H - L) *ᵥ v = z • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hle := dissipative_eigenvalue_re_nonpos H L hH hL v z hv.2 heig
  apply lt_of_le_of_ne hle
  intro heq
  have hzI : z = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [heq]
  have hdark := (imaginary_eigenvector_iff H L hH hL v z.im).mp (by
    simpa only [← hzI] using heig)
  exact hno ⟨v, z.im, hv.2, hdark.2, hdark.1⟩

end QuantumAlgorithmResearch.TrotterDissipation
